/**
 * Sympy4dpp --- a D++ SymPy-style computer algebra library.
 *
 * This module is an independent, self-contained symbolic algebra engine
 * written in D++.  It uses `std.bigint4dpp` for arbitrary-precision integers
 * and `std.realinf` for arbitrary-precision decimal evaluation, so no C or
 * C++ runtime library is required.
 *
 * Example:
 * ---
 * import std.sympy4dpp;
 * auto x = symbol("x");
 * auto e = (x + 1) ^^ 2;
 * assert(expand(e).toString() == "x**2 + 2*x + 1");
 * assert(diff(e, x).toString() == "2*x + 2");
 * ---
 */
module std.sympy4dpp;

import std.bigint4dpp;
import std.realinf;

/// Raised when the symbolic engine reports an error.
class SympyException : Exception
{
    this(string msg)
    {
        super("sympy4dpp: " ~ msg);
    }
}

//===----------------------------------------------------------------------===//
// Small ASCII/string helpers (kept local so the module has minimal imports)
//===----------------------------------------------------------------------===//

private bool isAsciiSpace(char c) @nogc
{
    return c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\v' || c == '\f';
}

private bool isAsciiDigit(char c) @nogc
{
    return c >= '0' && c <= '9';
}

private bool isAsciiAlpha(char c) @nogc
{
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z');
}

private bool isAsciiAlnum(char c) @nogc
{
    return isAsciiAlpha(c) || isAsciiDigit(c);
}

private string longToString(long value)
{
    if (value == 0)
        return "0";
    const bool negative = value < 0;
    ulong magnitude = negative
        ? cast(ulong)(-(value + 1)) + 1
        : cast(ulong) value;
    char[24] buf = void;
    size_t pos = buf.length;
    while (magnitude != 0)
    {
        buf[--pos] = cast(char)('0' + (magnitude % 10));
        magnitude /= 10;
    }
    if (negative)
        buf[--pos] = '-';
    return buf[pos .. $].idup;
}

private bool startsWith(string s, string prefix)
{
    return s.length >= prefix.length && s[0 .. prefix.length] == prefix;
}

private ptrdiff_t findChar(string s, char c)
{
    foreach (i, ch; s)
        if (ch == c)
            return cast(ptrdiff_t) i;
    return -1;
}

private bool containsChar(string s, char c)
{
    return findChar(s, c) >= 0;
}

private string repeatChar(char c, size_t count)
{
    char[] buf = new char[count];
    foreach (i; 0 .. count)
        buf[i] = c;
    return buf.idup;
}

//===----------------------------------------------------------------------===//
// BigInt / Rational helpers
//===----------------------------------------------------------------------===//

private Bigint4dpp absBig(Bigint4dpp x)
{
    return x.isNegative() ? -x : Bigint4dpp.copyOf(x);
}

private Bigint4dpp gcdBig(Bigint4dpp a, Bigint4dpp b)
{
    if (a.isNegative())
        a.negate();
    if (b.isNegative())
        b.negate();
    return Bigint4dpp.gcdOf(a, b);
}

private Bigint4dpp lcmBig(Bigint4dpp a, Bigint4dpp b)
{
    if (a.isZero() || b.isZero())
        return Bigint4dpp.zero();
    Bigint4dpp g = gcdBig(a, b);
    Bigint4dpp q = a.tdivQ(g);
    Bigint4dpp r = q * b;
    if (r.isNegative())
        r.negate();
    return r;
}

private Bigint4dpp powBig(Bigint4dpp base, ulong exp)
{
    Bigint4dpp result = Bigint4dpp(1);
    while (exp != 0)
    {
        if (exp & 1UL)
            result = result * base;
        exp >>= 1UL;
        if (exp != 0)
            base = base * base;
    }
    return result;
}

private Bigint4dpp isqrtBig(Bigint4dpp n)
{
    if (n.isZero() || n.isNegative())
        return Bigint4dpp.zero();
    return n.sqrt();
}

private bool exactSqrtBig(Bigint4dpp n, out Bigint4dpp root)
{
    if (n.isNegative())
    {
        root = Bigint4dpp.zero();
        return false;
    }
    root = isqrtBig(n);
    return (root * root) == n;
}

private Bigint4dpp integerNthRootFloor(Bigint4dpp n, ulong q)
{
    if (q == 0 || n.cmpSi(1) <= 0)
        return n;
    if (q == 2)
        return isqrtBig(n);
    const size_t bits = n.bitLength();
    if (q >= bits)
        return Bigint4dpp(1);
    const size_t rootBits = (bits + q - 1) / q;
    Bigint4dpp lo = Bigint4dpp(1);
    Bigint4dpp hi = Bigint4dpp(1);
    hi.mul2Exp(rootBits);
    while (lo < hi)
    {
        Bigint4dpp sum = lo + hi;
        sum.addUi(1);
        Bigint4dpp mid = sum;
        mid.tdivQ2Exp(1);
        if (powBig(mid, q) <= n)
            lo = mid;
        else
            hi = mid - Bigint4dpp(1);
    }
    return lo;
}

private bool exactNthRootBig(Bigint4dpp n, ulong q, out Bigint4dpp root)
{
    if (n.isNegative())
    {
        root = Bigint4dpp.zero();
        return false;
    }
    root = integerNthRootFloor(n, q);
    return powBig(root, q) == n;
}

private Bigint4dpp bigMinus(Bigint4dpp x, long v)
{
    x.subSi(v);
    return x;
}

private Bigint4dpp bigPlus(Bigint4dpp x, long v)
{
    x.addSi(v);
    return x;
}

private long bigToLongClamped(Bigint4dpp x)
{
    if (!x.fitsLong())
        return x.isNegative() ? long.min : long.max;
    return x.toLong();
}

private long bigModSmall(Bigint4dpp x, long m)
{
    Bigint4dpp mm = Bigint4dpp(m);
    Bigint4dpp r = x % mm;
    long v = bigToLongClamped(r);
    return v;
}

private struct Rat
{
    Bigint4dpp n;
    Bigint4dpp d;

    static Rat zero()
    {
        Rat r;
        r.n = Bigint4dpp.zero();
        r.d = Bigint4dpp(1);
        return r;
    }

    static Rat one()
    {
        Rat r;
        r.n = Bigint4dpp(1);
        r.d = Bigint4dpp(1);
        return r;
    }

    static Rat fromLong(long v)
    {
        Rat r;
        r.n = Bigint4dpp(v);
        r.d = Bigint4dpp(1);
        return r;
    }

    static Rat fromBig(const ref Bigint4dpp v)
    {
        Rat r;
        r.n = Bigint4dpp.copyOf(v);
        r.d = Bigint4dpp(1);
        return r;
    }
}

private Rat makeRat(Bigint4dpp n, Bigint4dpp d)
{
    if (d.isZero())
        throw new SympyException("division by zero");
    if (d.isNegative())
    {
        n.negate();
        d.negate();
    }
    if (n.isZero())
    {
        return Rat.zero();
    }
    Bigint4dpp g = gcdBig(n, d);
    if (g.cmpSi(1) != 0)
    {
        n = n.tdivQ(g);
        d = d.tdivQ(g);
    }
    Rat r;
    r.n = n;
    r.d = d;
    return r;
}

private Rat ratFromBig(Bigint4dpp v)
{
    return Rat.fromBig(v);
}

private bool ratIsZero(Rat a) { return a.n.isZero(); }
private bool ratIsOne(Rat a) { return a.n.cmpSi(1) == 0 && a.d.cmpSi(1) == 0; }
private bool ratIsInteger(Rat a) { return a.d.cmpSi(1) == 0; }
private int ratSign(Rat a) { return a.n.sign(); }

private Rat ratNeg(Rat a)
{
    Rat r;
    r.n = -a.n;
    r.d = Bigint4dpp.copyOf(a.d);
    return r;
}

private Rat ratAdd(Rat a, Rat b)
{
    return makeRat(a.n * b.d + b.n * a.d, a.d * b.d);
}

private Rat ratSub(Rat a, Rat b)
{
    return makeRat(a.n * b.d - b.n * a.d, a.d * b.d);
}

private Rat ratMul(Rat a, Rat b)
{
    return makeRat(a.n * b.n, a.d * b.d);
}

private Rat ratDiv(Rat a, Rat b)
{
    if (b.n.isZero())
        throw new SympyException("division by zero");
    return makeRat(a.n * b.d, a.d * b.n);
}

private int ratCmp(Rat a, Rat b)
{
    Bigint4dpp lhs = a.n * b.d;
    Bigint4dpp rhs = b.n * a.d;
    int c = lhs.cmp(rhs);
    return c < 0 ? -1 : (c > 0 ? 1 : 0);
}

private bool ratEq(Rat a, Rat b)
{
    return a.n == b.n && a.d == b.d;
}

private Rat ratAbs(Rat a)
{
    return a.n.isNegative() ? ratNeg(a) : copyRat(a);
}

private Rat copyRat(Rat a)
{
    Rat r;
    r.n = a.n;
    r.d = a.d;
    return r;
}

//===----------------------------------------------------------------------===//
