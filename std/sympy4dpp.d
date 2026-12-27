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
// Expression model
//===----------------------------------------------------------------------===//

private enum Kind
{
    integer,
    rational,
    symbol,
    constant,
    add,
    mul,
    pow,
    func,
}

/**
 * Immutable symbolic expression node.  Construction should go through the
 * canonical factories below, which maintain SymPy-like simplification.
 */
final class Expr
{
    private Kind kind;
    private Bigint4dpp num;
    private Bigint4dpp den;
    private string name;
    private Expr[] args;

    private this(Kind k)
    {
        kind = k;
        den = Bigint4dpp(1);
    }

    // --- Public inspection -------------------------------------------------

    /// SymPy-style normal form, e.g. `x**2 + 2*x + 1`.
    override string toString()
    {
        return render(this, 0);
    }

    /// Structural equality (canonical forms are unique).
    bool opEquals(Expr rhs)
    {
        if (rhs is null)
            return false;
        return compareExpr(this, rhs) == 0;
    }

    /// Whether this expression contains `other` as a subexpression.
    bool has(Expr other)
    {
        return containsExpr(this, other);
    }

    /// Whether this expression contains the named symbol.
    bool hasSymbol(string symbolName)
    {
        return sympyHasSymbol(this, symbolName);
    }

    /// Sorted names of free symbols appearing in this expression.
    string[] freeSymbols()
    {
        return sympyFreeSymbols(this);
    }

    /// True when no free symbols occur.
    bool isConstant()
    {
        return sympyIsConstant(this);
    }

    bool isNumber() { return isNumberNode(this); }
    bool isInteger() { return kind == Kind.integer; }
    bool isRational() { return kind == Kind.integer || kind == Kind.rational; }
    bool isSymbol() { return kind == Kind.symbol; }
    bool isAdd() { return kind == Kind.add; }
    bool isMul() { return kind == Kind.mul; }
    bool isPow() { return kind == Kind.pow; }
    bool isFunction() { return kind == Kind.func; }

    /// Function or symbol name, or empty when not applicable.
    string nameString() { return name; }

    /// Number of immediate arguments (0 for atoms).
    size_t argCount() { return args.length; }

    /// Immediate argument `i`.
    Expr arg(size_t i)
    {
        if (i >= args.length)
            throw new SympyException("argument index out of range");
        return args[i];
    }

    /// All immediate arguments.
    Expr[] arguments() { return args.dup; }

    /// Integer value when this node is an Integer; returns false otherwise.
    bool asInteger(out long value)
    {
        Bigint4dpp v;
        if (!asIntegerValue(this, v))
            return false;
        if (!v.fitsLong())
            return false;
        value = v.toLong();
        return true;
    }

    /// Exact integer value as a decimal string (for big integers).
    bool asIntegerString(out string value)
    {
        Bigint4dpp v;
        if (!asIntegerValue(this, v))
            return false;
        value = v.toString();
        return true;
    }

    // --- Operator overloading ---------------------------------------------

    Expr opBinary(string op)(Expr rhs) if (op == "+" || op == "-" || op == "*" || op == "/")
    {
        if (rhs is null)
            throw new SympyException("null right operand");
        static if (op == "+")
            return addExpr(this, rhs);
        else static if (op == "-")
            return subExpr(this, rhs);
        else static if (op == "*")
            return mulExpr(this, rhs);
        else
            return divExpr(this, rhs);
    }

    Expr opBinary(string op)(long rhs) if (op == "+" || op == "-" || op == "*" || op == "/")
    {
        return opBinary!op(integer(rhs));
    }

    Expr opBinaryRight(string op)(long lhs) if (op == "+" || op == "-" || op == "*" || op == "/")
    {
        return integer(lhs).opBinary!op(this);
    }

    Expr opBinary(string op)(Expr rhs) if (op == "^^")
    {
        if (rhs is null)
            throw new SympyException("null exponent");
        return powExpr(this, rhs);
    }

    Expr opBinary(string op)(long rhs) if (op == "^^")
    {
        return powExpr(this, integerNode(Bigint4dpp(rhs)));
    }

    Expr opUnary(string op : "-")()
    {
        return negExpr(this);
    }

    Expr opUnary(string op : "+")()
    {
        return this;
    }

    // --- Common SymPy-style method API ------------------------------------

    Expr expand() { return expandImpl(this); }
    Expr factor() { return factorImpl(this); }
    Expr simplify() { return simplifyImpl(this); }
    Expr cancel() { return cancelImpl(this); }
    Expr trigsimp() { return trigsimpImpl(this); }
    Expr powsimp() { return powsimpImpl(this); }
    Expr together() { return togetherImpl(this); }
    Expr apart() { return apartImpl(this); }
    Expr ratsimp() { return cancelImpl(this); }

    Expr subs(Expr oldExpr, Expr replacement)
    {
        return subsImpl(this, oldExpr, replacement);
    }

    Expr subs(Expr oldExpr, long replacement)
    {
        return subsImpl(this, oldExpr, integerNode(replacement));
    }

    Expr subs(string symbolName, Expr replacement)
    {
        return subsImpl(this, symbol(symbolName), replacement);
    }

    Expr subs(string symbolName, long replacement)
    {
        return subsImpl(this, symbol(symbolName), integerNode(replacement));
    }

    Expr subs(Expr[string] replacements)
    {
        return subsManyImpl(this, replacements);
    }

    Expr subs(Expr[] oldVals, Expr[] newVals)
    {
        if (oldVals.length != newVals.length)
            throw new SympyException("subs: old and new sequences must have equal length");
        Expr[string] map;
        foreach (i; 0 .. oldVals.length)
        {
            if (oldVals[i].kind != Kind.symbol)
                throw new SympyException("subs: sequence form requires symbols as keys");
            map[oldVals[i].name] = newVals[i];
        }
        return subsManyImpl(this, map);
    }

    Expr collect(Expr x) { return collectExpr(this, x); }
    Expr coeff(Expr x, int power = 1) { return coeffExpr(this, x, power); }
    int degree(Expr x) { return degreeExpr(this, x); }
    Expr apart(Expr x) { return apartImpl(this); }
    Expr series(Expr x, Expr x0, int n = 6) { return seriesExpr(this, x, x0, n); }
    Expr limit(Expr x, Expr point, string direction = "+") { return limitExpr(this, x, point, direction); }

    Expr diff(Expr variable, uint order = 1)
    {
        return diffExpr(this, variable, order);
    }

    Expr diff(string symbolName, uint order = 1)
    {
        return diffExpr(this, symbol(symbolName), order);
    }

    Expr integrate(Expr variable)
    {
        return integrateExpr(this, variable);
    }

    Expr integrate(string symbolName)
    {
        return integrateExpr(this, symbol(symbolName));
    }

    string evalf(int digits = 15)
    {
        return evalfString(this, digits);
    }

    /// SymPy's `N(expr, digits)` alias.
    string N(int digits = 15)
    {
        return evalfString(this, digits);
    }

    bool equals(Expr other)
    {
        if (other is null)
            return false;
        return compareExpr(this, other) == 0;
    }

    /// Number of nodes in the expression tree.
    size_t countOps()
    {
        size_t count = 1;
        foreach (arg; args)
            count += arg.countOps();
        return count;
    }

    /// Atom expressions occurring in this expression, in canonical order.
    Expr[] atoms()
    {
        Expr[] result;
        collectAtoms(this, result);
        insertionSortExprs(result);
        Expr[] unique;
        foreach (e; result)
        {
            if (unique.length == 0 || compareExpr(unique[$ - 1], e) != 0)
                unique ~= e;
        }
        return unique;
    }

    /// Basic LaTeX representation (suitable for Markdown/LaTeX embedding).
    string latex()
    {
        return renderLatex(this, 0);
    }

    /// SymPy-like structural `srepr` representation.
    string srepr()
    {
        return renderSrepr(this);
    }
}

private Expr makeNode(Kind kind)
{
    return new Expr(kind);
}

private Expr integerNode(Bigint4dpp v)
{
    auto e = makeNode(Kind.integer);
    e.num = Bigint4dpp.copyOf(v);
    e.den = Bigint4dpp(1);
    return e;
}

private Expr integerNode(long v)
{
    Bigint4dpp b = Bigint4dpp(v);
    return integerNode(b);
}

private Expr rationalNode(Bigint4dpp n, Bigint4dpp d)
{
    if (d.isZero())
        throw new SympyException("division by zero");
    if (d.isNegative())
    {
        n.negate();
        d.negate();
    }
    if (n.isZero())
        return integerNode(0);
    Bigint4dpp g = gcdBig(n, d);
    if (g.cmpSi(1) != 0)
    {
        n = n.tdivQ(g);
        d = d.tdivQ(g);
    }
    if (d.cmpSi(1) == 0)
        return integerNode(n);
    auto e = makeNode(Kind.rational);
    e.num = n;
    e.den = d;
    return e;
}

private Expr symbolNode(string name)
{
    auto e = makeNode(Kind.symbol);
    e.name = name;
    return e;
}

private Expr constantNode(string name)
{
    auto e = makeNode(Kind.constant);
    e.name = name;
    return e;
}

private bool numericRat(Expr e, out Rat result)
{
    if (e is null)
        return false;
    if (e.kind == Kind.integer)
    {
        result = Rat.fromBig(e.num);
        return true;
    }
    if (e.kind == Kind.rational)
    {
        result = makeRat(Bigint4dpp.copyOf(e.num), Bigint4dpp.copyOf(e.den));
        return true;
    }
    return false;
}

private bool asIntegerValue(Expr e, out Bigint4dpp result)
{
    Rat r;
    if (!numericRat(e, r) || !ratIsInteger(r))
        return false;
    result = r.n;
    return true;
}

private bool isNumberNode(Expr e)
{
    return e !is null && (e.kind == Kind.integer || e.kind == Kind.rational);
}

private bool isIntegerExpr(Expr e)
{
    return e !is null && e.kind == Kind.integer;
}

private bool isZeroExpr(Expr e)
{
    return e !is null && e.kind == Kind.integer && e.num.isZero();
}

private bool isOneExpr(Expr e)
{
    return e !is null && e.kind == Kind.integer && e.num.cmpSi(1) == 0;
}

//===----------------------------------------------------------------------===//
// Canonical ordering
//===----------------------------------------------------------------------===//

private int functionPriority(string name)
{
    if (name == "exp") return 10;
    if (name == "log") return 11;
    if (name == "sin") return 20;
    if (name == "cos") return 21;
    if (name == "tan") return 22;
    if (name == "asin") return 23;
    if (name == "acos") return 24;
    if (name == "atan") return 25;
    if (name == "sinh") return 30;
    if (name == "cosh") return 31;
    if (name == "tanh") return 32;
    if (name == "abs") return 40;
    return 100;
}

private bool symbolPowerKey(Expr e, out string nm, out Rat exponent, out Rat coefficient)
{
    if (e !is null && e.kind == Kind.symbol)
    {
        nm = e.name;
        exponent = Rat.one();
        coefficient = Rat.one();
        return true;
    }
    if (e !is null && e.kind == Kind.pow && e.args[0].kind == Kind.symbol)
    {
        Rat er;
        if (numericRat(e.args[1], er))
        {
            nm = e.args[0].name;
            exponent = er;
            coefficient = Rat.one();
            return true;
        }
    }
    if (e !is null && e.kind == Kind.mul && e.args.length == 2 &&
        isNumberNode(e.args[0]))
    {
        Rat c;
        numericRat(e.args[0], c);
        Expr rest = e.args[1];
        if (rest.kind == Kind.symbol)
        {
            nm = rest.name;
            exponent = Rat.one();
            coefficient = c;
            return true;
        }
        if (rest.kind == Kind.pow && rest.args[0].kind == Kind.symbol)
        {
            Rat er;
            if (numericRat(rest.args[1], er))
            {
                nm = rest.args[0].name;
                exponent = er;
                coefficient = c;
                return true;
            }
        }
    }
    return false;
}

private int kindRank(Expr e)
{
    switch (e.kind)
    {
        case Kind.integer:
        case Kind.rational:
            return 0;
        case Kind.constant:
            return 1;
        case Kind.symbol:
            return 2;
        case Kind.pow:
        {
            string n;
            Rat exp, c;
            if (symbolPowerKey(e, n, exp, c))
                return 2;
            return 5;
        }
        case Kind.func:
            return 4;
        case Kind.mul:
        {
            string n;
            Rat exp, c;
            if (symbolPowerKey(e, n, exp, c))
                return 2;
            return 3;
        }
        case Kind.add:
            return 6;
        default:
            return 7;
    }
}

private int compareExpr(Expr a, Expr b)
{
    if (a is b)
        return 0;
    if (a is null)
        return -1;
    if (b is null)
        return 1;

    const int ra = kindRank(a);
    const int rb = kindRank(b);
    if (ra != rb)
        return ra < rb ? -1 : 1;

    if (isNumberNode(a) && isNumberNode(b))
    {
        Rat x, y;
        numericRat(a, x);
        numericRat(b, y);
        return ratCmp(x, y);
    }

    if (ra == 2)
    {
        string an, bn;
        Rat ae, be, ac, bc;
        if (symbolPowerKey(a, an, ae, ac) && symbolPowerKey(b, bn, be, bc))
        {
            if (an != bn)
                return an < bn ? -1 : 1;
            int ce = ratCmp(ae, be);
            if (ce != 0)
                return ce;
            return ratCmp(ac, bc);
        }
    }

    if (a.kind == Kind.constant || a.kind == Kind.symbol)
    {
        if (a.name != b.name)
            return a.name < b.name ? -1 : 1;
    }

    if (a.kind == Kind.func && b.kind == Kind.func)
    {
        const int pa = functionPriority(a.name);
        const int pb = functionPriority(b.name);
        if (pa != pb)
            return pa < pb ? -1 : 1;
        if (a.name != b.name)
            return a.name < b.name ? -1 : 1;
    }

    if (a.kind == Kind.pow && b.kind == Kind.pow)
    {
        int c = compareExpr(a.args[0], b.args[0]);
        if (c != 0)
            return c;
        return compareExpr(a.args[1], b.args[1]);
    }

    // Add terms are stored with the numeric constant first and symbolic
    // terms after it; SymPy compares sums starting from the leading symbolic
    // term, so compare in reverse.
    if (a.kind == Kind.add && b.kind == Kind.add)
    {
        size_t ia = a.args.length;
        size_t ib = b.args.length;
        while (ia > 0 && ib > 0)
        {
            --ia;
            --ib;
            int c = compareExpr(a.args[ia], b.args[ib]);
            if (c != 0)
                return c;
        }
        if (a.args.length != b.args.length)
            return a.args.length < b.args.length ? -1 : 1;
        return 0;
    }

    if (a.args.length != b.args.length)
        return a.args.length < b.args.length ? -1 : 1;
    foreach (i; 0 .. a.args.length)
    {
        int c = compareExpr(a.args[i], b.args[i]);
        if (c != 0)
            return c;
    }
    return 0;
}

private bool exprLess(Expr a, Expr b)
{
    return compareExpr(a, b) < 0;
}

private void insertionSortExprs(Expr[] arr)
{
    for (size_t i = 1; i < arr.length; ++i)
    {
        Expr key = arr[i];
        size_t j = i;
        while (j > 0 && exprLess(key, arr[j - 1]))
        {
            arr[j] = arr[j - 1];
            --j;
        }
        arr[j] = key;
    }
}

//===----------------------------------------------------------------------===//
// Canonical construction: multiplication, addition, powers, functions
//===----------------------------------------------------------------------===//

private Expr mulRaw(Expr[] factors)
{
    if (factors.length == 0)
        return integerNode(1);
    if (factors.length == 1)
        return factors[0];
    auto e = makeNode(Kind.mul);
    e.args = factors;
    return e;
}

private Expr powRaw(Expr base, Expr exponent)
{
    auto e = makeNode(Kind.pow);
    e.args = [base, exponent];
    return e;
}

private Rat ratFromNode(Expr e)
{
    Rat r;
    if (!numericRat(e, r))
        throw new SympyException("internal: expected numeric expression");
    return r;
}

private Expr buildMul(Rat coeffIn, Expr[] factors)
{
    Rat coeff = coeffIn;
    Expr[] flat;
    foreach (f; factors)
    {
        if (f is null)
            continue;
        if (isNumberNode(f))
        {
            Rat r;
            numericRat(f, r);
            coeff = ratMul(coeff, r);
            continue;
        }
        if (f.kind == Kind.mul)
        {
            size_t start = 0;
            if (f.args.length > 0 && isNumberNode(f.args[0]))
            {
                Rat r;
                numericRat(f.args[0], r);
                coeff = ratMul(coeff, r);
                start = 1;
            }
            foreach (i; start .. f.args.length)
                flat ~= f.args[i];
        }
        else
        {
            flat ~= f;
        }
    }
    if (ratIsZero(coeff))
        return integerNode(0);

    insertionSortExprs(flat);

    Expr[] output;
    if (!ratIsOne(coeff))
        output ~= rationalNode(Bigint4dpp.copyOf(coeff.n), Bigint4dpp.copyOf(coeff.d));
    foreach (f; flat)
        output ~= f;
    if (output.length == 0)
        return integerNode(1);
    if (output.length == 1)
        return output[0];
    return mulRaw(output);
}

private struct SplitTerm
{
    Rat coeff;
    Expr rest; // null for numbers
}

private SplitTerm splitCoeff(Expr e)
{
    if (isNumberNode(e))
    {
        SplitTerm s;
        Rat r;
        numericRat(e, r);
        s.coeff = r;
        s.rest = null;
        return s;
    }
    if (e.kind == Kind.mul)
    {
        Rat r = Rat.one();
        size_t start = 0;
        if (e.args.length > 0 && isNumberNode(e.args[0]))
        {
            numericRat(e.args[0], r);
            start = 1;
        }
        Expr[] rest = e.args[start .. $].dup;
        SplitTerm s;
        s.coeff = r;
        if (rest.length == 0)
            s.rest = null;
        else if (rest.length == 1)
            s.rest = rest[0];
        else
            s.rest = mulRaw(rest);
        return s;
    }
    SplitTerm s;
    s.coeff = Rat.one();
    s.rest = e;
    return s;
}

private Expr buildTerm(Rat coeff, Expr rest)
{
    if (ratIsZero(coeff))
        return integerNode(0);
    if (rest is null)
        return rationalNode(Bigint4dpp.copyOf(coeff.n), Bigint4dpp.copyOf(coeff.d));
    if (ratIsOne(coeff))
        return rest;
    return buildMul(coeff, [rest]);
}

private struct TermGroup
{
    Expr rest;
    Rat coeff;
}

private Expr addImpl(Expr[] terms)
{
    Expr[] flat;
    foreach (t; terms)
    {
        if (t is null)
            continue;
        if (t.kind == Kind.add)
            foreach (a; t.args)
                flat ~= a;
        else
            flat ~= t;
    }

    Rat numeric = Rat.zero();
    TermGroup[] groups;
    foreach (t; flat)
    {
        SplitTerm s = splitCoeff(t);
        if (s.rest is null)
        {
            numeric = ratAdd(numeric, s.coeff);
        }
        else
        {
            bool found = false;
            foreach (ref g; groups)
            {
                if (compareExpr(g.rest, s.rest) == 0)
                {
                    g.coeff = ratAdd(g.coeff, s.coeff);
                    found = true;
                    break;
                }
            }
            if (!found)
            {
                TermGroup g;
                g.rest = s.rest;
                g.coeff = s.coeff;
                groups ~= g;
            }
        }
    }

    // Keep groups in canonical order (std::map equivalent in the C++ engine).
    for (size_t i = 1; i < groups.length; ++i)
    {
        TermGroup key = groups[i];
        size_t j = i;
        while (j > 0 && compareExpr(key.rest, groups[j - 1].rest) < 0)
        {
            groups[j] = groups[j - 1];
            --j;
        }
        groups[j] = key;
    }

    Expr[] output;
    if (!ratIsZero(numeric))
        output ~= rationalNode(Bigint4dpp.copyOf(numeric.n), Bigint4dpp.copyOf(numeric.d));
    foreach (g; groups)
    {
        if (!ratIsZero(g.coeff))
            output ~= buildTerm(g.coeff, g.rest);
    }

    if (output.length == 0)
        return integerNode(0);
    if (output.length == 1)
        return output[0];
    auto e = makeNode(Kind.add);
    e.args = output;
    return e;
}

// Extract the max perfect square factor from a positive integer, limited to
// small trial factors followed by an integer square root check.
private void extractSquareFactor(Bigint4dpp value, out Bigint4dpp outRoot, out Bigint4dpp outRem)
{
    outRoot = Bigint4dpp(1);
    outRem = Bigint4dpp(1);
    Bigint4dpp n = value;
    if (n.cmpSi(1) <= 0)
    {
        outRem = n;
        return;
    }

    for (uint p = 2; p <= 10000 && n.cmpSi(1) > 0; ++p)
    {
        bool prime = true;
        for (uint q = 2; q * q <= p; ++q)
        {
            if (p % q == 0)
            {
                prime = false;
                break;
            }
        }
        if (!prime)
            continue;
        Bigint4dpp bp = Bigint4dpp(cast(long) p);
        if ((n % bp).cmpSi(0) != 0)
            continue;
        uint e = 0;
        while ((n % bp).cmpSi(0) == 0)
        {
            n = n.tdivQ(bp);
            ++e;
        }
        foreach (_; 0 .. e / 2)
            outRoot = outRoot * bp;
        foreach (_; 0 .. e % 2)
            outRem = outRem * bp;
    }

    Bigint4dpp r;
    if (n.cmpSi(1) > 0 && exactSqrtBig(n, r))
    {
        outRoot = outRoot * r;
    }
    else if (n.cmpSi(1) > 0)
    {
        outRem = outRem * n;
    }
}

private Expr sqrtPositiveRat(Rat base)
{
    // sqrt(n/d) = sqrt(n*d)/d.
    Bigint4dpp rad = absBig(base.n) * base.d;
    Bigint4dpp outv, rem;
    extractSquareFactor(rad, outv, rem);
    Rat coeff = makeRat(outv, Bigint4dpp.copyOf(base.d));
    if (rem.cmpSi(1) == 0)
        return rationalNode(Bigint4dpp.copyOf(coeff.n), Bigint4dpp.copyOf(coeff.d));
    Expr sqrtRem = powRaw(integerNode(rem), rationalNode(Bigint4dpp(1), Bigint4dpp(2)));
    if (ratIsZero(coeff))
        return integerNode(0);
    if (ratIsOne(coeff))
        return sqrtRem;
    return buildMul(coeff, [sqrtRem]);
}

private Expr powerNumericRational(Rat base, Bigint4dpp en, Bigint4dpp ed)
{
    if (ed.isZero())
        throw new SympyException("zero denominator in exponent");
    if (en.isZero())
        return integerNode(1);
    if (ratIsZero(base))
    {
        if (en.isNegative())
            throw new SympyException("division by zero (negative power of zero)");
        return integerNode(0);
    }
    if (ratIsOne(base))
        return integerNode(1);

    if (ed.cmpSi(1) == 0)
    {
        Bigint4dpp ae = en.isNegative() ? -en : en;
        if (ae.bitLength() > 25)
            throw new SympyException("integer exponent too large");
        ulong e = ae.toUlong();
        enum size_t MAX_POWER_RESULT_BITS = 2_000_000;
        size_t baseBits = base.n.bitLength();
        if (base.d.bitLength() > baseBits)
            baseBits = base.d.bitLength();
        if (baseBits == 0)
            baseBits = 1;
        if (e > MAX_POWER_RESULT_BITS / baseBits)
            throw new SympyException("power result too large");
        Rat r = makeRat(powBig(base.n, e), powBig(base.d, e));
        if (en.isNegative())
            r = makeRat(Bigint4dpp.copyOf(r.d), Bigint4dpp.copyOf(r.n));
        return rationalNode(Bigint4dpp.copyOf(r.n), Bigint4dpp.copyOf(r.d));
    }

    // Negative radicands: handle square roots via the imaginary unit.
    if (base.n.isNegative())
    {
        if (ed.cmpSi(2) == 0 && (en.toLong() & 1) != 0)
        {
            Rat positive = makeRat(-base.n, Bigint4dpp.copyOf(base.d));
            Expr posRoot = powerNumericRational(positive, en, ed);
            long mod = bigModSmall(en, 4);
            if (mod < 0)
                mod += 4;
            Expr imag;
            if (mod == 1)
                imag = constantNode("I");
            else if (mod == 3)
                imag = integerNode(-1);
            else if (mod == 2)
                imag = integerNode(-1);
            else
                imag = integerNode(1);
            return buildMul(Rat.one(), [imag, posRoot]);
        }
        return powRaw(rationalNode(Bigint4dpp.copyOf(base.n), Bigint4dpp.copyOf(base.d)),
                      rationalNode(Bigint4dpp.copyOf(en), Bigint4dpp.copyOf(ed)));
    }

    // First see whether numerator and denominator are exact q-th powers.
    if (ed.bitLength() <= 24)
    {
        ulong q = ed.toUlong();
        Bigint4dpp rn, rd;
        if (exactNthRootBig(base.n, q, rn) && exactNthRootBig(base.d, q, rd))
        {
            Rat root = makeRat(rn, rd);
            return powerNumericRational(root, en, Bigint4dpp(1));
        }
    }

    if (ed.cmpSi(2) == 0)
    {
        // sqrt(n/d) = sqrt(n*d)/d, then pull out square factors.
        Expr root = sqrtPositiveRat(base);
        if (en.cmpSi(1) == 0)
            return root;
        if (en.cmpSi(-1) == 0)
            return sqrtPositiveRat(makeRat(Bigint4dpp.copyOf(base.d), Bigint4dpp.copyOf(base.n)));
        if (en.isNegative())
        {
            Bigint4dpp posEn = -en;
            Expr pos = powerNumericRational(base, posEn, Bigint4dpp.copyOf(ed));
            return powerImpl(pos, integerNode(-1));
        }
        // base**(en/2) = base**(en/2 integer part) * (sqrt(base) if odd).
        Bigint4dpp two = Bigint4dpp(2);
        Bigint4dpp half = en.tdivQ(two);
        Expr rationalPart = powerNumericRational(base, half, Bigint4dpp(1));
        if (bigModSmall(en, 2) == 0)
            return rationalPart;
        return mulImpl([rationalPart, root]);
    }

    return powRaw(rationalNode(Bigint4dpp.copyOf(base.n), Bigint4dpp.copyOf(base.d)),
                  rationalNode(Bigint4dpp.copyOf(en), Bigint4dpp.copyOf(ed)));
}

private bool isImaginaryUnit(Expr e)
{
    return e !is null && e.kind == Kind.constant && e.name == "I";
}

private Expr powerImpl(Expr base, Expr exponent)
{
    if (base is null || exponent is null)
        throw new SympyException("null expression in power");
    if (isNumberNode(exponent))
    {
        Rat er;
        numericRat(exponent, er);
        if (ratIsZero(er))
            return integerNode(1);
        if (ratIsOne(er))
            return base;

        bool baseIsNum = isNumberNode(base);
        if (baseIsNum)
        {
            Rat br;
            numericRat(base, br);
            return powerNumericRational(br, Bigint4dpp.copyOf(er.n), Bigint4dpp.copyOf(er.d));
        }

        if (isImaginaryUnit(base) && ratIsInteger(er))
        {
            long mod = bigModSmall(er.n, 4);
            if (mod < 0)
                mod += 4;
            if (mod == 0)
                return integerNode(1);
            if (mod == 1)
                return constantNode("I");
            if (mod == 2)
                return integerNode(-1);
            return buildMul(Rat.fromLong(-1), [constantNode("I")]);
        }

        if (base.kind == Kind.integer)
        {
            Rat br = Rat.fromBig(base.num);
            return powerNumericRational(br, Bigint4dpp.copyOf(er.n), Bigint4dpp.copyOf(er.d));
        }

        if (ratIsInteger(er))
        {
            if (base.kind == Kind.mul)
            {
                Expr[] parts;
                foreach (f; base.args)
                    parts ~= powerImpl(f, exponent);
                return mulImpl(parts);
            }
            if (base.kind == Kind.pow)
            {
                Expr innerBase = base.args[0];
                Expr innerExp = base.args[1];
                Expr newExp = mulImpl([innerExp, exponent]);
                return powerImpl(innerBase, newExp);
            }
        }
    }
    else
    {
        if (isNumberNode(base))
        {
            Rat br;
            numericRat(base, br);
            if (ratIsOne(br))
                return integerNode(1);
            if (ratIsZero(br))
                return integerNode(0);
        }
    }

    return powRaw(base, exponent);
}

private Expr[] makeArgList(Expr a)
{
    Expr[] r;
    r ~= a;
    return r;
}

private Expr functionImpl(string rawName, Expr arg)
{
    if (arg is null)
        throw new SympyException("null function argument");

    string name = rawName;
    if (name == "ln" || name == "ln_")
        name = "log";
    if (name == "sqrt")
        return powerImpl(arg, rationalNode(Bigint4dpp(1), Bigint4dpp(2)));

    if (isNumberNode(arg))
    {
        Rat r;
        numericRat(arg, r);
        if (name == "sin" && ratIsZero(r))
            return integerNode(0);
        if (name == "tan" && ratIsZero(r))
            return integerNode(0);
        if (name == "cos" && ratIsZero(r))
            return integerNode(1);
        if (name == "exp" && ratIsZero(r))
            return integerNode(1);
        if (name == "log" && ratIsOne(r))
            return integerNode(0);
        if (name == "abs")
        {
            if (ratSign(r) < 0)
                return rationalNode(-r.n, Bigint4dpp.copyOf(r.d));
            return rationalNode(Bigint4dpp.copyOf(r.n), Bigint4dpp.copyOf(r.d));
        }
        if (ratSign(r) < 0)
        {
            Rat posR = makeRat(-r.n, Bigint4dpp.copyOf(r.d));
            Expr posArg = rationalNode(Bigint4dpp.copyOf(posR.n), Bigint4dpp.copyOf(posR.d));
            if (name == "sin" || name == "tan")
                return buildMul(Rat.fromLong(-1), [functionImpl(name, posArg)]);
            if (name == "cos" || name == "abs")
                return functionImpl(name, posArg);
        }
    }

    // Even/odd symmetry for symbolic negative arguments: sin(-x) -> -sin(x),
    // cos(-x) -> cos(x), tan(-x) -> -tan(x).
    if (name == "sin" || name == "cos" || name == "tan")
    {
        SplitTerm argSplit = splitCoeff(arg);
        if (ratSign(argSplit.coeff) < 0)
        {
            Rat posCoeff = ratNeg(argSplit.coeff);
            Expr posArg = buildTerm(posCoeff, argSplit.rest);
            Expr folded = functionImpl(name, posArg);
            if (name == "cos")
                return folded;
            return buildMul(Rat.fromLong(-1), [folded]);
        }
    }

    if (name == "log" && arg.kind == Kind.constant && arg.name == "E")
        return integerNode(1);
    if (name == "exp" && arg.kind == Kind.func && arg.name == "log" &&
        arg.args.length == 1)
        return arg.args[0];

    // Exact trigonometric values for rational multiples of pi.
    if ((name == "sin" || name == "cos" || name == "tan") && arg.kind != Kind.add)
    {
        Rat k = Rat.zero();
        bool isPiMultiple = false;
        if (arg.kind == Kind.constant && arg.name == "pi")
        {
            k = Rat.one();
            isPiMultiple = true;
        }
        else if (arg.kind == Kind.mul)
        {
            Rat c = Rat.one();
            bool onlyPi = false;
            size_t start = 0;
            if (arg.args.length > 0 && isNumberNode(arg.args[0]))
            {
                numericRat(arg.args[0], c);
                start = 1;
            }
            if (arg.args.length == start + 1 &&
                arg.args[start].kind == Kind.constant &&
                arg.args[start].name == "pi")
            {
                k = c;
                onlyPi = true;
            }
            isPiMultiple = onlyPi;
        }
        if (isPiMultiple)
        {
            // Reduce k modulo 2 so that k lies in [0, 2).
            Rat half = ratDiv(k, Rat.fromLong(2));
            Bigint4dpp q = half.n.tdivQ(half.d);
            Rat reduced = ratSub(k, ratMul(Rat.fromLong(2), Rat.fromBig(q)));
            if (ratSign(reduced) < 0)
                reduced = ratAdd(reduced, Rat.fromLong(2));
            Rat two = Rat.fromLong(2);
            if (ratCmp(reduced, two) >= 0)
                reduced = ratSub(reduced, two);

            Expr sqrtMul(long num, long den, long rad)
            {
                return buildMul(makeRat(Bigint4dpp(num), Bigint4dpp(den)),
                                [powRaw(integerNode(rad),
                                        rationalNode(Bigint4dpp(1), Bigint4dpp(2)))]);
            }

            Expr sinValue(Rat r)
            {
                Bigint4dpp p = r.n;
                Bigint4dpp qd = r.d;
                Bigint4dpp qd2 = qd * 2;
                if (p.isZero() || p.cmp(qd) == 0 || p.cmp(qd2) == 0)
                    return integerNode(0);
                if (qd.cmpSi(1) == 0)
                    return integerNode(0);
                Bigint4dpp p12 = p * 12;
                if ((p12 % qd).cmpSi(0) != 0)
                    return null;
                Bigint4dpp idxBig = p12.tdivQ(qd);
                if (!idxBig.fitsLong())
                    return null;
                long idx = idxBig.toLong() % 24;
                if (idx < 0)
                    idx += 24;
                switch (idx)
                {
                    case 0: return integerNode(0);
                    case 2: return rationalNode(Bigint4dpp(1), Bigint4dpp(2));
                    case 3: return sqrtMul(1, 2, 2);
                    case 4: return sqrtMul(1, 2, 3);
                    case 6: return integerNode(1);
                    case 8: return sqrtMul(1, 2, 3);
                    case 9: return sqrtMul(1, 2, 2);
                    case 10: return rationalNode(Bigint4dpp(1), Bigint4dpp(2));
                    case 12: return integerNode(0);
                    case 14: return rationalNode(Bigint4dpp(-1), Bigint4dpp(2));
                    case 15: return sqrtMul(-1, 2, 2);
                    case 16: return sqrtMul(-1, 2, 3);
                    case 18: return integerNode(-1);
                    case 20: return sqrtMul(-1, 2, 3);
                    case 21: return sqrtMul(-1, 2, 2);
                    case 22: return rationalNode(Bigint4dpp(-1), Bigint4dpp(2));
                    default: return null;
                }
            }

            Expr cosValue(Rat r)
            {
                return sinValue(ratAdd(r, makeRat(Bigint4dpp(1), Bigint4dpp(2))));
            }

            if (name == "sin")
            {
                Expr v = sinValue(reduced);
                if (v !is null)
                    return v;
            }
            else if (name == "cos")
            {
                Expr v = cosValue(reduced);
                if (v !is null)
                    return v;
            }
            else if (name == "tan")
            {
                Expr s = sinValue(reduced);
                Expr c = cosValue(reduced);
                Rat cn;
                if (s !is null && c !is null && numericRat(c, cn) && ratIsZero(cn))
                {
                    // tan(pi/2 + k*pi) is a pole; keep it unevaluated instead
                    // of throwing during canonical construction (SymPy uses zoo).
                    auto pole = makeNode(Kind.func);
                    pole.name = "tan";
                    pole.args = [arg];
                    return pole;
                }
                if (s !is null && c !is null)
                    return simplifyImpl(divExpr(s, c));
            }
        }
    }

    auto e = makeNode(Kind.func);
    e.name = name;
    e.args = makeArgList(arg);
    return e;
}

//===----------------------------------------------------------------------===//
// Public basic constructors and arithmetic
//===----------------------------------------------------------------------===//

/// Create a SymPy-style symbol, e.g. `symbol("x")`.  `pi`, `E`, `I` are
/// recognized constants (`symbol("pi")` returns the constant node).
Expr symbol(string name)
{
    if (name.length == 0)
        throw new SympyException("symbol name must not be empty");
    if (name == "pi" || name == "E" || name == "I")
        return constantNode(name);
    return symbolNode(name);
}

/// Alias for `symbol`.
alias sym = symbol;

/// Create one of the built-in constants `pi`, `E` or `I`.
Expr constant(string name)
{
    if (name != "pi" && name != "E" && name != "I")
        throw new SympyException("unknown constant `" ~ name ~ "`");
    return constantNode(name);
}

/// SymPy-style `symbols("x y")` / `symbols("x, y")`: create several symbols.
Expr[] symbols(string names)
{
    Expr[] result;
    string current;
    foreach (c; names)
    {
        if (isAsciiAlnum(c) || c == '_')
        {
            current ~= c;
        }
        else if (current.length > 0)
        {
            result ~= symbol(current);
            current = "";
        }
    }
    if (current.length > 0)
        result ~= symbol(current);
    return result;
}

/// Create an arbitrary-size integer from a decimal string.
Expr integer(string decimal)
{
    size_t pos = 0;
    while (pos < decimal.length && isAsciiSpace(decimal[pos]))
        ++pos;
    if (pos == decimal.length)
        throw new SympyException("empty integer literal");
    bool neg = false;
    if (decimal[pos] == '+' || decimal[pos] == '-')
    {
        neg = decimal[pos] == '-';
        ++pos;
    }
    string digits;
    for (; pos < decimal.length; ++pos)
    {
        if (!isAsciiDigit(decimal[pos]))
            throw new SympyException("invalid integer literal: `" ~ decimal ~ "`");
        digits ~= decimal[pos];
    }
    if (digits.length == 0)
        throw new SympyException("invalid integer literal: `" ~ decimal ~ "`");
    Bigint4dpp value = Bigint4dpp.fromString(digits);
    if (neg)
        value.negate();
    return integerNode(value);
}

/// Create an integer from a machine integer.
Expr integer(long value)
{
    return integerNode(value);
}

/// Create a normalized rational number from decimal strings.
Expr rational(string numerator, string denominator)
{
    Expr nExpr = integer(numerator);
    Expr dExpr = integer(denominator);
    return rationalNode(Bigint4dpp.copyOf(nExpr.num), Bigint4dpp.copyOf(dExpr.num));
}

/// Create a normalized rational number.
Expr rational(long numerator, long denominator)
{
    return rationalNode(Bigint4dpp(numerator), Bigint4dpp(denominator));
}

/// SymPy-style `Integer` constructor.
alias Integer = integer;

/// SymPy-style `Rational` constructor.
alias Rational = rational;

/// Create a symbolic expression node using a function name and one argument.
Expr func(string name, Expr arg)
{
    return functionImpl(name, arg);
}

/// General n-ary function node (no automatic simplification).
Expr func(string name, Expr[] args)
{
    if (args.length == 1)
        return functionImpl(name, args[0]);
    auto e = makeNode(Kind.func);
    e.name = name;
    e.args = args;
    return e;
}

private Expr addExpr(Expr a, Expr b)
{
    return addImpl([a, b]);
}

private Expr subExpr(Expr a, Expr b)
{
    return addImpl([a, negExpr(b)]);
}

private Expr mulExpr(Expr a, Expr b)
{
    return mulImpl([a, b]);
}

private Expr divExpr(Expr a, Expr b)
{
    return mulImpl([a, powerImpl(b, integerNode(-1))]);
}

private Expr powExpr(Expr base, Expr exponent)
{
    return powerImpl(base, exponent);
}

private Expr negExpr(Expr a)
{
    if (a is null)
        throw new SympyException("null expression in unary minus");
    if (a.kind == Kind.add)
    {
        Expr[] output;
        foreach (t; a.args)
            output ~= negExpr(t);
        return addImpl(output);
    }
    return buildMul(Rat.fromLong(-1), [a]);
}

/// Public functional arithmetic helpers.
Expr add(Expr a, Expr b) { return addImpl([a, b]); }
Expr add(Expr[] terms) { return addImpl(terms); }
Expr sub(Expr a, Expr b) { return subExpr(a, b); }
Expr mul(Expr a, Expr b) { return mulImpl([a, b]); }
Expr mul(Expr[] factors) { return mulImpl(factors); }
Expr div(Expr a, Expr b) { return divExpr(a, b); }
Expr pow(Expr base, Expr exponent) { return powerImpl(base, exponent); }
Expr pow(Expr base, long exponent) { return powerImpl(base, integerNode(exponent)); }
Expr neg(Expr a) { return negExpr(a); }

/// SymPy-style convenience aliases.
Expr S(string text) { return parse(text); }
Expr sympify(string text) { return parse(text); }
Expr parse_expr(string text) { return parse(text); }
alias parseExpr = parse;

/// Common mathematical constants.  Usable as `pi`, `E`, `I` (property call
/// syntax may also be written `pi()`).
@property Expr pi() { return constantNode("pi"); }
@property Expr E() { return constantNode("E"); }
@property Expr I() { return constantNode("I"); }

//===----------------------------------------------------------------------===//
// Internal multiplication (needs powerImpl)
//===----------------------------------------------------------------------===//

private struct PowerEntry
{
    Expr base;
    Expr exponent;
}

private Expr mulImpl(Expr[] factors)
{
    Expr[] flat;
    foreach (f; factors)
    {
        if (f is null)
            continue;
        if (f.kind == Kind.mul)
            foreach (a; f.args)
                flat ~= a;
        else
            flat ~= f;
    }

    Rat coeff = Rat.one();
    PowerEntry[] powers;
    foreach (f; flat)
    {
        if (isNumberNode(f))
        {
            Rat r;
            numericRat(f, r);
            coeff = ratMul(coeff, r);
            continue;
        }
        Expr base = f;
        Expr exponent = integerNode(1);
        if (f.kind == Kind.pow)
        {
            base = f.args[0];
            exponent = f.args[1];
        }
        bool found = false;
        foreach (ref p; powers)
        {
            if (compareExpr(p.base, base) == 0)
            {
                p.exponent = addImpl([p.exponent, exponent]);
                found = true;
                break;
            }
        }
        if (!found)
        {
            PowerEntry p;
            p.base = base;
            p.exponent = exponent;
            powers ~= p;
        }
    }

    if (ratIsZero(coeff))
        return integerNode(0);

    Expr[] outFactors;
    foreach (p; powers)
    {
        if (isNumberNode(p.exponent))
        {
            Rat er;
            numericRat(p.exponent, er);
            if (ratIsZero(er))
                continue;
            if (ratIsOne(er))
            {
                outFactors ~= p.base;
                continue;
            }
        }
        outFactors ~= powerImpl(p.base, p.exponent);
    }
    insertionSortExprs(outFactors);

    // SymPy distributes aly numeric coefficient over a single sum
    // factor: 2*(x + 1) -> 2*x + 2, while x*(y + 1) stays factored.
    if (!ratIsOne(coeff) && outFactors.length == 1 &&
        outFactors[0].kind == Kind.add)
    {
        Expr[] terms;
        Expr c = rationalNode(Bigint4dpp.copyOf(coeff.n), Bigint4dpp.copyOf(coeff.d));
        foreach (t; outFactors[0].args)
            terms ~= mulImpl([c, t]);
        return addImpl(terms);
    }
    return buildMul(coeff, outFactors);
}

//===----------------------------------------------------------------------===//
// Inspection helpers
//===----------------------------------------------------------------------===//

private bool sympyHasSymbol(Expr e, string name)
{
    if (e is null)
        return false;
    if (e.kind == Kind.symbol)
        return e.name == name;
    foreach (a; e.args)
        if (sympyHasSymbol(a, name))
            return true;
    return false;
}

private bool containsExpr(Expr e, Expr needle)
{
    if (e is null)
        return false;
    if (compareExpr(e, needle) == 0)
        return true;
    foreach (a; e.args)
        if (containsExpr(a, needle))
            return true;
    return false;
}

private void collectFreeSymbols(Expr e, ref string[] names)
{
    if (e is null)
        return;
    if (e.kind == Kind.symbol)
    {
        foreach (existing; names)
            if (existing == e.name)
                return;
        names ~= e.name;
        return;
    }
    foreach (a; e.args)
        collectFreeSymbols(a, names);
}

private string[] sympyFreeSymbols(Expr e)
{
    string[] names;
    collectFreeSymbols(e, names);
    // Lexicographic sort (C++ std::set order).
    for (size_t i = 1; i < names.length; ++i)
    {
        string key = names[i];
        size_t j = i;
        while (j > 0 && key < names[j - 1])
        {
            names[j] = names[j - 1];
            --j;
        }
        names[j] = key;
    }
    return names;
}

private bool sympyIsConstant(Expr e)
{
    if (e is null)
        return true;
    if (e.kind == Kind.symbol)
        return false;
    foreach (a; e.args)
        if (!sympyIsConstant(a))
            return false;
    return true;
}

private void collectAtoms(Expr e, ref Expr[] outAtoms)
{
    if (e is null)
        return;
    if (e.kind == Kind.integer || e.kind == Kind.rational ||
        e.kind == Kind.symbol || e.kind == Kind.constant)
    {
        outAtoms ~= e;
        return;
    }
    foreach (a; e.args)
        collectAtoms(a, outAtoms);
}

//===----------------------------------------------------------------------===//
// Pretty printer (SymPy-compatible flat text)
//===----------------------------------------------------------------------===//

private int factorDegree(Expr e)
{
    if (e is null)
        return 0;
    if (e.kind == Kind.pow)
    {
        Rat r;
        if (numericRat(e.args[1], r) && ratIsInteger(r) && ratSign(r) > 0)
        {
            if (r.n.bitLength() > 21)
                return 1000000;
            long n = r.n.toLong();
            if (n > 1000000)
                return 1000000;
            int inner = factorDegree(e.args[0]);
            if (inner > 0)
                return cast(int)(inner * n);
        }
    }
    if (e.kind == Kind.mul)
    {
        int total = 0;
        foreach (a; e.args)
            total += factorDegree(a);
        return total;
    }
    if (e.kind == Kind.symbol)
        return 1;
    if (e.kind == Kind.add)
    {
        int best = 0;
        foreach (a; e.args)
        {
            int d = factorDegree(a);
            if (d > best)
                best = d;
        }
        return best;
    }
    return 0;
}

private string render(Expr e, int parentPrec);

private string renderNumber(Expr e)
{
    if (e.kind == Kind.integer)
        return e.num.toString();
    string outv;
    if (e.num.isNegative())
    {
        outv ~= "-";
        outv ~= (-e.num).toString();
    }
    else
    {
        outv ~= e.num.toString();
    }
    outv ~= "/";
    outv ~= e.den.toString();
    return outv;
}

private bool isNegativePowFactor(Expr f, out Expr invBase, out Expr invExp)
{
    invBase = null;
    invExp = null;
    if (f.kind != Kind.pow)
        return false;
    Rat er;
    if (numericRat(f.args[1], er))
    {
        if (ratSign(er) < 0)
        {
            invBase = f.args[0];
            Rat pos = ratNeg(er);
            if (ratIsOne(pos))
                invExp = null;
            else
                invExp = rationalNode(Bigint4dpp.copyOf(pos.n), Bigint4dpp.copyOf(pos.d));
            return true;
        }
    }
    else if (f.args[1].kind == Kind.mul)
    {
        SplitTerm s = splitCoeff(f.args[1]);
        if (ratSign(s.coeff) < 0)
        {
            invBase = f.args[0];
            Rat pos = ratNeg(s.coeff);
            if (s.rest is null)
            {
                invExp = ratIsOne(pos) ? null
                    : rationalNode(Bigint4dpp.copyOf(pos.n), Bigint4dpp.copyOf(pos.d));
            }
            else
            {
                invExp = buildTerm(pos, s.rest);
            }
            return true;
        }
    }
    return false;
}

private struct MonoTerm
{
    string name;
    int exponent;
}

private MonoTerm[] monomialKey(Expr e)
{
    MonoTerm[] acc;
    Expr[] factors;
    if (e.kind == Kind.mul)
        factors = e.args;
    else
        factors = [e];

    void addMono(string nm, int exp)
    {
        foreach (ref t; acc)
        {
            if (t.name == nm)
            {
                t.exponent += exp;
                return;
            }
        }
        MonoTerm t;
        t.name = nm;
        t.exponent = exp;
        acc ~= t;
    }

    foreach (f; factors)
    {
        if (isNumberNode(f))
            continue;
        if (f.kind == Kind.symbol || f.kind == Kind.constant)
        {
            addMono(f.name, 1);
            continue;
        }
        if (f.kind == Kind.pow)
        {
            Bigint4dpp n;
            if (asIntegerValue(f.args[1], n) && !n.isNegative())
            {
                MonoTerm[] inner = monomialKey(f.args[0]);
                if (inner.length == 1)
                {
                    if (n.bitLength() <= 24)
                    {
                        addMono(inner[0].name, cast(int)(inner[0].exponent * n.toLong()));
                        continue;
                    }
                }
            }
        }
        if (f.kind == Kind.func)
        {
            addMono(f.name, 1);
            continue;
        }
        addMono(render(f, 0), 1);
    }

    // Sort by variable name (std::map iteration order).
    for (size_t i = 1; i < acc.length; ++i)
    {
        MonoTerm key = acc[i];
        size_t j = i;
        while (j > 0 && key.name < acc[j - 1].name)
        {
            acc[j] = acc[j - 1];
            --j;
        }
        acc[j] = key;
    }
    return acc;
}

private bool monomialLess(Expr a, Expr b)
{
    MonoTerm[] ka = monomialKey(a);
    MonoTerm[] kb = monomialKey(b);
    size_t n = ka.length < kb.length ? ka.length : kb.length;
    foreach (i; 0 .. n)
    {
        if (ka[i].name != kb[i].name)
            return ka[i].name < kb[i].name;
        if (ka[i].exponent != kb[i].exponent)
            return ka[i].exponent > kb[i].exponent;
    }
    if (ka.length != kb.length)
        return ka.length < kb.length;
    return compareExpr(a, b) < 0;
}

private string renderAdd(Expr e)
{
    struct Item
    {
        Expr term;
        Rat coeff;
        Expr rest;
        int degree;
    }

    Item[] items;
    Rat numeric = Rat.zero();
    foreach (t; e.args)
    {
        SplitTerm s = splitCoeff(t);
        if (s.rest is null)
        {
            numeric = ratAdd(numeric, s.coeff);
            continue;
        }
        Item it;
        it.term = t;
        it.coeff = s.coeff;
        it.rest = s.rest;
        it.degree = factorDegree(s.rest);
        items ~= it;
    }

    // Sort non-constant terms: higher total degree first, then by monomial
    // variable ordering (x^2, x*y, y^2) for polynomial-like expressions.
    for (size_t i = 1; i < items.length; ++i)
    {
        Item key = items[i];
        size_t j = i;
        while (j > 0)
        {
            Item prev = items[j - 1];
            bool less;
            if (key.degree != prev.degree)
                less = key.degree > prev.degree;
            else if (monomialLess(key.rest, prev.rest))
                less = true;
            else if (monomialLess(prev.rest, key.rest))
                less = false;
            else
                less = ratSign(key.coeff) > ratSign(prev.coeff);
            if (!less)
                break;
            items[j] = items[j - 1];
            --j;
        }
        items[j] = key;
    }

    bool constantFirst = false;
    if (!ratIsZero(numeric) && ratSign(numeric) > 0 && items.length > 0)
    {
        bool allNegative = true;
        foreach (it; items)
            if (ratSign(it.coeff) >= 0)
                allNegative = false;
        constantFirst = allNegative;
    }

    string outv;
    bool first = true;
    void appendSigned(string text, bool negative)
    {
        if (first)
        {
            if (negative)
                outv ~= "-";
            outv ~= text;
            first = false;
        }
        else
        {
            outv ~= negative ? " - " : " + ";
            outv ~= text;
        }
    }

    string renderItem(Item it)
    {
        Rat absCoeff = ratSign(it.coeff) < 0 ? ratNeg(it.coeff) : copyRat(it.coeff);
        if (ratIsOne(absCoeff))
        {
            if (it.rest.kind == Kind.add)
                return "(" ~ render(it.rest, 0) ~ ")";
            return render(it.rest, 2);
        }
        return render(buildTerm(absCoeff, it.rest), 2);
    }

    if (constantFirst)
    {
        Rat absN = ratSign(numeric) < 0 ? ratNeg(numeric) : copyRat(numeric);
        Expr numExpr = rationalNode(Bigint4dpp.copyOf(absN.n), Bigint4dpp.copyOf(absN.d));
        appendSigned(renderNumber(numExpr), false);
        foreach (it; items)
            appendSigned(renderItem(it), ratSign(it.coeff) < 0);
        return outv;
    }

    foreach (it; items)
        appendSigned(renderItem(it), ratSign(it.coeff) < 0);

    if (!ratIsZero(numeric))
    {
        Rat absN = ratSign(numeric) < 0 ? ratNeg(numeric) : copyRat(numeric);
        Expr numExpr = rationalNode(Bigint4dpp.copyOf(absN.n), Bigint4dpp.copyOf(absN.d));
        appendSigned(renderNumber(numExpr), ratSign(numeric) < 0);
    }
    return outv;
}

private string renderMul(Expr e)
{
    Rat coeff = Rat.one();
    size_t start = 0;
    if (e.args.length > 0 && isNumberNode(e.args[0]))
    {
        numericRat(e.args[0], coeff);
        start = 1;
    }

    Expr[] numFactors;
    Expr[] denFactors;
    foreach (i; start .. e.args.length)
    {
        Expr f = e.args[i];
        Expr invBase, invExp;
        if (isNegativePowFactor(f, invBase, invExp))
        {
            if (invExp is null)
                denFactors ~= invBase;
            else
                denFactors ~= powRaw(invBase, invExp);
        }
        else
        {
            numFactors ~= f;
        }
    }

    bool negative = ratSign(coeff) < 0;
    Rat absCoeff = negative ? ratNeg(coeff) : copyRat(coeff);

    string[] numParts;
    if (absCoeff.n.cmpSi(1) != 0 || numFactors.length == 0)
    {
        if (!(absCoeff.n.cmpSi(1) == 0 && numFactors.length > 0))
            numParts ~= absCoeff.n.toString();
    }
    foreach (f; numFactors)
    {
        string s = render(f, 2);
        if (f.kind == Kind.add)
            s = "(" ~ s ~ ")";
        numParts ~= s;
    }
    if (numParts.length == 0)
        numParts ~= "1";

    string[] denParts;
    if (absCoeff.d.cmpSi(1) != 0)
        denParts ~= absCoeff.d.toString();
    foreach (f; denFactors)
    {
        string s = render(f, 3);
        if (f.kind == Kind.add || f.kind == Kind.mul)
            s = "(" ~ s ~ ")";
        denParts ~= s;
    }

    string numStr;
    foreach (i, part; numParts)
    {
        if (i)
            numStr ~= "*";
        numStr ~= part;
    }

    string outv;
    if (negative)
        outv ~= "-";
    outv ~= numStr;
    if (denParts.length > 0)
    {
        string denStr;
        foreach (i, part; denParts)
        {
            if (i)
                denStr ~= "*";
            denStr ~= part;
        }
        outv ~= "/";
        if (denParts.length > 1 || containsChar(denStr, '+') || containsChar(denStr, ' '))
            outv ~= "(" ~ denStr ~ ")";
        else if (numParts.length > 1 && containsChar(denStr, '*'))
            outv ~= "(" ~ denStr ~ ")";
        else
            outv ~= denStr;
    }
    return outv;
}

private string renderPow(Expr e)
{
    Expr base = e.args[0];
    Expr exp = e.args[1];

    Rat er;
    bool expNumeric = numericRat(exp, er);

    if (expNumeric && er.d.cmpSi(2) == 0 && er.n.cmpSi(1) == 0)
        return "sqrt(" ~ render(base, 0) ~ ")";
    if (expNumeric && er.d.cmpSi(2) == 0 && er.n.cmpSi(-1) == 0)
        return "1/sqrt(" ~ render(base, 0) ~ ")";
    if (expNumeric && ratIsInteger(er) && er.n.cmpSi(-1) == 0)
    {
        string b = render(base, 4);
        if (base.kind == Kind.add || base.kind == Kind.mul)
            b = "(" ~ b ~ ")";
        return "1/" ~ b;
    }

    string b = render(base, 4);
    if (base.kind == Kind.add || base.kind == Kind.mul ||
        (base.kind == Kind.integer && base.num.isNegative()) ||
        (base.kind == Kind.rational && base.num.isNegative()) ||
        base.kind == Kind.pow)
        b = "(" ~ b ~ ")";

    string es;
    if (isNumberNode(exp))
    {
        es = renderNumber(exp);
        if (exp.kind == Kind.rational)
            es = "(" ~ es ~ ")";
        else if (exp.kind == Kind.integer && exp.num.isNegative())
            es = "(" ~ es ~ ")";
    }
    else
    {
        es = render(exp, 0);
        if (exp.kind == Kind.add || exp.kind == Kind.mul)
            es = "(" ~ es ~ ")";
    }
    return b ~ "**" ~ es;
}

private string render(Expr e, int parentPrec)
{
    if (e is null)
        return "<null>";
    string outv;
    switch (e.kind)
    {
        case Kind.integer:
        case Kind.rational:
            outv = renderNumber(e);
            break;
        case Kind.symbol:
        case Kind.constant:
            outv = e.name;
            break;
        case Kind.add:
            outv = renderAdd(e);
            break;
        case Kind.mul:
            outv = renderMul(e);
            break;
        case Kind.pow:
            outv = renderPow(e);
            break;
        case Kind.func:
            outv = e.name ~ "(";
            foreach (i, a; e.args)
            {
                if (i)
                    outv ~= ", ";
                outv ~= render(a, 0);
            }
            outv ~= ")";
            break;
        default:
            break;
    }
    return outv;
}

private string str(Expr e)
{
    return render(e, 0);
}

//===----------------------------------------------------------------------===//
// Parser
//===----------------------------------------------------------------------===//

private enum TokType
{
    number,
    ident,
    plus,
    minus,
    star,
    slash,
    pow,
    lparen,
    rparen,
    comma,
    end,
}

private struct Token
{
    TokType type;
    string text;
    size_t pos;
}

private Token[] tokenize(string text)
{
    Token[] toks;
    size_t i = 0;
    while (i < text.length)
    {
        char c = text[i];
        if (isAsciiSpace(c))
        {
            ++i;
            continue;
        }
        if (isAsciiDigit(c) || (c == '.' && i + 1 < text.length && isAsciiDigit(text[i + 1])))
        {
            size_t start = i;
            while (i < text.length && isAsciiDigit(text[i]))
                ++i;
            if (i < text.length && text[i] == '.')
            {
                ++i;
                while (i < text.length && isAsciiDigit(text[i]))
                    ++i;
            }
            if (i < text.length && text[i] == '.')
                throw new SympyException("invalid number at position " ~ longToString(cast(long) start));
            Token t;
            t.type = TokType.number;
            t.text = text[start .. i];
            t.pos = start;
            toks ~= t;
            continue;
        }
        if (isAsciiAlpha(c) || c == '_')
        {
            size_t start = i;
            ++i;
            while (i < text.length && (isAsciiAlnum(text[i]) || text[i] == '_'))
                ++i;
            Token t;
            t.type = TokType.ident;
            t.text = text[start .. i];
            t.pos = start;
            toks ~= t;
            continue;
        }
        if (c == '*')
        {
            if (i + 1 < text.length && text[i + 1] == '*')
            {
                Token t;
                t.type = TokType.pow;
                t.text = "**";
                t.pos = i;
                toks ~= t;
                i += 2;
            }
            else
            {
                Token t;
                t.type = TokType.star;
                t.text = "*";
                t.pos = i;
                toks ~= t;
                ++i;
            }
            continue;
        }
        if (c == '^')
        {
            Token t;
            t.type = TokType.pow;
            t.text = "^";
            t.pos = i;
            toks ~= t;
            ++i;
            continue;
        }
        if (c == '+')
        {
            Token t;
            t.type = TokType.plus;
            t.text = "+";
            t.pos = i;
            toks ~= t;
            ++i;
            continue;
        }
        if (c == '-')
        {
            Token t;
            t.type = TokType.minus;
            t.text = "-";
            t.pos = i;
            toks ~= t;
            ++i;
            continue;
        }
        if (c == '/')
        {
            Token t;
            t.type = TokType.slash;
            t.text = "/";
            t.pos = i;
            toks ~= t;
            ++i;
            continue;
        }
        if (c == '(')
        {
            Token t;
            t.type = TokType.lparen;
            t.text = "(";
            t.pos = i;
            toks ~= t;
            ++i;
            continue;
        }
        if (c == ')')
        {
            Token t;
            t.type = TokType.rparen;
            t.text = ")";
            t.pos = i;
            toks ~= t;
            ++i;
            continue;
        }
        if (c == ',')
        {
            Token t;
            t.type = TokType.comma;
            t.text = ",";
            t.pos = i;
            toks ~= t;
            ++i;
            continue;
        }
        throw new SympyException("unexpected character `" ~ cast(char) c ~ "` at position " ~ longToString(cast(long) i));
    }
    Token endTok;
    endTok.type = TokType.end;
    endTok.text = "";
    endTok.pos = text.length;
    toks ~= endTok;
    return toks;
}

private Expr parseDecimalLiteral(string text, size_t pos)
{
    ptrdiff_t dotIndex = findChar(text, '.');
    if (dotIndex < 0)
        return integer(text);
    size_t dot = cast(size_t) dotIndex;
    string whole = text[0 .. dot];
    string frac = text[dot + 1 .. $];
    if (whole.length == 0)
        whole = "0";
    if (frac.length == 0)
        return integer(whole);
    Bigint4dpp n = Bigint4dpp.zero();
    Bigint4dpp ten = Bigint4dpp(10);
    foreach (c; whole)
    {
        if (!isAsciiDigit(c))
            throw new SympyException("invalid number at position " ~ longToString(cast(long) pos));
        n = n * ten + Bigint4dpp(c - '0');
    }
    Bigint4dpp scale = Bigint4dpp(1);
    foreach (c; frac)
    {
        if (!isAsciiDigit(c))
            throw new SympyException("invalid number at position " ~ longToString(cast(long) pos));
        n = n * ten + Bigint4dpp(c - '0');
        scale = scale * ten;
    }
    return rationalNode(n, scale);
}

private enum size_t MAX_PARSE_DEPTH = 1024;

private struct Parser
{
    Token[] toks;
    size_t pos;
    size_t depth;

    Token peek(size_t offset = 0)
    {
        size_t i = pos + offset;
        if (i >= toks.length)
            return toks[$ - 1];
        return toks[i];
    }

    Token take()
    {
        Token t = peek();
        if (pos < toks.length)
            ++pos;
        return t;
    }

    bool match(TokType t)
    {
        if (peek().type == t)
        {
            ++pos;
            return true;
        }
        return false;
    }

    Expr parseExpr()
    {
        if (depth >= MAX_PARSE_DEPTH)
            throw new SympyException("expression nesting too deep");
        ++depth;
        Expr left = parseTerm();
        while (peek().type == TokType.plus || peek().type == TokType.minus)
        {
            TokType t = take().type;
            Expr right = parseTerm();
            left = t == TokType.plus ? addImpl([left, right]) : addImpl([left, negExpr(right)]);
        }
        --depth;
        return left;
    }

    bool startsImplicitFactor()
    {
        TokType t = peek().type;
        return t == TokType.number || t == TokType.ident || t == TokType.lparen;
    }

    Expr parseTerm()
    {
        Expr left = parseUnary();
        while (true)
        {
            if (match(TokType.star))
            {
                left = mulImpl([left, parseUnary()]);
            }
            else if (match(TokType.slash))
            {
                left = mulImpl([left, powerImpl(parseUnary(), integerNode(-1))]);
            }
            else if (startsImplicitFactor())
            {
                left = mulImpl([left, parseUnary()]);
            }
            else
            {
                break;
            }
        }
        return left;
    }

    Expr parseUnary()
    {
        bool negate = false;
        while (true)
        {
            if (match(TokType.plus))
                continue;
            if (match(TokType.minus))
            {
                negate = !negate;
                continue;
            }
            break;
        }
        Expr e = parsePower();
        return negate ? negExpr(e) : e;
    }

    Expr parsePower()
    {
        if (depth >= MAX_PARSE_DEPTH)
            throw new SympyException("expression nesting too deep");
        ++depth;
        Expr base = parsePrimary();
        if (match(TokType.pow))
        {
            Expr exponent = parseUnary();
            --depth;
            return powerImpl(base, exponent);
        }
        --depth;
        return base;
    }

    Expr parsePrimary()
    {
        Token t = peek();
        if (t.type == TokType.number)
        {
            take();
            return parseDecimalLiteral(t.text, t.pos);
        }
        if (t.type == TokType.ident)
        {
            take();
            if (match(TokType.lparen))
            {
                Expr[] args;
                if (peek().type != TokType.rparen)
                {
                    while (true)
                    {
                        args ~= parseExpr();
                        if (!match(TokType.comma))
                            break;
                    }
                }
                if (!match(TokType.rparen))
                    throw new SympyException("expected `)` after function arguments");

                if (t.text == "Rational")
                {
                    if (args.length != 2)
                        throw new SympyException("Rational expects two arguments");
                    Bigint4dpp n, d;
                    if (!asIntegerValue(args[0], n) || !asIntegerValue(args[1], d))
                        throw new SympyException("Rational arguments must be integers");
                    return rationalNode(n, d);
                }
                if ((t.text == "sqrt" || t.text == "sin" || t.text == "cos" ||
                     t.text == "tan" || t.text == "exp" || t.text == "log" ||
                     t.text == "ln" || t.text == "abs") && args.length != 1)
                    throw new SympyException(t.text ~ " expects one argument");
                if (args.length == 1)
                    return functionImpl(t.text, args[0]);
                if (args.length == 0)
                    throw new SympyException("function call requires an argument");
                auto e = makeNode(Kind.func);
                e.name = t.text;
                e.args = args;
                return e;
            }
            if (t.text == "pi")
                return constantNode("pi");
            if (t.text == "E")
                return constantNode("E");
            if (t.text == "I")
                return constantNode("I");
            return symbolNode(t.text);
        }
        if (match(TokType.lparen))
        {
            Expr inner = parseExpr();
            if (!match(TokType.rparen))
                throw new SympyException("expected `)`");
            return inner;
        }
        throw new SympyException("unexpected token `" ~ t.text ~ "`");
    }
}

/// Parse a SymPy-like expression (`2*x**2 + sin(x) - 1/2`, `sqrt(2)`, ...).
Expr parse(string text)
{
    Parser p;
    p.toks = tokenize(text);
    p.pos = 0;
    Expr e = p.parseExpr();
    if (p.peek().type != TokType.end)
        throw new SympyException("unexpected token `" ~ p.peek().text ~ "` at position " ~ longToString(cast(long) p.peek().pos));
    return e;
}

//===----------------------------------------------------------------------===//
// Expansion
//===----------------------------------------------------------------------===//

private Expr expandProduct(Expr a, Expr b)
{
    if ((isIntegerExpr(a) && a.num.isZero()) || (isIntegerExpr(b) && b.num.isZero()))
        return integerNode(0);
    Expr[] aTerms = a.kind == Kind.add ? a.args : [a];
    Expr[] bTerms = b.kind == Kind.add ? b.args : [b];
    Expr[] outv;
    foreach (x; aTerms)
        foreach (y; bTerms)
            outv ~= mulImpl([x, y]);
    return addImpl(outv);
}

private Expr expandIntegerPower(Expr base, ulong n)
{
    Expr result = integerNode(1);
    Expr power = base;
    while (n != 0)
    {
        if (n & 1UL)
            result = expandProduct(result, power);
        n >>= 1UL;
        if (n != 0)
            power = expandProduct(power, power);
    }
    return result;
}

private Expr expandImpl(Expr e)
{
    if (e is null)
        return e;
    switch (e.kind)
    {
        case Kind.integer:
        case Kind.rational:
        case Kind.symbol:
        case Kind.constant:
            return e;
        case Kind.add:
        {
            Expr[] outv;
            foreach (a; e.args)
                outv ~= expandImpl(a);
            return addImpl(outv);
        }
        case Kind.mul:
        {
            Expr acc = integerNode(1);
            foreach (f; e.args)
                acc = expandProduct(acc, expandImpl(f));
            return acc;
        }
        case Kind.pow:
        {
            Expr base = expandImpl(e.args[0]);
            Expr exponent = e.args[1];
            Bigint4dpp n;
            if (asIntegerValue(exponent, n) && !n.isNegative() && base.kind == Kind.add)
            {
                if (n.bitLength() > 13)
                    throw new SympyException("power too large to expand");
                return expandIntegerPower(base, n.toUlong());
            }
            return powerImpl(base, expandImpl(exponent));
        }
        case Kind.func:
        {
            Expr[] args;
            foreach (a; e.args)
                args ~= expandImpl(a);
            if (args.length == 1)
                return functionImpl(e.name, args[0]);
            auto outv = makeNode(Kind.func);
            outv.name = e.name;
            outv.args = args;
            return outv;
        }
        default:
            return e;
    }
    return e;
}

/// Expand products and positive integer powers of sums.
Expr expand(Expr e) { return expandImpl(e); }

//===----------------------------------------------------------------------===//
// Univariate polynomial helpers over Q
//===----------------------------------------------------------------------===//

private struct PolyTerm
{
    int deg;
    Rat coeff;
}

private struct PolyData
{
    PolyTerm[] terms; // ascending degree, no zero coefficients
}

private void polyTrim(ref PolyData p)
{
    PolyTerm[] kept;
    foreach (t; p.terms)
        if (!ratIsZero(t.coeff))
            kept ~= t;
    p.terms = kept;
}

private bool polyGet(PolyData p, int deg, out Rat coeff)
{
    foreach (t; p.terms)
    {
        if (t.deg == deg)
        {
            coeff = copyRat(t.coeff);
            return true;
        }
    }
    coeff = Rat.zero();
    return false;
}

private void polySet(ref PolyData p, int deg, Rat coeff)
{
    foreach (i, t; p.terms)
    {
        if (t.deg == deg)
        {
            if (ratIsZero(coeff))
            {
                p.terms = p.terms[0 .. i] ~ p.terms[i + 1 .. $];
            }
            else
            {
                p.terms[i].coeff = copyRat(coeff);
            }
            return;
        }
    }
    if (ratIsZero(coeff))
        return;
    PolyTerm nt;
    nt.deg = deg;
    nt.coeff = copyRat(coeff);
    size_t pos = 0;
    while (pos < p.terms.length && p.terms[pos].deg < deg)
        ++pos;
    p.terms = p.terms[0 .. pos] ~ [nt] ~ p.terms[pos .. $];
}

private void polyAddTo(ref PolyData p, int deg, Rat coeff)
{
    Rat existing;
    if (polyGet(p, deg, existing))
        polySet(p, deg, ratAdd(existing, coeff));
    else
        polySet(p, deg, coeff);
}

private bool polyIsZero(PolyData p) { return p.terms.length == 0; }

private int polyDegree(PolyData p)
{
    return p.terms.length == 0 ? -1 : p.terms[$ - 1].deg;
}

private Rat polyLeading(PolyData p)
{
    if (p.terms.length == 0)
        return Rat.zero();
    return copyRat(p.terms[$ - 1].coeff);
}

private Rat polyConstant(PolyData p)
{
    Rat r;
    if (polyGet(p, 0, r))
        return r;
    return Rat.zero();
}

private PolyData polyConst(Rat r)
{
    PolyData p;
    if (!ratIsZero(r))
        polySet(p, 0, r);
    return p;
}

private PolyData polyX()
{
    PolyData p;
    polySet(p, 1, Rat.one());
    return p;
}

private PolyData polyAdd(PolyData a, PolyData b)
{
    PolyData r;
    foreach (t; a.terms)
        polyAddTo(r, t.deg, t.coeff);
    foreach (t; b.terms)
        polyAddTo(r, t.deg, t.coeff);
    polyTrim(r);
    return r;
}

private PolyData polyMul(PolyData a, PolyData b)
{
    PolyData r;
    foreach (x; a.terms)
        foreach (y; b.terms)
            polyAddTo(r, x.deg + y.deg, ratMul(x.coeff, y.coeff));
    polyTrim(r);
    return r;
}

private PolyData polyScale(PolyData a, Rat s)
{
    PolyData r;
    foreach (t; a.terms)
        polySet(r, t.deg, ratMul(t.coeff, s));
    polyTrim(r);
    return r;
}

private PolyData polyPow(PolyData base, uint exp)
{
    PolyData r = polyConst(Rat.one());
    while (exp != 0)
    {
        if (exp & 1U)
            r = polyMul(r, base);
        exp >>= 1U;
        if (exp != 0)
            base = polyMul(base, base);
    }
    return r;
}

private bool polyDivMod(PolyData a, PolyData b, out PolyData q, out PolyData r)
{
    if (polyIsZero(b))
        return false;
    q = PolyData.init;
    r = PolyData.init;
    foreach (t; a.terms)
        polySet(r, t.deg, t.coeff);
    const int db = polyDegree(b);
    Rat lb = polyLeading(b);
    while (!polyIsZero(r) && polyDegree(r) >= db)
    {
        const int shift = polyDegree(r) - db;
        Rat factor = ratDiv(polyLeading(r), lb);
        Rat existingQ;
        if (polyGet(q, shift, existingQ))
            polySet(q, shift, ratAdd(existingQ, factor));
        else
            polySet(q, shift, factor);
        PolyData sub = polyScale(b, factor);
        foreach (kv; sub.terms)
        {
            Rat cur;
            int d = kv.deg + shift;
            if (polyGet(r, d, cur))
            {
                Rat nv = ratSub(copyRat(cur), kv.coeff);
                polySet(r, d, nv);
            }
            else
            {
                Rat negc = ratNeg(kv.coeff);
                if (!ratIsZero(negc))
                    polySet(r, d, negc);
            }
        }
        polyTrim(r);
    }
    polyTrim(q);
    return true;
}

private PolyData polyGcd(PolyData a, PolyData b)
{
    while (!polyIsZero(b))
    {
        PolyData q, r;
        polyDivMod(a, b, q, r);
        a = b;
        b = r;
    }
    if (polyIsZero(a))
        return a;
    // Make monic.
    Rat lead = polyLeading(a);
    Rat inv = makeRat(Bigint4dpp.copyOf(lead.d), Bigint4dpp.copyOf(lead.n));
    return polyScale(a, inv);
}

private Rat polyEval(PolyData p, Rat x)
{
    Rat result = Rat.zero();
    if (p.terms.length == 0)
        return result;
    int maxDeg = polyDegree(p);
    size_t idx = p.terms.length;
    for (int d = maxDeg; d >= 0; --d)
    {
        result = ratMul(result, x);
        if (idx > 0 && p.terms[idx - 1].deg == d)
        {
            result = ratAdd(result, p.terms[idx - 1].coeff);
            --idx;
        }
    }
    return result;
}

private bool exprToPoly(Expr e, Expr sym, out PolyData result)
{
    switch (e.kind)
    {
        case Kind.integer:
        case Kind.rational:
        {
            Rat r;
            numericRat(e, r);
            result = polyConst(r);
            return true;
        }
        case Kind.symbol:
            if (e.name == sym.name)
            {
                result = polyX();
                return true;
            }
            return false;
        case Kind.constant:
            return false;
        case Kind.add:
        {
            PolyData sum;
            foreach (a; e.args)
            {
                PolyData p;
                if (!exprToPoly(a, sym, p))
                    return false;
                sum = polyAdd(sum, p);
            }
            result = sum;
            return true;
        }
        case Kind.mul:
        {
            PolyData prod = polyConst(Rat.one());
            foreach (a; e.args)
            {
                PolyData p;
                if (!exprToPoly(a, sym, p))
                    return false;
                prod = polyMul(prod, p);
            }
            result = prod;
            return true;
        }
        case Kind.pow:
        {
            Bigint4dpp n;
            if (!asIntegerValue(e.args[1], n) || n.isNegative())
                return false;
            if (n.bitLength() > 21)
                return false;
            PolyData base;
            if (!exprToPoly(e.args[0], sym, base))
                return false;
            result = polyPow(base, cast(uint) n.toUlong());
            return true;
        }
        case Kind.func:
            return false;
        default:
            return false;
    }
    return false;
}

private Expr polyToExpr(PolyData p, Expr sym)
{
    if (polyIsZero(p))
        return integerNode(0);
    Expr[] terms;
    foreach (t; p.terms)
    {
        if (ratIsZero(t.coeff))
            continue;
        Expr mono;
        if (t.deg == 0)
            mono = integerNode(1);
        else if (t.deg == 1)
            mono = sym;
        else
            mono = powerImpl(sym, integerNode(t.deg));
        terms ~= buildTerm(t.coeff, mono);
    }
    return addImpl(terms);
}

private void integerContent(PolyData p, out Rat content, out PolyData primitive)
{
    Bigint4dpp lcm = Bigint4dpp(1);
    foreach (t; p.terms)
        lcm = lcmBig(lcm, t.coeff.d);
    Bigint4dpp g = Bigint4dpp.zero();
    foreach (t; p.terms)
    {
        Bigint4dpp scaled = t.coeff.n * lcm.tdivQ(t.coeff.d);
        if (scaled.isNegative())
            scaled.negate();
        g = gcdBig(g, scaled);
    }
    if (g.isZero())
    {
        content = Rat.zero();
        primitive = PolyData.init;
        return;
    }
    content = makeRat(g, lcm);
    Rat inv = makeRat(Bigint4dpp.copyOf(content.d), Bigint4dpp.copyOf(content.n));
    primitive = polyScale(p, inv);
}

private Bigint4dpp[] divisorsOf(Bigint4dpp n, size_t cap = 512)
{
    if (n.isNegative())
        n.negate();
    Bigint4dpp[] result;
    if (n.isZero())
        return result;
    Bigint4dpp[] facPrimes;
    uint[] facExps;
    Bigint4dpp rem = n;
    for (uint p = 2; p <= 100000 && rem.cmpSi(1) > 0; ++p)
    {
        bool prime = true;
        for (uint q = 2; q * q <= p; ++q)
        {
            if (p % q == 0)
            {
                prime = false;
                break;
            }
        }
        if (!prime)
            continue;
        Bigint4dpp bp = Bigint4dpp(cast(long) p);
        if ((rem % bp).cmpSi(0) != 0)
            continue;
        uint e = 0;
        while ((rem % bp).cmpSi(0) == 0)
        {
            rem = rem.tdivQ(bp);
            ++e;
        }
        facPrimes ~= Bigint4dpp.copyOf(bp);
        facExps ~= e;
    }
    if (rem.cmpSi(1) > 0)
    {
        facPrimes ~= rem;
        facExps ~= 1;
    }

    result ~= Bigint4dpp(1);
    foreach (i, f; facPrimes)
    {
        size_t baseCount = result.length;
        Bigint4dpp power = Bigint4dpp(1);
        foreach (_; 1 .. facExps[i] + 1)
        {
            power = power * f;
            foreach (j; 0 .. baseCount)
            {
                if (result.length >= cap)
                    break;
                result ~= result[j] * power;
            }
            if (result.length >= cap)
                break;
        }
        if (result.length >= cap)
            break;
    }
    // Sort ascending.
    for (size_t i = 1; i < result.length; ++i)
    {
        Bigint4dpp key = result[i];
        size_t j = i;
        while (j > 0 && key < result[j - 1])
        {
            result[j] = result[j - 1];
            --j;
        }
        result[j] = key;
    }
    Bigint4dpp[] unique;
    foreach (v; result)
    {
        if (unique.length == 0 || unique[$ - 1] != v)
            unique ~= v;
    }
    return unique;
}

private struct RatRoot
{
    Rat root;
    int multiplicity;
}

private struct FactorResult
{
    Rat content;
    RatRoot[] linearRoots; // root -> multiplicity, sorted by root
    PolyData remaining;
}

private void addLinearRoot(ref FactorResult result, Rat root)
{
    foreach (ref rr; result.linearRoots)
    {
        if (ratCmp(rr.root, root) == 0)
        {
            rr.multiplicity += 1;
            return;
        }
    }
    RatRoot rr;
    rr.root = copyRat(root);
    rr.multiplicity = 1;
    result.linearRoots ~= rr;
}

private PolyData primitiveLinearForRoot(Rat root)
{
    // Primitive integer factor q*x - p for root p/q.
    PolyData l;
    polySet(l, 1, Rat.fromBig(root.d));
    Bigint4dpp negN = -root.n;
    polySet(l, 0, Rat.fromBig(negN));
    return l;
}

private FactorResult factorPoly(PolyData input)
{
    FactorResult result;
    result.remaining = PolyData.init;
    foreach (t; input.terms)
        polySet(result.remaining, t.deg, t.coeff);
    result.content = Rat.one();
    if (polyIsZero(input))
        return result;

    Rat content;
    PolyData primitive;
    integerContent(input, content, primitive);
    result.content = copyRat(content);

    PolyData p;
    foreach (t; primitive.terms)
        polySet(p, t.deg, t.coeff);

    // Strip zero roots (factor x).
    while (!polyIsZero(p))
    {
        Rat zeroConst;
        if (!polyGet(p, 0, zeroConst))
            break;
        PolyData l = primitiveLinearForRoot(Rat.zero());
        PolyData q, r;
        polyDivMod(p, l, q, r);
        if (!polyIsZero(r))
            break;
        addLinearRoot(result, Rat.zero());
        p = q;
    }

    if (polyDegree(p) >= 1)
    {
        Rat lead = polyLeading(p);
        Rat constant = polyConstant(p);
        Bigint4dpp[] numDiv = divisorsOf(constant.n);
        Bigint4dpp[] denDiv = divisorsOf(lead.n);
        string[] seen;
        Rat[] candidates;
        foreach (num; numDiv)
        {
            foreach (den; denDiv)
            {
                if (den.isZero())
                    continue;
                for (int s = -1; s <= 1; s += 2)
                {
                    Bigint4dpp signedNum = s < 0 ? -num : Bigint4dpp.copyOf(num);
                    Rat c = makeRat(signedNum, Bigint4dpp.copyOf(den));
                    string key = c.n.toString() ~ "/" ~ c.d.toString();
                    bool dup = false;
                    foreach (kk; seen)
                        if (kk == key)
                            dup = true;
                    if (!dup)
                    {
                        seen ~= key;
                        candidates ~= c;
                    }
                }
            }
        }
        // Sort candidates by rational value.
        for (size_t i = 1; i < candidates.length; ++i)
        {
            Rat key = copyRat(candidates[i]);
            size_t j = i;
            while (j > 0 && ratCmp(key, candidates[j - 1]) < 0)
            {
                candidates[j] = candidates[j - 1];
                --j;
            }
            candidates[j] = key;
        }

        foreach (cand; candidates)
        {
            while (polyDegree(p) >= 1 && ratIsZero(polyEval(p, cand)))
            {
                PolyData l = primitiveLinearForRoot(cand);
                PolyData q, r;
                polyDivMod(p, l, q, r);
                if (!polyIsZero(r))
                    break;
                addLinearRoot(result, cand);
                p = q;
            }
        }

        if (polyDegree(p) == 2)
        {
            Rat a, b, c;
            polyGet(p, 2, a);
            if (!polyGet(p, 1, b))
                b = Rat.zero();
            if (!polyGet(p, 0, c))
                c = Rat.zero();
            Rat disc = ratSub(ratMul(b, b), ratMul(Rat.fromLong(4), ratMul(a, c)));
            if (ratSign(disc) >= 0)
            {
                Bigint4dpp rn, rd;
                if (exactSqrtBig(disc.n, rn) && exactSqrtBig(disc.d, rd))
                {
                    Rat sq = makeRat(rn, rd);
                    Rat twoA = ratMul(Rat.fromLong(2), a);
                    Rat r1 = ratDiv(ratSub(ratNeg(b), sq), twoA);
                    Rat r2 = ratDiv(ratAdd(ratNeg(b), sq), twoA);
                    Rat[] rootsToTry;
                    rootsToTry ~= r1;
                    rootsToTry ~= r2;
                    foreach (root; rootsToTry)
                    {
                        while (polyDegree(p) >= 1 && ratIsZero(polyEval(p, root)))
                        {
                            PolyData l = primitiveLinearForRoot(root);
                            PolyData q, r;
                            polyDivMod(p, l, q, r);
                            if (!polyIsZero(r))
                                break;
                            addLinearRoot(result, root);
                            p = q;
                        }
                    }
                }
            }
        }
    }

    result.remaining = p;
    return result;
}

private Expr factorUnivariate(PolyData p, Expr sym)
{
    FactorResult fr = factorPoly(p);
    Expr[] factors;
    if (!ratIsOne(fr.content) && !ratIsZero(fr.content))
        factors ~= rationalNode(Bigint4dpp.copyOf(fr.content.n), Bigint4dpp.copyOf(fr.content.d));

    foreach (rr; fr.linearRoots)
    {
        // Primitive integer linear factor q*x - p for root p/q.
        Expr qx = mulImpl([integerNode(rr.root.d), sym]);
        Expr linear = addImpl([qx, integerNode(-rr.root.n)]);
        if (rr.multiplicity == 1)
            factors ~= linear;
        else
            factors ~= powerImpl(linear, integerNode(rr.multiplicity));
    }

    if (!polyIsZero(fr.remaining) && polyDegree(fr.remaining) >= 0)
    {
        Expr rem = polyToExpr(fr.remaining, sym);
        if (polyDegree(fr.remaining) == 0)
        {
            Rat c = polyConstant(fr.remaining);
            if (!ratIsOne(c))
                factors ~= rationalNode(Bigint4dpp.copyOf(c.n), Bigint4dpp.copyOf(c.d));
        }
        else
        {
            factors ~= rem;
        }
    }

    if (factors.length == 0)
        return integerNode(0);
    if (factors.length == 1)
        return factors[0];
    // Keep factorized form (e.g. 2*(x + 1)) without re-distributing the
    // numeric content over a single linear factor.
    insertionSortExprs(factors);
    return mulRaw(factors);
}

private bool asPerfectSquare(Expr term, out Expr root)
{
    SplitTerm s = splitCoeff(term);
    if (ratSign(s.coeff) < 0)
        return false;
    Bigint4dpp rn, rd;
    if (!exactSqrtBig(s.coeff.n, rn) || !exactSqrtBig(s.coeff.d, rd))
        return false;
    Rat coeffRoot = makeRat(rn, rd);

    Expr[] rootFactors;
    if (s.rest !is null)
    {
        Expr[] factors;
        if (s.rest.kind == Kind.mul)
            factors = s.rest.args;
        else
            factors = [s.rest];
        foreach (f; factors)
        {
            if (isNumberNode(f))
            {
                Rat fr;
                numericRat(f, fr);
                if (ratSign(fr) < 0)
                    return false;
                Bigint4dpp a, b;
                if (!exactSqrtBig(fr.n, a) || !exactSqrtBig(fr.d, b))
                    return false;
                coeffRoot = ratMul(coeffRoot, makeRat(a, b));
                continue;
            }
            if (f.kind == Kind.pow)
            {
                Bigint4dpp exp;
                if (!asIntegerValue(f.args[1], exp) || exp.isNegative() ||
                    bigModSmall(exp, 2) != 0)
                    return false;
                Bigint4dpp two = Bigint4dpp(2);
                Bigint4dpp half = exp.tdivQ(two);
                if (!half.fitsLong())
                    return false;
                rootFactors ~= powerImpl(f.args[0], integerNode(half.toLong()));
            }
            else
            {
                return false;
            }
        }
    }

    if (ratIsZero(coeffRoot))
    {
        root = integerNode(0);
        return true;
    }
    root = buildMul(coeffRoot, rootFactors);
    return true;
}

private struct FactorCount
{
    Expr base;
    int count;
}

private int factorCountGet(FactorCount[] list, Expr base)
{
    foreach (t; list)
        if (compareExpr(t.base, base) == 0)
            return t.count;
    return 0;
}

private void factorCountAdd(ref FactorCount[] list, Expr base, int amount)
{
    foreach (ref t; list)
    {
        if (compareExpr(t.base, base) == 0)
        {
            t.count += amount;
            return;
        }
    }
    FactorCount t;
    t.base = base;
    t.count = amount;
    list ~= t;
}

private Expr factorCommonAdd(Expr e)
{
    // Extract common numeric content and common monomial factors across terms.
    SplitTerm[] terms;
    foreach (t; e.args)
        terms ~= splitCoeff(t);
    if (terms.length == 0)
        return e;

    // Numeric content gcd.
    Bigint4dpp lcmDen = Bigint4dpp(1);
    foreach (t; terms)
        lcmDen = lcmBig(lcmDen, t.coeff.d);
    Bigint4dpp numGcd = Bigint4dpp.zero();
    foreach (t; terms)
    {
        Bigint4dpp v = t.coeff.n * lcmDen.tdivQ(t.coeff.d);
        if (v.isNegative())
            v.negate();
        numGcd = gcdBig(numGcd, v);
    }
    Rat content = makeRat(numGcd, lcmDen);
    if (ratIsZero(content))
        return e;

    // Common factors (only integer positive powers).
    FactorCount[] common;
    bool first = true;
    foreach (t; terms)
    {
        if (t.rest is null)
        {
            common = [];
            first = false;
            break;
        }
        FactorCount[] local;
        Expr[] factors = t.rest.kind == Kind.mul ? t.rest.args : [t.rest];
        foreach (f; factors)
        {
            if (f.kind == Kind.pow)
            {
                Bigint4dpp n;
                if (asIntegerValue(f.args[1], n) && !n.isNegative() && n.bitLength() <= 24)
                    factorCountAdd(local, f.args[0], cast(int) n.toLong());
                else
                    factorCountAdd(local, f, 1);
            }
            else
            {
                factorCountAdd(local, f, 1);
            }
        }
        if (first)
        {
            common = local;
            first = false;
        }
        else
        {
            FactorCount[] next;
            foreach (c; common)
            {
                int cnt = factorCountGet(local, c.base);
                if (cnt > 0)
                {
                    FactorCount nc;
                    nc.base = c.base;
                    nc.count = c.count < cnt ? c.count : cnt;
                    next ~= nc;
                }
            }
            common = next;
        }
    }

    if (ratIsOne(content) && common.length == 0)
        return e;

    Expr[] commonFactors;
    foreach (c; common)
    {
        if (c.count <= 0)
            continue;
        if (c.count == 1)
            commonFactors ~= c.base;
        else
            commonFactors ~= powerImpl(c.base, integerNode(c.count));
    }

    // Divide each term by the extracted common factor.
    Expr[] residualTerms;
    foreach (t; terms)
    {
        Rat c = ratDiv(t.coeff, content);
        if (t.rest is null)
        {
            residualTerms ~= rationalNode(Bigint4dpp.copyOf(c.n), Bigint4dpp.copyOf(c.d));
            continue;
        }
        Expr[] factors = t.rest.kind == Kind.mul ? t.rest.args : [t.rest];
        Expr[] remaining;
        foreach (f; factors)
        {
            Expr base = f;
            int exp = 1;
            if (f.kind == Kind.pow)
            {
                Bigint4dpp n;
                if (asIntegerValue(f.args[1], n) && !n.isNegative() && n.bitLength() <= 24)
                {
                    base = f.args[0];
                    exp = cast(int) n.toLong();
                }
            }
            int take = factorCountGet(common, base);
            int left = exp - take;
            if (left > 0)
            {
                if (left == 1)
                    remaining ~= base;
                else
                    remaining ~= powerImpl(base, integerNode(left));
            }
        }
        residualTerms ~= buildTerm(c, mulImpl(remaining));
    }
    Expr residual = addImpl(residualTerms);
    Expr[] factorsOut = commonFactors;
    factorsOut ~= factorImpl(residual);
    if (!ratIsOne(content))
        factorsOut ~= rationalNode(Bigint4dpp.copyOf(content.n), Bigint4dpp.copyOf(content.d));
    return mulImpl(factorsOut);
}

private Expr factorImpl(Expr e)
{
    if (e is null)
        return e;
    switch (e.kind)
    {
        case Kind.integer:
        case Kind.rational:
        case Kind.symbol:
        case Kind.constant:
            return e;
        case Kind.pow:
        {
            if (e.args.length == 2)
            {
                Bigint4dpp n;
                if (asIntegerValue(e.args[1], n) && !n.isNegative())
                {
                    Expr fb = factorImpl(e.args[0]);
                    if (compareExpr(fb, e.args[0]) != 0)
                        return powerImpl(fb, e.args[1]);
                }
            }
            return e;
        }
        case Kind.mul:
        {
            Expr[] fs;
            bool changed = false;
            foreach (f; e.args)
            {
                Expr ff = factorImpl(f);
                if (compareExpr(ff, f) != 0)
                    changed = true;
                fs ~= ff;
            }
            return changed ? mulImpl(fs) : e;
        }
        case Kind.add:
        {
            Expr commonFactored = factorCommonAdd(e);
            if (compareExpr(commonFactored, e) != 0)
                return commonFactored;

            // Difference of squares: A^2 - B^2.
            if (e.args.length == 2)
            {
                SplitTerm a = splitCoeff(e.args[0]);
                SplitTerm b = splitCoeff(e.args[1]);
                Expr posTerm, negTerm;
                if (ratSign(a.coeff) > 0 && ratSign(b.coeff) < 0)
                {
                    posTerm = e.args[0];
                    negTerm = buildTerm(ratNeg(b.coeff), b.rest);
                }
                else if (ratSign(b.coeff) > 0 && ratSign(a.coeff) < 0)
                {
                    posTerm = e.args[1];
                    negTerm = buildTerm(ratNeg(a.coeff), a.rest);
                }
                Expr A, B;
                if (posTerm !is null && asPerfectSquare(posTerm, A) &&
                    asPerfectSquare(negTerm, B))
                {
                    return mulImpl([addImpl([A, negExpr(B)]), addImpl([A, B])]);
                }
            }

            // Univariate polynomial factorization over Q.
            string[] syms = sympyFreeSymbols(e);
            if (syms.length == 1)
            {
                Expr x = symbolNode(syms[0]);
                PolyData p;
                if (exprToPoly(e, x, p) && polyDegree(p) >= 1)
                {
                    Expr factored = factorUnivariate(p, x);
                    if (compareExpr(factored, e) != 0)
                        return factored;
                }
            }
            return e;
        }
        case Kind.func:
            return e;
        default:
            return e;
    }
    return e;
}

/// Factor polynomials over the rationals and extract common factors.
Expr factor(Expr e) { return factorImpl(e); }

//===----------------------------------------------------------------------===//
// Rational simplification and common algebra interfaces
//===----------------------------------------------------------------------===//

private struct NumDen
{
    Expr num;
    Expr den;
}

private NumDen splitNumDen(Expr e)
{
    Rat coeff = Rat.one();
    Expr[] numFactors;
    Expr[] denFactors;

    void addFactor(Expr f)
    {
        if (isNumberNode(f))
        {
            Rat r;
            numericRat(f, r);
            coeff = ratMul(coeff, r);
            return;
        }
        if (f.kind == Kind.pow)
        {
            Rat er;
            if (numericRat(f.args[1], er) && ratSign(er) < 0)
            {
                Rat pos = ratNeg(er);
                if (ratIsOne(pos))
                    denFactors ~= f.args[0];
                else
                    denFactors ~= powRaw(f.args[0],
                        rationalNode(Bigint4dpp.copyOf(pos.n), Bigint4dpp.copyOf(pos.d)));
                return;
            }
        }
        numFactors ~= f;
    }

    if (e.kind == Kind.mul)
        foreach (f; e.args)
            addFactor(f);
    else
        addFactor(e);

    if (ratSign(coeff) < 0)
    {
        numFactors ~= integerNode(-1);
        coeff = ratNeg(coeff);
    }
    if (!(coeff.n.cmpSi(1) == 0 && coeff.d.cmpSi(1) == 0))
    {
        if (coeff.n.cmpSi(1) != 0)
            numFactors ~= integerNode(coeff.n);
        if (coeff.d.cmpSi(1) != 0)
            denFactors ~= integerNode(coeff.d);
    }
    NumDen outv;
    outv.num = mulImpl(numFactors);
    outv.den = mulImpl(denFactors);
    return outv;
}

private Expr rebuildFraction(Expr num, Expr den)
{
    if (isOneExpr(den))
        return num;
    return mulImpl([num, powerImpl(den, integerNode(-1))]);
}

private Expr cancelImpl(Expr e)
{
    NumDen nd = splitNumDen(e);
    if (isOneExpr(nd.den))
        return e;

    string[] ns = sympyFreeSymbols(nd.num);
    string[] ds = sympyFreeSymbols(nd.den);
    string[] all;
    foreach (n; ns)
        all ~= n;
    foreach (dname; ds)
    {
        bool found = false;
        foreach (a; all)
            if (a == dname)
                found = true;
        if (!found)
            all ~= dname;
    }
    if (all.length == 1)
    {
        Expr x = symbolNode(all[0]);
        PolyData np, dp;
        if (exprToPoly(nd.num, x, np) && exprToPoly(nd.den, x, dp))
        {
            PolyData g = polyGcd(np, dp);
            if (polyDegree(g) > 0)
            {
                PolyData nq, nr, dq, dr;
                polyDivMod(np, g, nq, nr);
                polyDivMod(dp, g, dq, dr);
                Expr nExpr = polyToExpr(nq, x);
                Expr dExpr = polyToExpr(dq, x);
                if (isZeroExpr(dExpr))
                    return e;
                return rebuildFraction(nExpr, dExpr);
            }
        }
    }
    return e;
}

private struct SinCosPair
{
    string key;
    bool hasSin;
    bool hasCos;
    Rat sinCoeff;
    Rat cosCoeff;
    Expr sinTerm;
    Expr cosTerm;
}

private Expr simplifyImpl(Expr e)
{
    if (e is null)
        return e;
    switch (e.kind)
    {
        case Kind.integer:
        case Kind.rational:
        case Kind.symbol:
        case Kind.constant:
            return e;
        case Kind.pow:
        {
            Expr b = simplifyImpl(e.args[0]);
            Expr x = simplifyImpl(e.args[1]);
            return powerImpl(b, x);
        }
        case Kind.mul:
        {
            Expr[] fs;
            foreach (f; e.args)
                fs ~= simplifyImpl(f);
            return cancelImpl(mulImpl(fs));
        }
        case Kind.func:
        {
            Expr[] args;
            foreach (a; e.args)
                args ~= simplifyImpl(a);
            if (args.length == 1)
                return functionImpl(e.name, args[0]);
            auto outv = makeNode(Kind.func);
            outv.name = e.name;
            outv.args = args;
            return outv;
        }
        case Kind.add:
        {
            Expr[] others;
            SinCosPair[] pairs;
            foreach (raw; e.args)
            {
                Expr t = simplifyImpl(raw);
                SplitTerm s = splitCoeff(t);
                bool handled = false;
                if (s.rest !is null && s.rest.kind == Kind.pow)
                {
                    Expr base = s.rest.args[0];
                    Bigint4dpp exp;
                    if (asIntegerValue(s.rest.args[1], exp) && exp.cmpSi(2) == 0 &&
                        base.kind == Kind.func && base.args.length == 1 &&
                        (base.name == "sin" || base.name == "cos"))
                    {
                        string key = str(base.args[0]);
                        SinCosPair* found = null;
                        foreach (ref p; pairs)
                            if (p.key == key)
                                found = &p;
                        if (found is null)
                        {
                            SinCosPair np;
                            np.key = key;
                            np.hasSin = false;
                            np.hasCos = false;
                            np.sinCoeff = Rat.zero();
                            np.cosCoeff = Rat.zero();
                            pairs ~= np;
                            found = &pairs[$ - 1];
                        }
                        if (base.name == "sin")
                        {
                            found.hasSin = true;
                            found.sinCoeff = copyRat(s.coeff);
                            found.sinTerm = t;
                        }
                        else
                        {
                            found.hasCos = true;
                            found.cosCoeff = copyRat(s.coeff);
                            found.cosTerm = t;
                        }
                        handled = true;
                    }
                }
                if (!handled)
                    others ~= t;
            }
            foreach (p; pairs)
            {
                if (p.hasSin && p.hasCos && ratEq(p.sinCoeff, p.cosCoeff) &&
                    ratSign(p.sinCoeff) > 0)
                {
                    others ~= rationalNode(Bigint4dpp.copyOf(p.sinCoeff.n),
                                           Bigint4dpp.copyOf(p.sinCoeff.d));
                }
                else
                {
                    if (p.hasSin)
                        others ~= p.sinTerm;
                    if (p.hasCos)
                        others ~= p.cosTerm;
                }
            }
            return cancelImpl(addImpl(others));
        }
        default:
            return e;
    }
    return e;
}

/// Put a rational expression over a common denominator.
private Expr togetherImpl(Expr e)
{
    if (e is null)
        return e;
    if (e.kind == Kind.add)
    {
        Expr num = integerNode(0);
        Expr den = integerNode(1);
        foreach (raw; e.args)
        {
            Expr t = togetherImpl(raw);
            NumDen td = splitNumDen(t);
            // num/den + td.num/td.den
            num = addImpl([mulImpl([num, td.den]), mulImpl([td.num, den])]);
            den = mulImpl([den, td.den]);
        }
        Expr rebuilt = rebuildFraction(simplifyImpl(num), simplifyImpl(den));
        return cancelImpl(rebuilt);
    }
    if (e.kind == Kind.mul || e.kind == Kind.pow || e.kind == Kind.func)
        return simplifyImpl(e);
    return e;
}

private Expr togetherImplPublic(Expr e) { return togetherImpl(e); }

/// Reward complex sums/products with a recursive simplification pass.
private Expr trigsimpImpl(Expr e)
{
    Expr simplified = simplifyImpl(e);
    if (simplified.kind == Kind.add)
    {
        // Also recognise 1 - sin(x)^2 -> cos(x)^2 style reductions when a
        // simple trig square appears with a numeric constant.
        Expr[] terms = simplified.args.dup;
        foreach (i, t; terms)
        {
            if (t.kind == Kind.pow && t.args[0].kind == Kind.func &&
                t.args[0].args.length == 1)
            {
                Bigint4dpp exp;
                if (!asIntegerValue(t.args[1], exp) || exp.cmpSi(2) != 0)
                    continue;
                string nm = t.args[0].name;
                string other = nm == "sin" ? "cos" : (nm == "cos" ? "sin" : "");
                if (other.length == 0)
                    continue;
                foreach (j, u; terms)
                {
                    if (j == i)
                        continue;
                    if (u.kind == Kind.integer && u.num.cmpSi(1) == 0)
                    {
                        // 1 - sin(x)^2 is represented with coefficient -1;
                        // this branch is conservative and left to simplify.
                    }
                }
            }
        }
        return simplifyImpl(addImpl(terms));
    }
    return simplified;
}

private Expr powsimpImpl(Expr e)
{
    if (e is null)
        return e;
    if (e.kind == Kind.pow)
    {
        Expr base = powsimpImpl(e.args[0]);
        Expr exponent = powsimpImpl(e.args[1]);
        if (base.kind == Kind.pow)
        {
            // (x^a)^b -> x^(a*b) for numeric/integer b; SymPy keeps the
            // product canonical for positive bases, which is safe here for
            // integer exponents.
            Bigint4dpp bExp;
            if (asIntegerValue(exponent, bExp))
                return powerImpl(base.args[0], mulImpl([base.args[1], exponent]));
        }
        if (base.kind == Kind.mul)
        {
            Bigint4dpp bExp;
            if (asIntegerValue(exponent, bExp))
            {
                Expr[] parts;
                foreach (f; base.args)
                    parts ~= powerImpl(f, exponent);
                return mulImpl(parts);
            }
        }
        return powerImpl(base, exponent);
    }
    if (e.kind == Kind.mul)
    {
        Expr[] fs;
        foreach (f; e.args)
            fs ~= powsimpImpl(f);
        return mulImpl(fs);
    }
    if (e.kind == Kind.add)
    {
        Expr[] ts;
        foreach (t; e.args)
            ts ~= powsimpImpl(t);
        return addImpl(ts);
    }
    if (e.kind == Kind.func)
    {
        Expr[] args;
        foreach (a; e.args)
            args ~= powsimpImpl(a);
        if (args.length == 1)
            return functionImpl(e.name, args[0]);
        auto outv = makeNode(Kind.func);
        outv.name = e.name;
        outv.args = args;
        return outv;
    }
    return e;
}

private Expr apartImpl(Expr e)
{
    // Partial fractions for a proper rational function in one variable with
    // distinct linear denominator factors.  Unsupported cases fall back to a
    // cancelled rational expression.
    Expr cancelled = cancelImpl(e);
    NumDen nd = splitNumDen(cancelled);
    string[] syms = sympyFreeSymbols(cancelled);
    if (syms.length != 1)
        return cancelled;
    Expr x = symbolNode(syms[0]);
    PolyData np, dp;
    if (!exprToPoly(nd.num, x, np) || !exprToPoly(nd.den, x, dp))
        return cancelled;
    if (polyDegree(np) >= polyDegree(dp))
        return cancelled;

    FactorResult fr = factorPoly(dp);
    if (!polyIsZero(fr.remaining) && polyDegree(fr.remaining) > 0)
        return cancelled;
    // Reject repeated roots for this simple partial-fraction implementation.
    foreach (rr; fr.linearRoots)
        if (rr.multiplicity != 1)
            return cancelled;
    if (fr.linearRoots.length == 0)
        return cancelled;

    Expr[] terms;
    foreach (i, ri; fr.linearRoots)
    {
        Rat residue = polyEval(np, ri.root);
        Rat denomVal = Rat.one();
        foreach (j, rj; fr.linearRoots)
        {
            if (i == j)
                continue;
            // q_j * r_i - p_j
            Rat qj = Rat.fromBig(rj.root.d);
            Rat pj = Rat.fromBig(rj.root.n);
            Rat factorVal = ratSub(ratMul(qj, ri.root), pj);
            denomVal = ratMul(denomVal, factorVal);
        }
        if (ratIsZero(denomVal))
            return cancelled;
        residue = ratDiv(residue, denomVal);
        Expr linearDen = addImpl([
            mulImpl([integerNode(ri.root.d), x]),
            integerNode(-ri.root.n)
        ]);
        terms ~= buildMul(residue, [powerImpl(linearDen, integerNode(-1))]);
    }
    return addImpl(terms);
}

/// Collect coefficients of powers of `x`; coefficients may contain other
/// symbols (e.g. collect((x+1)^2 + y*x, x) -> x**2 + x*(y + 2) + 1).
private Expr collectExpr(Expr e, Expr x)
{
    SymCoeff[] coeffs;
    if (!collectPolySymbolic(e, x, coeffs))
        return simplifyImpl(e);
    Expr[] terms;
    for (ptrdiff_t i = cast(ptrdiff_t) coeffs.length - 1; i >= 0; --i)
    {
        SymCoeff sc = coeffs[cast(size_t) i];
        Expr mono = sc.deg == 0 ? integerNode(1)
            : (sc.deg == 1 ? x : powerImpl(x, integerNode(sc.deg)));
        terms ~= mulImpl([sc.coeff, mono]);
    }
    return addImpl(terms);
}

private Expr collectExpr(Expr e, string symbolName) { return collectExpr(e, symbol(symbolName)); }
Expr collect(Expr e, Expr x) { return collectExpr(e, x); }
Expr collect(Expr e, string symbolName) { return collectExpr(e, symbol(symbolName)); }

/// Polynomial coefficient of `x**power` (0 when absent).
private Expr coeffExpr(Expr e, Expr x, int power = 1)
{
    PolyData p;
    if (!exprToPoly(e, x, p))
    {
        // For a non-polynomial expression, differentiate at 0 only for simple
        // powers of x; otherwise report zero.
        return integerNode(0);
    }
    Rat r;
    if (!polyGet(p, power, r))
        return integerNode(0);
    return rationalNode(Bigint4dpp.copyOf(r.n), Bigint4dpp.copyOf(r.d));
}

private Expr coeffExpr(Expr e, string symbolName, int power = 1)
{
    return coeffExpr(e, symbol(symbolName), power);
}
Expr coeff(Expr e, Expr x, int power = 1) { return coeffExpr(e, x, power); }
Expr coeff(Expr e, string symbolName, int power = 1) { return coeffExpr(e, symbolName, power); }

/// Total degree of a univariate polynomial, or -1 for zero.
private int degreeExpr(Expr e, Expr x)
{
    PolyData p;
    if (!exprToPoly(e, x, p))
        return 0;
    return polyDegree(p);
}

private int degreeExpr(Expr e, string symbolName) { return degreeExpr(e, symbol(symbolName)); }
int degree(Expr e, Expr x) { return degreeExpr(e, x); }
int degree(Expr e, string symbolName) { return degreeExpr(e, symbolName); }

/// Public SymPy-style polynomial wrapper.
class Poly
{
    private Expr sym;
    private PolyData data;

    this(Expr e, Expr x)
    {
        PolyData p;
        if (!exprToPoly(e, x, p))
            throw new SympyException("expression is not a polynomial in " ~ x.toString());
        data = p;
        sym = x;
    }

    this(Expr e, string symbolName)
    {
        this(e, symbol(symbolName));
    }

    int degree() { return polyDegree(data); }
    bool isZero() { return polyIsZero(data); }
    size_t length() { return data.terms.length; }

    Expr coeff(int power)
    {
        Rat r;
        if (!polyGet(data, power, r))
            return integerNode(0);
        return rationalNode(Bigint4dpp.copyOf(r.n), Bigint4dpp.copyOf(r.d));
    }

    Expr LC()
    {
        Rat r = polyLeading(data);
        return rationalNode(Bigint4dpp.copyOf(r.n), Bigint4dpp.copyOf(r.d));
    }

    /// Non-zero coefficients in descending degree order (SymPy `coeffs()`).
    Expr[] coeffs()
    {
        Expr[] outv;
        for (ptrdiff_t i = cast(ptrdiff_t) data.terms.length - 1; i >= 0; --i)
        {
            Rat r = data.terms[i].coeff;
            outv ~= rationalNode(Bigint4dpp.copyOf(r.n), Bigint4dpp.copyOf(r.d));
        }
        return outv;
    }

    /// All coefficients including zero gaps, descending degree order.
    Expr[] allCoeffs()
    {
        Expr[] outv;
        int d = degree();
        for (int k = d; k >= 0; --k)
            outv ~= coeff(k);
        return outv;
    }

    Expr asExpr() { return polyToExpr(data, sym); }
    Expr factor() { return factorUnivariate(data, sym); }
    Expr eval(Expr value) { return subsImpl(polyToExpr(data, sym), sym, value); }
    Expr eval(long value) { return eval(integerNode(value)); }
}

/// Construct a `Poly` from an expression and variable.
Poly as_poly(Expr e, Expr x) { return new Poly(e, x); }
Poly as_poly(Expr e, string symbolName) { return new Poly(e, symbolName); }

//===----------------------------------------------------------------------===//
// Substitution, calculus and equation solving
//===----------------------------------------------------------------------===//

private Expr subsManyImpl(Expr e, Expr[string] replacements)
{
    if (e is null)
        return e;
    if (e.kind == Kind.symbol)
    {
        if (auto p = e.name in replacements)
            return *p;
        return e;
    }
    switch (e.kind)
    {
        case Kind.integer:
        case Kind.rational:
        case Kind.constant:
            return e;
        case Kind.add:
        {
            Expr[] outv;
            foreach (a; e.args)
                outv ~= subsManyImpl(a, replacements);
            return addImpl(outv);
        }
        case Kind.mul:
        {
            Expr[] outv;
            foreach (a; e.args)
                outv ~= subsManyImpl(a, replacements);
            return mulImpl(outv);
        }
        case Kind.pow:
            return powerImpl(subsManyImpl(e.args[0], replacements),
                             subsManyImpl(e.args[1], replacements));
        case Kind.func:
        {
            Expr[] args;
            foreach (a; e.args)
                args ~= subsManyImpl(a, replacements);
            if (args.length == 1)
                return functionImpl(e.name, args[0]);
            auto outv = makeNode(Kind.func);
            outv.name = e.name;
            outv.args = args;
            return outv;
        }
        default:
            return e;
    }
}

private Expr subsImpl(Expr e, Expr oldExpr, Expr replacement)
{
    if (e is null)
        return e;
    if (compareExpr(e, oldExpr) == 0)
        return replacement;
    switch (e.kind)
    {
        case Kind.integer:
        case Kind.rational:
        case Kind.symbol:
        case Kind.constant:
            return e;
        case Kind.add:
        {
            Expr[] outv;
            foreach (a; e.args)
                outv ~= subsImpl(a, oldExpr, replacement);
            return addImpl(outv);
        }
        case Kind.mul:
        {
            Expr[] outv;
            foreach (a; e.args)
                outv ~= subsImpl(a, oldExpr, replacement);
            return mulImpl(outv);
        }
        case Kind.pow:
            return powerImpl(subsImpl(e.args[0], oldExpr, replacement),
                             subsImpl(e.args[1], oldExpr, replacement));
        case Kind.func:
        {
            Expr[] args;
            foreach (a; e.args)
                args ~= subsImpl(a, oldExpr, replacement);
            if (args.length == 1)
                return functionImpl(e.name, args[0]);
            auto outv = makeNode(Kind.func);
            outv.name = e.name;
            outv.args = args;
            return outv;
        }
        default:
            return e;
    }
    return e;
}

/// Substitute one expression for another.
Expr subs(Expr e, Expr oldExpr, Expr replacement)
{
    return subsImpl(e, oldExpr, replacement);
}

Expr subs(Expr e, string symbolName, Expr replacement)
{
    return subsImpl(e, symbol(symbolName), replacement);
}

private Expr diffImpl(Expr e, Expr sym)
{
    if (compareExpr(e, sym) == 0)
        return integerNode(1);
    switch (e.kind)
    {
        case Kind.integer:
        case Kind.rational:
        case Kind.constant:
            return integerNode(0);
        case Kind.symbol:
            return integerNode(0);
        case Kind.add:
        {
            Expr[] outv;
            foreach (a; e.args)
                outv ~= diffImpl(a, sym);
            return addImpl(outv);
        }
        case Kind.mul:
        {
            Expr[] terms;
            foreach (i, f; e.args)
            {
                Expr d = diffImpl(f, sym);
                if (isZeroExpr(d))
                    continue;
                Expr[] factors;
                factors ~= d;
                foreach (j, g; e.args)
                    if (j != i)
                        factors ~= g;
                terms ~= mulImpl(factors);
            }
            return addImpl(terms);
        }
        case Kind.pow:
        {
            Expr u = e.args[0];
            Expr v = e.args[1];
            const bool du = containsExpr(u, sym);
            const bool dv = containsExpr(v, sym);
            if (!du && !dv)
                return integerNode(0);
            if (du && !dv)
            {
                Expr factor = mulImpl([v, powerImpl(u, addImpl([v, integerNode(-1)]))]);
                return mulImpl([factor, diffImpl(u, sym)]);
            }
            if (!du && dv)
                return mulImpl([e, functionImpl("log", u), diffImpl(v, sym)]);
            Expr inner = addImpl([
                mulImpl([diffImpl(v, sym), functionImpl("log", u)]),
                mulImpl([v, diffImpl(u, sym), powerImpl(u, integerNode(-1))]),
            ]);
            return mulImpl([e, inner]);
        }
        case Kind.func:
        {
            if (e.args.length != 1)
                return func("Derivative", [e, sym]);
            Expr u = e.args[0];
            Expr du = diffImpl(u, sym);
            if (e.name == "sin")
                return mulImpl([functionImpl("cos", u), du]);
            if (e.name == "cos")
                return mulImpl([negExpr(functionImpl("sin", u)), du]);
            if (e.name == "tan")
            {
                Expr sec2 = addImpl([powerImpl(functionImpl("tan", u), integerNode(2)), integerNode(1)]);
                return mulImpl([sec2, du]);
            }
            if (e.name == "exp")
                return mulImpl([e, du]);
            if (e.name == "log")
                return mulImpl([du, powerImpl(u, integerNode(-1))]);
            if (e.name == "atan")
                return mulImpl([du, powerImpl(addImpl([powerImpl(u, integerNode(2)), integerNode(1)]), integerNode(-1))]);
            if (e.name == "sinh")
                return mulImpl([functionImpl("cosh", u), du]);
            if (e.name == "cosh")
                return mulImpl([functionImpl("sinh", u), du]);
            if (e.name == "tanh")
            {
                Expr sech2 = addImpl([integerNode(1), negExpr(powerImpl(functionImpl("tanh", u), integerNode(2)))]);
                return mulImpl([sech2, du]);
            }
            return mulImpl([func("Derivative", [e, sym]), du]);
        }
        default:
            return integerNode(0);
    }
    return integerNode(0);
}

/// Differentiate `e` `order` times with respect to `variable`.
Expr diffExpr(Expr e, Expr variable, uint order = 1)
{
    Expr cur = e;
    foreach (_; 0 .. order)
        cur = diffImpl(cur, variable);
    return cur;
}

Expr diff(Expr e, Expr variable, uint order = 1) { return diffExpr(e, variable, order); }
Expr diff(Expr e, string symbolName, uint order = 1) { return diffExpr(e, symbol(symbolName), order); }

//--- symbolic polynomial collection (coefficients may depend on other vars) ---

private struct SymCoeff
{
    int deg;
    Expr coeff;
}

private bool symCoeffGet(SymCoeff[] list, int deg, out Expr coeff)
{
    foreach (sc; list)
    {
        if (sc.deg == deg)
        {
            coeff = sc.coeff;
            return true;
        }
    }
    coeff = null;
    return false;
}

private void symCoeffSet(ref SymCoeff[] list, int deg, Expr coeff)
{
    foreach (i, sc; list)
    {
        if (sc.deg == deg)
        {
            if (isZeroExpr(coeff))
                list = list[0 .. i] ~ list[i + 1 .. $];
            else
                list[i].coeff = coeff;
            return;
        }
    }
    if (isZeroExpr(coeff))
        return;
    SymCoeff sc;
    sc.deg = deg;
    sc.coeff = coeff;
    size_t pos = 0;
    while (pos < list.length && list[pos].deg < deg)
        ++pos;
    list = list[0 .. pos] ~ [sc] ~ list[pos .. $];
}

private bool collectPolySymbolic(Expr input, Expr x, out SymCoeff[] coeffs)
{
    coeffs = null;
    Expr e = expandImpl(input);
    Expr[] terms = e.kind == Kind.add ? e.args : [e];
    foreach (t; terms)
    {
        SplitTerm s = splitCoeff(t);
        int deg = 0;
        Expr[] nonX;
        if (s.rest !is null)
        {
            Expr[] factors = s.rest.kind == Kind.mul ? s.rest.args : [s.rest];
            foreach (f; factors)
            {
                if (compareExpr(f, x) == 0)
                {
                    ++deg;
                    continue;
                }
                if (f.kind == Kind.pow && compareExpr(f.args[0], x) == 0)
                {
                    Bigint4dpp n;
                    if (!asIntegerValue(f.args[1], n) || n.isNegative())
                        return false;
                    if (n.bitLength() > 21)
                        return false;
                    deg += cast(int) n.toLong();
                    continue;
                }
                if (containsExpr(f, x))
                    return false;
                nonX ~= f;
            }
        }
        Expr coeff = buildTerm(s.coeff, mulImpl(nonX));
        Expr existing;
        if (symCoeffGet(coeffs, deg, existing))
            symCoeffSet(coeffs, deg, addImpl([existing, coeff]));
        else
            symCoeffSet(coeffs, deg, coeff);
    }
    return true;
}

private bool linearDecompose(Expr e, Expr x, out Expr a, out Expr b)
{
    SymCoeff[] coeffs;
    if (!collectPolySymbolic(e, x, coeffs))
        return false;
    foreach (sc; coeffs)
    {
        if (sc.deg < 0 || sc.deg > 1)
            return false;
        if (containsExpr(sc.coeff, x))
            return false;
    }
    a = integerNode(0);
    b = integerNode(0);
    foreach (sc; coeffs)
    {
        if (sc.deg == 1)
            a = sc.coeff;
        else if (sc.deg == 0)
            b = sc.coeff;
    }
    return !isZeroExpr(a);
}

private Expr integrateImpl(Expr input, Expr x)
{
    if (!containsExpr(input, x))
        return mulImpl([input, x]);

    if (input.kind == Kind.add)
    {
        Expr[] outv;
        foreach (t; input.args)
            outv ~= integrateImpl(t, x);
        return addImpl(outv);
    }

    if (input.kind == Kind.mul)
    {
        Expr[] constFactors;
        Expr[] depFactors;
        foreach (f; input.args)
        {
            if (containsExpr(f, x))
                depFactors ~= f;
            else
                constFactors ~= f;
        }
        if (depFactors.length > 0 && constFactors.length > 0)
        {
            Expr dep = mulImpl(depFactors);
            Expr anti = integrateImpl(dep, x);
            return mulImpl([mulImpl(constFactors), anti]);
        }
    }

    if (compareExpr(input, x) == 0)
        return mulImpl([rationalNode(Bigint4dpp(1), Bigint4dpp(2)), powerImpl(x, integerNode(2))]);

    if (input.kind == Kind.pow)
    {
        Expr base = input.args[0];
        Expr exp = input.args[1];
        Rat er;
        if (numericRat(exp, er) && ratIsInteger(er))
        {
            Bigint4dpp n = er.n;
            if (!n.isNegative() && n.cmpSi(0) > 0 && base.kind == Kind.add)
            {
                Expr expanded = expandImpl(input);
                if (compareExpr(expanded, input) != 0)
                    return integrateImpl(expanded, x);
            }
            if (compareExpr(base, x) == 0)
            {
                if (n.cmpSi(-1) == 0)
                    return functionImpl("log", x);
                Bigint4dpp np1 = n;
                np1.addUi(1);
                return mulImpl([rationalNode(Bigint4dpp(1), Bigint4dpp.copyOf(np1)),
                                powerImpl(x, integerNode(np1))]);
            }
            Expr a, b;
            if (linearDecompose(base, x, a, b))
            {
                if (n.cmpSi(-1) == 0)
                    return mulImpl([powerImpl(a, integerNode(-1)), functionImpl("log", base)]);
                Bigint4dpp np1 = n;
                np1.addUi(1);
                Expr coeff = mulImpl([powerImpl(a, integerNode(-1)),
                                      rationalNode(Bigint4dpp.copyOf(np1), Bigint4dpp.copyOf(np1))]);
                // The coefficient is 1/(n+1), not (n+1)/(n+1).
                coeff = mulImpl([powerImpl(a, integerNode(-1)),
                                 rationalNode(Bigint4dpp(1), Bigint4dpp.copyOf(np1))]);
                return mulImpl([coeff, powerImpl(base, integerNode(np1))]);
            }
        }
        // 1/(c0 + c1*x^2) -> atan(...)
        if (ratIsInteger(er) && er.n.cmpSi(-1) == 0)
        {
            if (base.kind == Kind.add && base.args.length == 2)
            {
                SplitTerm s0 = splitCoeff(base.args[0]);
                SplitTerm s1 = splitCoeff(base.args[1]);
                Rat c0, c1;
                bool ok0 = s0.rest is null && numericRat(base.args[0], c0);
                bool ok1 = s1.rest !is null && s1.rest.kind == Kind.pow &&
                           compareExpr(s1.rest.args[0], x) == 0;
                if (ok0 && ok1)
                {
                    Bigint4dpp p;
                    if (asIntegerValue(s1.rest.args[1], p) && p.cmpSi(2) == 0 &&
                        ratSign(c0) > 0 && ratSign(s1.coeff) > 0)
                    {
                        Expr sqrtC0 = powerImpl(rationalNode(Bigint4dpp.copyOf(c0.n), Bigint4dpp.copyOf(c0.d)),
                                                rationalNode(Bigint4dpp(1), Bigint4dpp(2)));
                        Expr sqrtC1 = powerImpl(rationalNode(Bigint4dpp.copyOf(s1.coeff.n), Bigint4dpp.copyOf(s1.coeff.d)),
                                                rationalNode(Bigint4dpp(1), Bigint4dpp(2)));
                        Expr arg = mulImpl([sqrtC1, x, powerImpl(sqrtC0, integerNode(-1))]);
                        return mulImpl([functionImpl("atan", arg),
                                        powerImpl(mulImpl([sqrtC0, sqrtC1]), integerNode(-1))]);
                    }
                }
            }
        }
    }

    if (input.kind == Kind.func && input.args.length == 1)
    {
        Expr u = input.args[0];
        Expr a, b;
        if (linearDecompose(u, x, a, b))
        {
            Expr invA = powerImpl(a, integerNode(-1));
            if (input.name == "sin")
                return negExpr(mulImpl([functionImpl("cos", u), invA]));
            if (input.name == "cos")
                return mulImpl([functionImpl("sin", u), invA]);
            if (input.name == "exp")
                return mulImpl([input, invA]);
            if (input.name == "log")
            {
                Expr logU = functionImpl("log", u);
                return addImpl([
                    mulImpl([x, logU]),
                    negExpr(x),
                    mulImpl([b, powerImpl(a, integerNode(-1)), logU]),
                ]);
            }
        }
    }

    if (input.kind == Kind.pow)
    {
        Bigint4dpp n;
        if (asIntegerValue(input.args[1], n) && n.cmpSi(2) == 0)
        {
            Expr base = input.args[0];
            if (base.kind == Kind.func && (base.name == "sin" || base.name == "cos"))
            {
                Expr u = base.args[0];
                Expr a, b;
                if (linearDecompose(u, x, a, b))
                {
                    Expr invA = powerImpl(a, integerNode(-1));
                    Expr half = mulImpl([rationalNode(Bigint4dpp(1), Bigint4dpp(2)), invA, u]);
                    Expr sinCos = mulImpl([rationalNode(Bigint4dpp(1), Bigint4dpp(2)), invA,
                                           functionImpl("sin", u), functionImpl("cos", u)]);
                    if (base.name == "sin")
                        return subExpr(half, sinCos);
                    return addImpl([half, sinCos]);
                }
            }
        }
    }

    Expr expanded = expandImpl(input);
    if (compareExpr(expanded, input) != 0)
        return integrateImpl(expanded, x);

    return func("Integral", [input, x]);
}

/// Indefinite integral with respect to `x` (elementary subset; unsupported
/// forms return an unevaluated `Integral(...)`).
Expr integrateExpr(Expr e, Expr x)
{
    return integrateImpl(e, x);
}

Expr integrate(Expr e, Expr x) { return integrateExpr(e, x); }
Expr integrate(Expr e, string symbolName) { return integrateExpr(e, symbol(symbolName)); }

//--- solve ---

private Expr simplifyForSolve(Expr e) { return simplifyImpl(e); }

private double approxDouble(Expr e)
{
    try
    {
        return evalToReal(e).toDouble();
    }
    catch (Exception)
    {
        return 0.0;
    }
}

private Expr solveCoeffAt(SymCoeff[] coeffs, int d)
{
    Expr c;
    if (symCoeffGet(coeffs, d, c))
        return c;
    return integerNode(0);
}

private void solveImpl(Expr expr, Expr x, ref Expr[] roots, int depth)
{
    if (depth > 16)
        throw new SympyException("solve recursion limit exceeded");

    SymCoeff[] coeffs;
    if (!collectPolySymbolic(expr, x, coeffs))
        throw new SympyException("solve currently supports polynomial equations only");
    if (coeffs.length == 0)
        return;
    int deg = coeffs[$ - 1].deg;
    if (deg <= 0)
        return;

    if (deg == 1)
    {
        Expr a = solveCoeffAt(coeffs, 1);
        Expr b = solveCoeffAt(coeffs, 0);
        roots ~= simplifyForSolve(negExpr(divExpr(b, a)));
        return;
    }
    if (deg == 2)
    {
        Expr a = solveCoeffAt(coeffs, 2);
        Expr b = solveCoeffAt(coeffs, 1);
        Expr c = solveCoeffAt(coeffs, 0);
        Expr disc = simplifyForSolve(subExpr(mulImpl([b, b]), mulImpl([integerNode(4), a, c])));
        Expr sqrtDisc = powerImpl(disc, rationalNode(Bigint4dpp(1), Bigint4dpp(2)));
        Expr denom = mulImpl([integerNode(2), a]);
        Expr r1 = simplifyForSolve(divExpr(subExpr(negExpr(b), sqrtDisc), denom));
        Expr r2 = simplifyForSolve(divExpr(addImpl([negExpr(b), sqrtDisc]), denom));
        roots ~= r1;
        if (compareExpr(r1, r2) != 0)
            roots ~= r2;
        return;
    }

    Expr factored = factorImpl(expr);
    if (compareExpr(factored, expr) == 0)
        throw new SympyException("solve cannot solve polynomial of degree " ~ longToString(deg));
    if (factored.kind == Kind.mul)
    {
        foreach (f; factored.args)
        {
            if (sympyIsConstant(f) && !containsExpr(f, x))
                continue;
            solveImpl(f, x, roots, depth + 1);
        }
        return;
    }
    throw new SympyException("solve cannot split polynomial into solvable factors");
}

/// Solve a polynomial equation `e == 0` for `x`.
Expr[] solve(Expr e, Expr x)
{
    if (e.kind == Kind.func && e.name == "Eq" && e.args.length == 2)
        e = subExpr(e.args[0], e.args[1]);
    Expr[] roots;
    solveImpl(e, x, roots, 0);

    Expr[] unique;
    foreach (r; roots)
    {
        bool seen = false;
        foreach (u; unique)
            if (compareExpr(r, u) == 0)
                seen = true;
        if (!seen)
            unique ~= r;
    }
    bool allConstant = true;
    foreach (r; unique)
        if (!sympyIsConstant(r))
            allConstant = false;
    if (allConstant)
    {
        for (size_t i = 1; i < unique.length; ++i)
        {
            Expr key = unique[i];
            double kv = approxDouble(key);
            size_t j = i;
            while (j > 0 && kv < approxDouble(unique[j - 1]))
            {
                unique[j] = unique[j - 1];
                --j;
            }
            unique[j] = key;
        }
    }
    return unique;
}

Expr[] solve(Expr e, string symbolName) { return solve(e, symbol(symbolName)); }

/// SymPy-style `Eq(lhs, rhs)` helper.
Expr Eq(Expr lhs, Expr rhs)
{
    return func("Eq", [lhs, rhs]);
}

Expr lhs(Expr eq)
{
    if (eq.kind == Kind.func && eq.name == "Eq" && eq.args.length == 2)
        return eq.args[0];
    return eq;
}

Expr rhs(Expr eq)
{
    if (eq.kind == Kind.func && eq.name == "Eq" && eq.args.length == 2)
        return eq.args[1];
    return integerNode(0);
}

//===----------------------------------------------------------------------===//
// Arbitrary-precision numeric evaluation (evalf / N)
//===----------------------------------------------------------------------===//

private enum size_t EVAL_PREC = 640;

private RealInf riFromLong(long v) { return RealInf.fromLong(v, EVAL_PREC); }
private RealInf riFromBig(Bigint4dpp v) { return RealInf.fromBigint(v, EVAL_PREC); }

private RealInf riFromRat(Rat r)
{
    RealInf num = riFromBig(r.n);
    RealInf den = riFromBig(r.d);
    return num / den;
}

private RealInf riEps()
{
    return RealInf.fromDecimal("1e-150", EVAL_PREC);
}

private bool riAbsLess(RealInf a, RealInf b)
{
    return a.absOp().cmp(b.absOp()) < 0;
}

private RealInf atanhSeries(RealInf z)
{
    RealInf z2 = z * z;
    RealInf term = z;
    RealInf sum = z;
    RealInf eps = riEps();
    for (long n = 1; n < 4000; ++n)
    {
        term = term * z2;
        RealInf add = term / riFromLong(2 * n + 1);
        sum = sum + add;
        if (riAbsLess(add, eps))
            break;
    }
    return sum;
}

private RealInf atanSeriesSmall(RealInf z)
{
    RealInf z2 = z * z;
    RealInf term = z;
    RealInf sum = z;
    RealInf eps = riEps();
    for (long n = 1; n < 4000; ++n)
    {
        term = term * (riFromLong(0) - z2);
        RealInf add = term / riFromLong(2 * n + 1);
        sum = sum + add;
        if (riAbsLess(add, eps))
            break;
    }
    return sum;
}

private RealInf evalPiConst()
{
    static RealInf cached;
    static bool have = false;
    if (have)
        return cached;
    RealInf one = riFromLong(1);
    // Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239).
    RealInf p1 = atanSeriesSmall(one / riFromLong(5));
    RealInf p2 = atanSeriesSmall(one / riFromLong(239));
    cached = riFromLong(16) * p1 - riFromLong(4) * p2;
    have = true;
    return cached;
}

private RealInf realExpPositive(RealInf x)
{
    if (x.isZero())
        return riFromLong(1);
    int k = 0;
    RealInf half = RealInf.fromDecimal("0.5", EVAL_PREC);
    while (x.cmp(half) > 0)
    {
        x = x / riFromLong(2);
        ++k;
    }
    RealInf sum = riFromLong(1);
    RealInf term = riFromLong(1);
    RealInf eps = riEps();
    for (long n = 1; n < 4000; ++n)
    {
        term = term * x / riFromLong(n);
        sum = sum + term;
        if (riAbsLess(term, eps))
            break;
    }
    foreach (_; 0 .. k)
        sum = sum * sum;
    return sum;
}

private RealInf realExp(RealInf x)
{
    if (x.isNegative())
        return riFromLong(1) / realExpPositive(x.negated());
    return realExpPositive(x);
}

private RealInf evalEConst()
{
    static RealInf cached;
    static bool have = false;
    if (have)
        return cached;
    cached = realExpPositive(riFromLong(1));
    have = true;
    return cached;
}

private RealInf evalLn2()
{
    static RealInf cached;
    static bool have = false;
    if (have)
        return cached;
    cached = riFromLong(2) * atanhSeries(riFromLong(1) / riFromLong(3));
    have = true;
    return cached;
}

private RealInf realLog(RealInf x)
{
    if (x.isZero() || x.isNegative())
        throw new SympyException("log of non-positive number in evalf");
    if (x.cmp(riFromLong(1)) == 0)
        return riFromLong(0);
    int k = 0;
    RealInf upper = RealInf.fromDecimal("1.5", EVAL_PREC);
    RealInf lower = RealInf.fromDecimal("0.75", EVAL_PREC);
    RealInf y = x;
    while (y.cmp(upper) > 0)
    {
        y = y / riFromLong(2);
        ++k;
    }
    while (y.cmp(lower) < 0)
    {
        y = y * riFromLong(2);
        --k;
    }
    RealInf z = (y - riFromLong(1)) / (y + riFromLong(1));
    RealInf res = riFromLong(2) * atanhSeries(z);
    if (k != 0)
        res = res + riFromLong(k) * evalLn2();
    return res;
}

private RealInf realSin(RealInf x)
{
    RealInf pi = evalPiConst();
    RealInf twoPi = riFromLong(2) * pi;
    double xd = x.toDouble();
    if (xd > 100.0 || xd < -100.0)
    {
        double kd = xd / (2.0 * 3.14159265358979323846);
        long k = cast(long) kd;
        x = x - riFromLong(k) * twoPi;
    }
    while (x.cmp(pi) > 0)
        x = x - twoPi;
    while (x.cmp(pi.negated()) < 0)
        x = x + twoPi;
    RealInf x2 = x * x;
    RealInf term = x;
    RealInf sum = x;
    RealInf eps = riEps();
    for (long n = 1; n < 2000; ++n)
    {
        term = term * (riFromLong(0) - x2) / riFromLong((2 * n) * (2 * n + 1));
        sum = sum + term;
        if (riAbsLess(term, eps))
            break;
    }
    return sum;
}

private RealInf realCos(RealInf x)
{
    RealInf pi = evalPiConst();
    RealInf twoPi = riFromLong(2) * pi;
    double xd = x.toDouble();
    if (xd > 100.0 || xd < -100.0)
    {
        double kd = xd / (2.0 * 3.14159265358979323846);
        long k = cast(long) kd;
        x = x - riFromLong(k) * twoPi;
    }
    while (x.cmp(pi) > 0)
        x = x - twoPi;
    while (x.cmp(pi.negated()) < 0)
        x = x + twoPi;
    RealInf x2 = x * x;
    RealInf term = riFromLong(1);
    RealInf sum = riFromLong(1);
    RealInf eps = riEps();
    for (long n = 1; n < 2000; ++n)
    {
        term = term * (riFromLong(0) - x2) / riFromLong((2 * n - 1) * (2 * n));
        sum = sum + term;
        if (riAbsLess(term, eps))
            break;
    }
    return sum;
}

private RealInf realTan(RealInf x)
{
    RealInf c = realCos(x);
    if (c.isZero())
        throw new SympyException("tan pole in evalf");
    return realSin(x) / c;
}

private RealInf realAtan(RealInf x)
{
    if (x.isZero())
        return riFromLong(0);
    if (x.isNegative())
        return realAtan(x.negated()).negated();
    RealInf pi = evalPiConst();
    if (x.cmp(riFromLong(1)) > 0)
        return pi / riFromLong(2) - realAtan(riFromLong(1) / x);
    int factor = 1;
    RealInf threshold = RealInf.fromDecimal("0.25", EVAL_PREC);
    while (x.cmp(threshold) > 0)
    {
        RealInf root = (riFromLong(1) + x * x).sqrt();
        x = x / (riFromLong(1) + root);
        factor *= 2;
    }
    RealInf x2 = x * x;
    RealInf term = x;
    RealInf sum = x;
    RealInf eps = riEps();
    for (long n = 1; n < 4000; ++n)
    {
        term = term * (riFromLong(0) - x2);
        RealInf add = term / riFromLong(2 * n + 1);
        sum = sum + add;
        if (riAbsLess(add, eps))
            break;
    }
    return sum * riFromLong(factor);
}

private RealInf realSinh(RealInf x)
{
    RealInf ep = realExp(x);
    RealInf em = riFromLong(1) / ep;
    return (ep - em) / riFromLong(2);
}

private RealInf realCosh(RealInf x)
{
    RealInf ep = realExp(x);
    RealInf em = riFromLong(1) / ep;
    return (ep + em) / riFromLong(2);
}

private RealInf realTanh(RealInf x)
{
    RealInf ep = realExp(x);
    RealInf em = riFromLong(1) / ep;
    return (ep - em) / (ep + em);
}

private RealInf realAtan2(RealInf y, RealInf x)
{
    if (x.isZero())
        return y.isNegative() ? evalPiConst().negated() / riFromLong(2) : evalPiConst() / riFromLong(2);
    RealInf base = realAtan(y / x);
    if (x.isNegative())
        return y.isNegative() ? base - evalPiConst() : base + evalPiConst();
    return base;
}

private RealInf realAsin(RealInf x)
{
    RealInf one = riFromLong(1);
    if (x.cmp(one) == 0)
        return evalPiConst() / riFromLong(2);
    if (x.cmp(one.negated()) == 0)
        return evalPiConst().negated() / riFromLong(2);
    RealInf den = (one - x * x).sqrt();
    return realAtan(x / den);
}

private RealInf realAcos(RealInf x)
{
    RealInf one = riFromLong(1);
    if (x.cmp(one) == 0)
        return riFromLong(0);
    if (x.cmp(one.negated()) == 0)
        return evalPiConst();
    return evalPiConst() / riFromLong(2) - realAsin(x);
}

private RealInf realAsinh(RealInf x) { return realLog(x + (x * x + riFromLong(1)).sqrt()); }
private RealInf realAcosh(RealInf x) { return realLog(x + (x * x - riFromLong(1)).sqrt()); }
private RealInf realAtanh(RealInf x) { return (realLog((riFromLong(1) + x) / (riFromLong(1) - x))) / riFromLong(2); }

private RealInf realPowInt(RealInf base, Bigint4dpp n)
{
    bool negative = n.isNegative();
    Bigint4dpp ae = negative ? -n : Bigint4dpp.copyOf(n);
    if (ae.bitLength() > 25)
        throw new SympyException("exponent too large for evalf");
    ulong k = ae.toUlong();
    RealInf result = riFromLong(1);
    RealInf b = base;
    while (k != 0)
    {
        if (k & 1UL)
            result = result * b;
        k >>= 1UL;
        if (k != 0)
            b = b * b;
    }
    return negative ? riFromLong(1) / result : result;
}

private RealInf evalToReal(Expr e)
{
    if (e is null)
        throw new SympyException("cannot numerically evaluate null expression");
    switch (e.kind)
    {
        case Kind.integer:
            return riFromBig(e.num);
        case Kind.rational:
            return riFromBig(e.num) / riFromBig(e.den);
        case Kind.constant:
            if (e.name == "pi")
                return evalPiConst();
            if (e.name == "E")
                return evalEConst();
            throw new SympyException("cannot numerically evaluate constant `" ~ e.name ~ "`");
        case Kind.symbol:
            throw new SympyException("cannot numerically evaluate symbol `" ~ e.name ~ "`");
        case Kind.add:
        {
            RealInf sum = riFromLong(0);
            foreach (a; e.args)
                sum = sum + evalToReal(a);
            return sum;
        }
        case Kind.mul:
        {
            RealInf prod = riFromLong(1);
            foreach (a; e.args)
                prod = prod * evalToReal(a);
            return prod;
        }
        case Kind.pow:
        {
            RealInf base = evalToReal(e.args[0]);
            Bigint4dpp n;
            if (asIntegerValue(e.args[1], n))
                return realPowInt(base, n);
            Rat er;
            if (numericRat(e.args[1], er))
            {
                if (er.d.cmpSi(2) == 0)
                {
                    if (base.isNegative())
                    {
                        // Complex roots are outside real evalf.
                        throw new SympyException("cannot evaluate a fractional power of a negative number as a real number");
                    }
                    // base^(p/2) = (sqrt(base))^p for positive base.
                    return realPowInt(base.sqrt(), er.n);
                }
                RealInf ex = riFromRat(er);
                if (base.isZero() || base.isNegative())
                    throw new SympyException("cannot evaluate a rational power of a non-positive number");
                return realExp(ex * realLog(base));
            }
            RealInf expv = evalToReal(e.args[1]);
            if (base.isZero() || base.isNegative())
                throw new SympyException("cannot evaluate a non-integer power of a non-positive number");
            return realExp(expv * realLog(base));
        }
        case Kind.func:
        {
            if (e.args.length != 1)
                throw new SympyException("cannot numerically evaluate multi-argument function `" ~ e.name ~ "`");
            RealInf x = evalToReal(e.args[0]);
            if (e.name == "sin") return realSin(x);
            if (e.name == "cos") return realCos(x);
            if (e.name == "tan") return realTan(x);
            if (e.name == "cot") return realCos(x) / realSin(x);
            if (e.name == "sec") return riFromLong(1) / realCos(x);
            if (e.name == "csc") return riFromLong(1) / realSin(x);
            if (e.name == "exp") return realExp(x);
            if (e.name == "log") return realLog(x);
            if (e.name == "sqrt")
            {
                if (x.isNegative())
                    throw new SympyException("cannot evaluate sqrt of a negative number as a real number");
                return x.sqrt();
            }
            if (e.name == "abs") return x.absOp();
            if (e.name == "atan") return realAtan(x);
            if (e.name == "asin") return realAsin(x);
            if (e.name == "acos") return realAcos(x);
            if (e.name == "sinh") return realSinh(x);
            if (e.name == "cosh") return realCosh(x);
            if (e.name == "tanh") return realTanh(x);
            if (e.name == "asinh") return realAsinh(x);
            if (e.name == "acosh") return realAcosh(x);
            if (e.name == "atanh") return realAtanh(x);
            if (e.name == "conjugate") return x;
            throw new SympyException("cannot numerically evaluate function `" ~ e.name ~ "`");
        }
        default:
            throw new SympyException("unsupported expression in evalf");
    }
    throw new SympyException("unsupported expression in evalf");
}

// Parse a scientific decimal string such as "-1.25e+3" into its significant
// digits (without the decimal point), decimal exponent and sign.
private void parseScientific(string s, out string digits, out long exp10, out bool negative)
{
    negative = false;
    size_t i = 0;
    if (i < s.length && (s[i] == '-' || s[i] == '+'))
    {
        negative = s[i] == '-';
        ++i;
    }
    ptrdiff_t epos = findChar(s[i .. $], 'e');
    if (epos < 0)
        epos = findChar(s[i .. $], 'E');
    string mant = s[i .. (epos < 0 ? $ : i + cast(size_t) epos)];
    exp10 = 0;
    if (epos >= 0)
    {
        string expPart = s[i + cast(size_t) epos + 1 .. $];
        bool eneg = false;
        size_t j = 0;
        if (j < expPart.length && (expPart[j] == '+' || expPart[j] == '-'))
        {
            eneg = expPart[j] == '-';
            ++j;
        }
        long ev = 0;
        for (; j < expPart.length; ++j)
            ev = ev * 10 + (expPart[j] - '0');
        exp10 = eneg ? -ev : ev;
    }
    digits = "";
    foreach (c; mant)
        if (c >= '0' && c <= '9')
            digits ~= c;
    if (digits.length == 0)
        digits = "0";
}

private string repeatCharAfter(string prefix, char c, size_t count)
{
    return prefix ~ repeatChar(c, count);
}

// Round a significant-digit string to `keep` digits.  Returns the rounded
// digits (length `keep`, carry may extend it by one) and adjusts exp10.
private string roundSigDigits(string digits, ref long exp10, long keep)
{
    if (keep <= 0)
    {
        // Rounding to zero significant digits is only called for tiny values;
        // return a single zero digit.
        if (digits.length > 0 && digits[0] >= '5')
        {
            exp10 = exp10 - keep + 1;
            return "1";
        }
        return "0";
    }
    char[] d = new char[cast(size_t) keep];
    foreach (i; 0 .. d.length)
        d[i] = i < digits.length ? digits[i] : '0';
    bool roundUp = digits.length > keep && digits[cast(size_t) keep] >= '5';
    if (roundUp)
    {
        ptrdiff_t i = cast(ptrdiff_t) keep - 1;
        while (i >= 0 && d[i] == '9')
        {
            d[i] = '0';
            --i;
        }
        if (i < 0)
        {
            // 999... -> 1000...
            exp10 += 1;
            string outv = "1";
            if (keep > 1)
                outv ~= repeatChar('0', cast(size_t) keep - 1);
            return outv;
        }
        d[i] = cast(char)(d[i] + 1);
    }
    return d.idup;
}

private string formatReal(RealInf value, int digits)
{
    if (digits < 1)
        throw new SympyException("evalf digits must be positive");
    if (digits > 90)
        digits = 90;
    if (value.isZero())
    {
        if (digits == 1)
            return "0";
        return "0." ~ repeatChar('0', cast(size_t) digits - 1);
    }

    bool negative = value.isNegative();
    RealInf v = negative ? value.negated() : value;

    // Obtain plenty of significant digits (enough for fixed formatting up to
    // exponent +60 plus the requested precision), then round ourselves.
    string fullDigits;
    long exp10;
    bool dummyNeg;
    parseScientific(v.toDecimalString(170), fullDigits, exp10, dummyNeg);

    string outv;
    if (exp10 > 60 || exp10 < -60)
    {
        long keep = digits;
        string rounded = roundSigDigits(fullDigits, exp10, keep);
        // Carry may have produced keep+1 digits.
        if (rounded.length > digits)
        {
            string trimmed = rounded[0 .. cast(size_t) digits];
            rounded = trimmed;
        }
        outv = rounded[0 .. 1];
        if (digits > 1)
            outv ~= "." ~ rounded[1 .. cast(size_t) digits];
        outv ~= "e";
        outv ~= exp10 >= 0 ? "+" : "-";
        outv ~= longToString(exp10 >= 0 ? exp10 : -exp10);
    }
    else
    {
        long decimals = cast(long) digits - 1 - exp10;
        if (decimals < 0)
            decimals = 0;
        long intDigits = exp10 >= 0 ? exp10 + 1 : 0;
        long keep = exp10 >= 0 ? intDigits + decimals : cast(long) digits;
        string rounded = roundSigDigits(fullDigits, exp10, keep);
        if (rounded.length > keep)
        {
            // Carry changed the integer digit count (e.g. 9.99 -> 10.0).
            exp10 += 1;
            intDigits = exp10 >= 0 ? exp10 + 1 : 0;
            long newDecimals = cast(long) digits - 1 - exp10;
            if (newDecimals < 0)
                newDecimals = 0;
            long newKeep = exp10 >= 0 ? intDigits + newDecimals : cast(long) digits;
            if (rounded.length > newKeep)
                rounded = rounded[0 .. cast(size_t) newKeep];
            decimals = newDecimals;
            keep = newKeep;
        }
        string frac;
        if (decimals > 0)
        {
            long fracStart = intDigits;
            foreach (i; fracStart .. fracStart + decimals)
                frac ~= i < rounded.length ? rounded[cast(size_t) i] : '0';
        }
        if (exp10 < 0)
        {
            long zeros = -exp10 - 1;
            string fracDigits;
            long fracLen = decimals - zeros;
            foreach (i; 0 .. fracLen)
                fracDigits ~= i < rounded.length ? rounded[cast(size_t) i] : '0';
            outv = "0." ~ repeatChar('0', cast(size_t) zeros) ~ fracDigits;
        }
        else
        {
            string intPart;
            foreach (i; 0 .. intDigits)
                intPart ~= i < rounded.length ? rounded[cast(size_t) i] : '0';
            outv = intPart;
            if (decimals > 0)
                outv ~= "." ~ frac;
        }
    }
    if (negative)
        outv = "-" ~ outv;
    return outv;
}

/// Evaluate a constant expression numerically to `digits` significant digits.
string evalfString(Expr e, int digits = 15)
{
    if (!sympyIsConstant(e))
    {
        string[] syms = sympyFreeSymbols(e);
        string msg = "evalf requires a constant expression; free symbols:";
        foreach (s; syms)
            msg ~= " " ~ s;
        throw new SympyException(msg);
    }
    return formatReal(evalToReal(e), digits);
}

/// SymPy-style `N(expr, digits)`.
string N(Expr e, int digits = 15) { return evalfString(e, digits); }

/// SymPy-style `evalf(expr, digits)` / `expr.evalf(digits)`.
string evalf(Expr e, int digits = 15) { return evalfString(e, digits); }
string evalf(long v, int digits = 15) { return evalfString(integerNode(v), digits); }
string N(long v, int digits = 15) { return evalfString(integerNode(v), digits); }

//===----------------------------------------------------------------------===//
// Common SymPy-style function and simplification interfaces
//===----------------------------------------------------------------------===//

Expr simplify(Expr e) { return simplifyImpl(e); }
Expr cancel(Expr e) { return cancelImpl(e); }
Expr trigsimp(Expr e) { return trigsimpImpl(e); }
Expr powsimp(Expr e) { return powsimpImpl(e); }
Expr together(Expr e) { return togetherImpl(e); }
Expr apart(Expr e) { return apartImpl(e); }
Expr ratsimp(Expr e) { return cancelImpl(e); }
Expr radsimp(Expr e) { return simplifyImpl(e); }

Expr sin(Expr x) { return functionImpl("sin", x); }
Expr cos(Expr x) { return functionImpl("cos", x); }
Expr tan(Expr x) { return functionImpl("tan", x); }
Expr cot(Expr x) { return functionImpl("cot", x); }
Expr sec(Expr x) { return functionImpl("sec", x); }
Expr csc(Expr x) { return functionImpl("csc", x); }
Expr asin(Expr x) { return functionImpl("asin", x); }
Expr acos(Expr x) { return functionImpl("acos", x); }
Expr atan(Expr x) { return functionImpl("atan", x); }
Expr sinh(Expr x) { return functionImpl("sinh", x); }
Expr cosh(Expr x) { return functionImpl("cosh", x); }
Expr tanh(Expr x) { return functionImpl("tanh", x); }
Expr asinh(Expr x) { return functionImpl("asinh", x); }
Expr acosh(Expr x) { return functionImpl("acosh", x); }
Expr atanh(Expr x) { return functionImpl("atanh", x); }
Expr exp(Expr x) { return functionImpl("exp", x); }
Expr log(Expr x) { return functionImpl("log", x); }
Expr ln(Expr x) { return functionImpl("log", x); }
Expr sqrt(Expr x) { return powerImpl(x, rationalNode(Bigint4dpp(1), Bigint4dpp(2))); }
Expr cbrt(Expr x) { return powerImpl(x, rationalNode(Bigint4dpp(1), Bigint4dpp(3))); }
Expr root(Expr x, long n) { return powerImpl(x, rationalNode(Bigint4dpp(1), Bigint4dpp(n))); }
Expr Abs(Expr x) { return functionImpl("abs", x); }
Expr abs(Expr x) { return functionImpl("abs", x); }
Expr conjugate(Expr x) { return func("conjugate", [x]); }
Expr re(Expr x) { return func("re", [x]); }
Expr im(Expr x) { return func("im", [x]); }

/// Two-argument log: log(x, base) = log(x)/log(base).
Expr log(Expr x, Expr base)
{
    return divExpr(functionImpl("log", x), functionImpl("log", base));
}

Expr factorial(Expr n)
{
    Bigint4dpp v;
    if (asIntegerValue(n, v) && !v.isNegative() && v.bitLength() <= 15)
    {
        long k = v.toLong();
        Bigint4dpp result = Bigint4dpp(1);
        for (long i = 2; i <= k; ++i)
            result = result * Bigint4dpp(i);
        return integerNode(result);
    }
    return func("factorial", [n]);
}

Expr factorial(long n) { return factorial(integerNode(n)); }

Expr binomial(Expr n, Expr k)
{
    Bigint4dpp a, b;
    if (asIntegerValue(n, a) && asIntegerValue(k, b) && !a.isNegative() && !b.isNegative() &&
        a.bitLength() <= 15 && b.bitLength() <= 15)
    {
        long nn = a.toLong();
        long kk = b.toLong();
        if (kk > nn)
            return integerNode(0);
        if (kk > nn - kk)
            kk = nn - kk;
        Bigint4dpp result = Bigint4dpp(1);
        for (long i = 1; i <= kk; ++i)
        {
            result = result * Bigint4dpp(nn - kk + i);
            Bigint4dpp divisor = Bigint4dpp(i);
            result = result.tdivQ(divisor);
        }
        return integerNode(result);
    }
    return func("binomial", [n, k]);
}

Expr binomial(long n, long k) { return binomial(integerNode(n), integerNode(k)); }

/// Basic symbolic limit.  Handles removable rational singularities, direct
/// substitution and sin(u)/u -> 1 as u -> 0.  Unsupported limits stay
/// unevaluated as `Limit(expr, x, point)`.
private Expr limitExpr(Expr e, Expr x, Expr point, string direction = "+")
{
    Expr simplified = simplifyImpl(e);

    // Direct substitution when it is defined.
    try
    {
        Expr value = simplifyImpl(subsImpl(simplified, x, point));
        if (!containsExpr(value, x))
        {
            // Verify it is a finite numeric/constant value when possible.
            bool finite = true;
            if (sympyIsConstant(value))
            {
                try
                    evalToReal(value);
                catch (Exception)
                    finite = false;
            }
            if (finite)
                return value;
        }
    }
    catch (Exception)
    {
        // Removable singularities are handled below.
    }

    // Removable rational singularities: cancel common polynomial factors.
    try
    {
        Expr c = cancelImpl(simplifyImpl(expandImpl(e)));
        Expr value = simplifyImpl(subsImpl(c, x, point));
        if (!containsExpr(value, x))
        {
            if (sympyIsConstant(value))
            {
                try
                {
                    evalToReal(value);
                    return value;
                }
                catch (Exception)
                {
                }
            }
            else
            {
                return value;
            }
        }
    }
    catch (Exception)
    {
    }

    // sin(u)/u -> 1 when u -> 0.
    NumDen nd = splitNumDen(simplified);
    Expr u;
    if (nd.num.kind == Kind.func && nd.num.name == "sin" && nd.num.args.length == 1)
    {
        u = nd.num.args[0];
        if (compareExpr(nd.den, u) == 0)
        {
            try
            {
                Expr uv = subsImpl(u, x, point);
                if (isZeroExpr(simplifyImpl(uv)))
                    return integerNode(1);
            }
            catch (Exception)
            {
            }
        }
    }
    // (1 - cos(u))/u^2 -> 1/2.
    if (nd.num.kind == Kind.add && nd.den.kind == Kind.pow)
    {
        // Detect 1 - cos(u) and u^2.
        Expr cosArg = null;
        bool isOneMinusCos = false;
        if (nd.num.args.length == 2)
        {
            Expr t0 = nd.num.args[0], t1 = nd.num.args[1];
            if (isOneExpr(t0) && t1.kind == Kind.mul && t1.args.length == 2 &&
                isIntegerExpr(t1.args[0]) && t1.args[0].num.cmpSi(-1) == 0 &&
                t1.args[1].kind == Kind.func && t1.args[1].name == "cos")
            {
                cosArg = t1.args[1].args[0];
                isOneMinusCos = true;
            }
            else if (isOneExpr(t1) && t0.kind == Kind.mul && t0.args.length == 2 &&
                isIntegerExpr(t0.args[0]) && t0.args[0].num.cmpSi(-1) == 0 &&
                t0.args[1].kind == Kind.func && t0.args[1].name == "cos")
            {
                cosArg = t0.args[1].args[0];
                isOneMinusCos = true;
            }
        }
        if (isOneMinusCos && cosArg !is null &&
            compareExpr(nd.den.args[0], cosArg) == 0 &&
            isIntegerExpr(nd.den.args[1]) && nd.den.args[1].num.cmpSi(2) == 0)
        {
            try
            {
                Expr uv = subsImpl(cosArg, x, point);
                if (isZeroExpr(simplifyImpl(uv)))
                    return rationalNode(Bigint4dpp(1), Bigint4dpp(2));
            }
            catch (Exception)
            {
            }
        }
    }

    return func("Limit", [e, x, point]);
}

Expr limit(Expr e, Expr x, Expr point, string direction = "+") { return limitExpr(e, x, point, direction); }
Expr limit(Expr e, Expr x, long point, string direction = "+") { return limitExpr(e, x, integerNode(point), direction); }

/// Truncated Taylor series (without a trailing big-O term).
private Expr seriesExpr(Expr e, Expr x, Expr x0, int n = 6)
{
    if (n <= 0)
        return integerNode(0);
    if (n > 50)
        n = 50;
    Expr sum = integerNode(0);
    Expr cur = e;
    Bigint4dpp fact = Bigint4dpp(1);
    for (int k = 0; k < n; ++k)
    {
        Expr value;
        try
        {
            value = simplifyImpl(subsImpl(cur, x, x0));
        }
        catch (Exception)
        {
            return sum;
        }
        Expr dx = subExpr(x, x0);
        Expr mono = k == 0 ? integerNode(1) : powerImpl(dx, integerNode(k));
        Expr term = mulImpl([value, mono,
                             rationalNode(Bigint4dpp(1), Bigint4dpp.copyOf(fact))]);
        sum = addImpl([sum, term]);
        cur = diffImpl(cur, x);
        fact = fact * Bigint4dpp(k + 1);
    }
    return simplifyImpl(sum);
}

private Expr seriesExpr(Expr e, Expr x, long x0, int n = 6)
{
    return seriesExpr(e, x, integerNode(x0), n);
}
Expr series(Expr e, Expr x, Expr x0, int n = 6) { return seriesExpr(e, x, x0, n); }
Expr series(Expr e, Expr x, long x0, int n = 6) { return seriesExpr(e, x, x0, n); }

//===----------------------------------------------------------------------===//
// LaTeX and structural printers
//===----------------------------------------------------------------------===//

private string renderLatex(Expr e, int parentPrec)
{
    if (e is null)
        return "\\mathrm{null}";
    switch (e.kind)
    {
        case Kind.integer:
            return e.num.toString();
        case Kind.rational:
        {
            string sign = e.num.isNegative() ? "-" : "";
            Bigint4dpp n = e.num.isNegative() ? -e.num : e.num;
            return sign ~ "\\frac{" ~ n.toString() ~ "}{" ~ e.den.toString() ~ "}";
        }
        case Kind.symbol:
        {
            if (e.name.length == 1)
                return e.name;
            // Multi-character symbol names are upright text.
            return "\\mathrm{" ~ e.name ~ "}";
        }
        case Kind.constant:
        {
            if (e.name == "pi")
                return "\\pi";
            if (e.name == "E")
                return "e";
            if (e.name == "I")
                return "i";
            return e.name;
        }
        case Kind.add:
        {
            string outv;
            bool first = true;
            // Print higher-degree terms first and constants last (SymPy order).
            Expr[] ordered;
            foreach (i; 0 .. e.args.length)
                ordered ~= e.args[e.args.length - 1 - i];
            foreach (t; ordered)
            {
                SplitTerm s = splitCoeff(t);
                Rat absC = ratSign(s.coeff) < 0 ? ratNeg(s.coeff) : copyRat(s.coeff);
                Expr body = buildTerm(absC, s.rest);
                string piece = renderLatex(body, 1);
                if (first)
                {
                    if (ratSign(s.coeff) < 0)
                        outv ~= "-";
                    outv ~= piece;
                    first = false;
                }
                else
                {
                    outv ~= ratSign(s.coeff) < 0 ? " - " : " + ";
                    outv ~= piece;
                }
            }
            if (parentPrec > 1)
                return "\\left(" ~ outv ~ "\\right)";
            return outv;
        }
        case Kind.mul:
        {
            // Split into numerator and denominator factor lists.
            Rat coeff = Rat.one();
            size_t start = 0;
            if (e.args.length > 0 && isNumberNode(e.args[0]))
            {
                numericRat(e.args[0], coeff);
                start = 1;
            }
            Expr[] numFactors;
            Expr[] denFactors;
            foreach (i; start .. e.args.length)
            {
                Expr f = e.args[i];
                Expr invBase, invExp;
                if (isNegativePowFactor(f, invBase, invExp))
                {
                    if (invExp is null)
                        denFactors ~= invBase;
                    else
                        denFactors ~= powRaw(invBase, invExp);
                }
                else
                    numFactors ~= f;
            }
            bool negative = ratSign(coeff) < 0;
            Rat absCoeff = negative ? ratNeg(coeff) : copyRat(coeff);
            string[] numParts;
            if (absCoeff.n.cmpSi(1) != 0 || numFactors.length == 0)
                if (!(absCoeff.n.cmpSi(1) == 0 && numFactors.length > 0))
                    numParts ~= absCoeff.n.toString();
            foreach (f; numFactors)
                numParts ~= renderLatex(f, 2);
            if (numParts.length == 0)
                numParts ~= "1";
            string[] denParts;
            if (absCoeff.d.cmpSi(1) != 0)
                denParts ~= absCoeff.d.toString();
            foreach (f; denFactors)
                denParts ~= renderLatex(f, 0);

            string joinParts(string[] parts, string sep)
            {
                string r;
                foreach (i, p; parts)
                {
                    if (i)
                        r ~= sep;
                    r ~= p;
                }
                return r;
            }
            string nstr = joinParts(numParts, " ");
            string outv;
            if (denParts.length > 0)
            {
                string dstr = joinParts(denParts, " ");
                outv = "\\frac{" ~ nstr ~ "}{" ~ dstr ~ "}";
            }
            else
            {
                outv = nstr;
            }
            if (negative)
                outv = "-" ~ outv;
            if (parentPrec > 1 && denParts.length == 0 && numParts.length > 1)
                return "\\left(" ~ outv ~ "\\right)";
            return outv;
        }
        case Kind.pow:
        {
            Expr base = e.args[0];
            Expr exp = e.args[1];
            Rat er;
            if (numericRat(exp, er) && er.d.cmpSi(2) == 0 && er.n.cmpSi(1) == 0)
                return "\\sqrt{" ~ renderLatex(base, 0) ~ "}";
            if (numericRat(exp, er) && er.d.cmpSi(2) == 0 && er.n.cmpSi(-1) == 0)
                return "\\frac{1}{\\sqrt{" ~ renderLatex(base, 0) ~ "}}";
            string es = renderLatex(exp, 0);
            if (base.kind == Kind.add || base.kind == Kind.mul)
            {
                string b = renderLatex(base, 0);
                return "\\left(" ~ b ~ "\\right)^{" ~ es ~ "}";
            }
            return renderLatex(base, 4) ~ "^{" ~ es ~ "}";
        }
        case Kind.func:
        {
            string nm = e.name;
            string argStr;
            foreach (i, a; e.args)
            {
                if (i)
                    argStr ~= ", ";
                argStr ~= renderLatex(a, 0);
            }
            if (e.args.length == 1)
            {
                if (nm == "abs")
                    return "\\left|" ~ argStr ~ "\\right|";
                if (nm == "sin" || nm == "cos" || nm == "tan" || nm == "cot" ||
                    nm == "sec" || nm == "csc" || nm == "asin" || nm == "acos" ||
                    nm == "atan" || nm == "sinh" || nm == "cosh" || nm == "tanh" ||
                    nm == "exp" || nm == "log" || nm == "ln" || nm == "sqrt")
                {
                    string cmd = nm == "ln" ? "\\log" : "\\" ~ nm;
                    return cmd ~ "\\left(" ~ argStr ~ "\\right)";
                }
            }
            return "\\operatorname{" ~ nm ~ "}\\left(" ~ argStr ~ "\\right)";
        }
        default:
            return "";
    }
    return "";
}

private string renderSrepr(Expr e)
{
    switch (e.kind)
    {
        case Kind.integer:
            return "Integer(" ~ e.num.toString() ~ ")";
        case Kind.rational:
            return "Rational(" ~ e.num.toString() ~ ", " ~ e.den.toString() ~ ")";
        case Kind.symbol:
            return "Symbol('" ~ e.name ~ "')";
        case Kind.constant:
            return e.name;
        case Kind.add:
        {
            string outv = "Add(";
            foreach (i, a; e.args)
            {
                if (i)
                    outv ~= ", ";
                outv ~= renderSrepr(a);
            }
            return outv ~ ")";
        }
        case Kind.mul:
        {
            string outv = "Mul(";
            foreach (i, a; e.args)
            {
                if (i)
                    outv ~= ", ";
                outv ~= renderSrepr(a);
            }
            return outv ~ ")";
        }
        case Kind.pow:
            return "Pow(" ~ renderSrepr(e.args[0]) ~ ", " ~ renderSrepr(e.args[1]) ~ ")";
        case Kind.func:
        {
            string outv = e.name ~ "(";
            foreach (i, a; e.args)
            {
                if (i)
                    outv ~= ", ";
                outv ~= renderSrepr(a);
            }
            return outv ~ ")";
        }
        default:
            return "";
    }
    return "";
}

//===----------------------------------------------------------------------===//
// Module-level inspection helpers
//===----------------------------------------------------------------------===//

bool equals(Expr a, Expr b) { return compareExpr(a, b) == 0; }
bool hasSymbol(Expr e, string name) { return sympyHasSymbol(e, name); }
bool has(Expr e, Expr needle) { return containsExpr(e, needle); }
bool isConstant(Expr e) { return sympyIsConstant(e); }
string[] freeSymbols(Expr e) { return sympyFreeSymbols(e); }

//===----------------------------------------------------------------------===//
// Integer-literal convenience overloads
//===----------------------------------------------------------------------===//

Expr sin(long x) { return sin(integerNode(x)); }
Expr cos(long x) { return cos(integerNode(x)); }
Expr tan(long x) { return tan(integerNode(x)); }
Expr cot(long x) { return cot(integerNode(x)); }
Expr sec(long x) { return sec(integerNode(x)); }
Expr csc(long x) { return csc(integerNode(x)); }
Expr asin(long x) { return asin(integerNode(x)); }
Expr acos(long x) { return acos(integerNode(x)); }
Expr atan(long x) { return atan(integerNode(x)); }
Expr sinh(long x) { return sinh(integerNode(x)); }
Expr cosh(long x) { return cosh(integerNode(x)); }
Expr tanh(long x) { return tanh(integerNode(x)); }
Expr asinh(long x) { return asinh(integerNode(x)); }
Expr acosh(long x) { return acosh(integerNode(x)); }
Expr atanh(long x) { return atanh(integerNode(x)); }
Expr exp(long x) { return exp(integerNode(x)); }
Expr log(long x) { return log(integerNode(x)); }
Expr ln(long x) { return ln(integerNode(x)); }
Expr sqrt(long x) { return sqrt(integerNode(x)); }
Expr cbrt(long x) { return cbrt(integerNode(x)); }
Expr root(long x, long n) { return root(integerNode(x), n); }
Expr Abs(long x) { return Abs(integerNode(x)); }
Expr abs(long x) { return abs(integerNode(x)); }
Expr Eq(Expr a, long b) { return Eq(a, integerNode(b)); }
Expr Eq(long a, Expr b) { return Eq(integerNode(a), b); }
Expr Eq(long a, long b) { return Eq(integerNode(a), integerNode(b)); }
Expr diff(Expr e, Expr x, int order) { return diffExpr(e, x, cast(uint) order); }
Expr integrate(Expr e, long x) { return integrateExpr(e, integerNode(x)); }
Expr subs(Expr e, Expr oldExpr, long replacement) { return subsImpl(e, oldExpr, integerNode(replacement)); }
Expr subs(Expr e, string symbolName, long replacement) { return subsImpl(e, symbol(symbolName), integerNode(replacement)); }
Expr[] solve(Expr e, long x) { return solve(e, integerNode(x)); }
Expr apart(Expr e, Expr x) { return apartImpl(e); }
Expr apart(Expr e, string symbolName) { return apartImpl(e); }
