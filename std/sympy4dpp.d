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

