/**
 * Sympy4dpp --- a SymPy-style computer algebra library for D++.
 *
 * This module is the D++ binding to the native C++ symbolic engine shipped
 * under `etc/sympy4dpp`. The engine is compiled as `libsympy4dpp`; the
 * `pragma(lib, ...)` below asks the linker to link it automatically.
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

import core.stdc.stdlib : free, malloc;
import core.stdc.string : memcpy, strlen;

pragma(lib, "sympy4dpp");
version (OSX)
    pragma(lib, "c++");
else version (linux)
    pragma(lib, "stdc++");

private extern (C)
{
    struct sp4d_expr;

    struct sp4d_expr_list
    {
        sp4d_expr** items;
        size_t count;
    }

    sp4d_expr* sp4d_integer(long value);
    sp4d_expr* sp4d_integer_str(const(char)* decimal);
    sp4d_expr* sp4d_rational_str(const(char)* numerator, const(char)* denominator);
    sp4d_expr* sp4d_symbol(const(char)* name);
    sp4d_expr* sp4d_parse(const(char)* text);

    sp4d_expr* sp4d_add(const(sp4d_expr)* a, const(sp4d_expr)* b);
    sp4d_expr* sp4d_sub(const(sp4d_expr)* a, const(sp4d_expr)* b);
    sp4d_expr* sp4d_mul(const(sp4d_expr)* a, const(sp4d_expr)* b);
    sp4d_expr* sp4d_div(const(sp4d_expr)* a, const(sp4d_expr)* b);
    sp4d_expr* sp4d_pow(const(sp4d_expr)* base, const(sp4d_expr)* exponent);
    sp4d_expr* sp4d_neg(const(sp4d_expr)* a);

    sp4d_expr* sp4d_expand(const(sp4d_expr)* expr);
    sp4d_expr* sp4d_factor(const(sp4d_expr)* expr);
    sp4d_expr* sp4d_simplify(const(sp4d_expr)* expr);
    sp4d_expr* sp4d_cancel(const(sp4d_expr)* expr);
    sp4d_expr* sp4d_diff(const(sp4d_expr)* expr, const(sp4d_expr)* symbol, uint order);
    sp4d_expr* sp4d_integrate(const(sp4d_expr)* expr, const(sp4d_expr)* symbol);
    sp4d_expr* sp4d_subs(const(sp4d_expr)* expr, const(sp4d_expr)* symbol, const(sp4d_expr)* value);

    int sp4d_solve(const(sp4d_expr)* expr, const(sp4d_expr)* symbol, sp4d_expr_list* result);
    void sp4d_expr_list_free(sp4d_expr_list* result);

    char* sp4d_str(const(sp4d_expr)* expr);
    char* sp4d_evalf(const(sp4d_expr)* expr, int digits);

    int sp4d_equals(const(sp4d_expr)* a, const(sp4d_expr)* b);
    int sp4d_has_symbol(const(sp4d_expr)* expr, const(char)* name);

    void sp4d_free(sp4d_expr* expr);
    void sp4d_free_string(char* text);
    const(char)* sp4d_last_error();
}

/// Raised when the underlying symbolic engine reports an error.
class SympyException : Exception
{
    this(string msg)
    {
        super("sympy4dpp: " ~ msg);
    }
}

private struct CString
{
    const(char)* ptr;

    this(string s)
    {
        auto buf = cast(char*) malloc(s.length + 1);
        if (buf is null)
            throw new SympyException("out of memory converting string");
        if (s.length)
            memcpy(buf, s.ptr, s.length);
        buf[s.length] = '\0';
        ptr = buf;
    }

    ~this()
    {
        if (ptr !is null)
        {
            free(cast(void*) ptr);
            ptr = null;
        }
    }
}

private string longToString(long value)
{
    if (value == 0)
        return "0";
    const bool negative = value < 0;
    // Avoid signed overflow for LONG_MIN.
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

private string takeOwnedString(char* p)
{
    if (p is null)
    {
        checkError();
        throw new SympyException("failed to render expression");
    }
    scope (exit)
        sp4d_free_string(p);
    return p[0 .. strlen(p)].idup;
}

private void checkError()
{
    auto msg = sp4d_last_error();
    if (msg !is null && msg[0] != '\0')
        throw new SympyException(msg[0 .. strlen(msg)].idup);
}

private Expr wrap(sp4d_expr* handle)
{
    if (handle is null)
    {
        checkError();
        throw new SympyException("null expression handle");
    }
    return new Expr(handle);
}

/**
 * An immutable symbolic expression with canonical automatic simplification.
 * Use the module-level factory functions (`symbol`, `integer`, `parse`, ...)
 * and operators (`+`, `-`, `*`, `/`, `^^`).
 */
final class Expr
{
    private sp4d_expr* handle;

    private this(sp4d_expr* h)
    {
        handle = h;
    }

    ~this()
    {
        if (handle !is null)
        {
            sp4d_free(handle);
            handle = null;
        }
    }

    /// SymPy-style string form, e.g. `x**2 + 2*x + 1`.
    override string toString()
    {
        return takeOwnedString(sp4d_str(handle));
    }

    /// Structural equality (canonical forms are unique).
    bool opEquals(Expr rhs) const
    {
        if (rhs is null)
            return false;
        return sp4d_equals(handle, rhs.handle) != 0;
    }

    Expr opBinary(string op)(Expr rhs) if (op == "+" || op == "-" || op == "*" || op == "/")
    {
        if (rhs is null)
            throw new SympyException("null right operand");
        static if (op == "+")
            return wrap(sp4d_add(handle, rhs.handle));
        else static if (op == "-")
            return wrap(sp4d_sub(handle, rhs.handle));
        else static if (op == "*")
            return wrap(sp4d_mul(handle, rhs.handle));
        else
            return wrap(sp4d_div(handle, rhs.handle));
    }

    Expr opBinary(string op)(long rhs) if (op == "+" || op == "-" || op == "*" || op == "/")
    {
        return opBinary!op(integer(rhs));
    }

    Expr opBinaryRight(string op)(long lhs) if (op == "+" || op == "-" || op == "*" || op == "/")
    {
        return integer(lhs).opBinary!op(this);
    }

    /// Power operator: `x ^^ 2` or `x ^^ y`.
    Expr opBinary(string op)(Expr rhs) if (op == "^^")
    {
        if (rhs is null)
            throw new SympyException("null exponent");
        return wrap(sp4d_pow(handle, rhs.handle));
    }

    Expr opBinary(string op)(long rhs) if (op == "^^")
    {
        return wrap(sp4d_pow(handle, integer(rhs).handle));
    }

    Expr opUnary(string op : "-")()
    {
        return wrap(sp4d_neg(handle));
    }

    Expr opUnary(string op : "+")()
    {
        return this;
    }
}

/// Create a symbol, e.g. `symbol("x")`.
Expr symbol(string name)
{
    auto c = CString(name);
    return wrap(sp4d_symbol(c.ptr));
}

/// Alias for `symbol`.
alias sym = symbol;

/// Create an arbitrary-size integer from a decimal string.
Expr integer(string decimal)
{
    auto c = CString(decimal);
    return wrap(sp4d_integer_str(c.ptr));
}

/// Create an integer from `long`.
Expr integer(long value)
{
    return wrap(sp4d_integer(value));
}

/// Create a normalized rational number from decimal strings.
Expr rational(string numerator, string denominator)
{
    auto cNum = CString(numerator);
    auto cDen = CString(denominator);
    return wrap(sp4d_rational_str(cNum.ptr, cDen.ptr));
}

/// Create a normalized rational number.
Expr rational(long numerator, long denominator)
{
    return rational(longToString(numerator), longToString(denominator));
}

/// Parse a SymPy-like expression (`2*x**2 + sin(x) - 1/2`, `sqrt(2)`, ...).
Expr parse(string text)
{
    auto c = CString(text);
    return wrap(sp4d_parse(c.ptr));
}

/// Alias for `parse`.
alias S = parse;

Expr add(Expr a, Expr b) { return a + b; }
Expr sub(Expr a, Expr b) { return a - b; }
Expr mul(Expr a, Expr b) { return a * b; }
Expr div(Expr a, Expr b) { return a / b; }
Expr pow(Expr base, Expr exponent) { return base ^^ exponent; }
Expr pow(Expr base, long exponent) { return base ^^ exponent; }
Expr neg(Expr a) { return -a; }

/// Expand products and positive integer powers of sums.
Expr expand(Expr e)
{
    return wrap(sp4d_expand(e.handle));
}

/// Factor polynomials over the rationals and extract common factors.
Expr factor(Expr e)
{
    return wrap(sp4d_factor(e.handle));
}

/// Apply basic trigonometric identities and cancel rational functions.
Expr simplify(Expr e)
{
    return wrap(sp4d_simplify(e.handle));
}

/// Cancel common polynomial factors in a rational expression.
Expr cancel(Expr e)
{
    return wrap(sp4d_cancel(e.handle));
}

/// Differentiate `e` with respect to `variable`, optionally to `order`.
Expr diff(Expr e, Expr variable, uint order = 1)
{
    return wrap(sp4d_diff(e.handle, variable.handle, order));
}

/// Indefinite integration with respect to `variable`.
Expr integrate(Expr e, Expr variable)
{
    return wrap(sp4d_integrate(e.handle, variable.handle));
}

/// Substitute `variable` with `value` throughout `e`.
Expr subs(Expr e, Expr variable, Expr value)
{
    return wrap(sp4d_subs(e.handle, variable.handle, value.handle));
}

/// Solve `e == 0` for `variable` (polynomial equations; solves linear,
/// quadratic and rational-root factorable higher-degree equations).
Expr[] solve(Expr e, Expr variable)
{
    sp4d_expr_list list = void;
    if (sp4d_solve(e.handle, variable.handle, &list) != 0)
    {
        checkError();
        throw new SympyException("solve failed");
    }
    scope (exit)
        sp4d_expr_list_free(&list);

    auto result = new Expr[list.count];
    foreach (i; 0 .. list.count)
    {
        // Transfer ownership of each handle to its Expr wrapper; clearing the
        // slot makes scope(exit) free only handles not yet wrapped.
        result[i] = wrap(list.items[i]);
        list.items[i] = null;
    }
    return result;
}

/// Numerically evaluate a constant expression to `digits` significant digits.
string evalf(Expr e, int digits = 15)
{
    return takeOwnedString(sp4d_evalf(e.handle, digits));
}

/// Structural equality helper.
bool equals(Expr a, Expr b)
{
    return sp4d_equals(a.handle, b.handle) != 0;
}

/// Whether `e` contains the named symbol.
bool hasSymbol(Expr e, string name)
{
    auto c = CString(name);
    return sp4d_has_symbol(e.handle, c.ptr) != 0;
}