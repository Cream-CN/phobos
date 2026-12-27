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
