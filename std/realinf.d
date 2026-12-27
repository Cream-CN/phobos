/**
 * realinf -- arbitrary precision binary floating point numbers.
 *
 * Header-only library built on `std.bigint4dpp` (Boost Software License 1.0).
 * A finite non-zero `RealInf` stores `sign * mantissa * 2^exponent`, where
 * the mantissa has at most `prec` bits (default 256), rounded to nearest
 * even. Precision is per value and can be changed with `setPrecision`.
 *
 * Supports addition, subtraction, multiplication, division, square root,
 * integer powers, comparisons, exact decimal parsing and decimal formatting,
 * plus IEEE-style zero / infinity / NaN values.
 */
module std.realinf;

import core.stdc.stdlib : strtod;
import core.stdc.string : memcpy;
import std.bigint4dpp;

/// Thrown on malformed RealInf strings.
class RealInfException : Exception
{
    this(string msg, string file = __FILE__, size_t line = __LINE__) pure nothrow @safe
    {
        super(msg, file, line);
    }
}

private enum long POW10_LIMIT = 1_000_000;

private string longToStr(long v) pure @safe
{
    if (v == 0)
        return "0";
    bool negative = v < 0;
    ulong u = negative ? cast(ulong)(-(v + 1)) + 1 : cast(ulong) v;
    char[24] buf;
    size_t n = 0;
    while (u != 0)
    {
        buf[n++] = cast(char)('0' + (u % 10));
        u /= 10;
    }
    if (negative)
        buf[n++] = '-';
    char[] outb = new char[n];
    foreach (i; 0 .. n)
        outb[i] = buf[n - 1 - i];
    return outb.idup;
}

struct RealInf
{
    enum Kind : ubyte { finite, infinity, nan }

    size_t prec = 256;      /// mantissa precision in bits
    Bigint4dpp mant;        /// non-negative magnitude mantissa
    long exp = 0;           /// binary exponent: value = sign * mant * 2^exp
    bool neg = false;       /// sign bit
    Kind kind = Kind.finite;

    this(size_t precisionBits) pure nothrow @safe
    {
        prec = precisionBits < 2 ? 2 : precisionBits;
    }

    this(ref return scope const RealInf other) pure nothrow @safe
    {
        prec = other.prec;
        mant = Bigint4dpp.copyOf(other.mant);
        exp = other.exp;
        neg = other.neg;
        kind = other.kind;
    }

}
