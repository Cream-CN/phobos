/**
 * realinf -- arbitrary precision binary floating point numbers.
 *
 * Header-only library built on `std.bigint4dpp` (Boost Software License 1.0).
 * A finite non-zero `RealInf` stores `sign * mantissa * 2^exponent`, where
 * the mantissa has at most `prec` bits (default 256), rounded to nearest
 * even. Precision is per value and can be changed with `setPrecision`.
 *
 * Supports addition, subtraction, multiplication, division, square root,
 * integer and real powers, comparisons, exact decimal parsing and decimal
 * formatting, elementary transcendental functions (`exp`, `ln`, `log`,
 * `log10`, `log2`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `sinh`,
 * `cosh`, `tanh`), plus IEEE-style zero / infinity / NaN values.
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
private enum size_t MAX_PRECISION_BITS = 1 << 22;

private size_t clampPrec(size_t p) pure nothrow @nogc @safe
{
    if (p < 2)
        return 2;
    if (p > MAX_PRECISION_BITS)
        return MAX_PRECISION_BITS;
    return p;
}

private bool topPos(size_t bits, long exp, out long top) pure nothrow @safe
{
    if (bits == 0)
    {
        top = exp;
        return true;
    }
    if (bits > cast(size_t) long.max)
        return false;
    return addExpChecked(cast(long)(bits - 1), exp, top);
}

private bool addExpChecked(long a, long b, out long r) pure nothrow @safe
{
    if (b > 0 && a > long.max - b)
        return false;
    if (b < 0 && a < long.min - b)
        return false;
    r = a + b;
    return true;
}

private bool subExpChecked(long a, long b, out long r) pure nothrow @safe
{
    if (b > 0 && a < long.min + b)
        return false;
    if (b < 0 && a > long.max + b)
        return false;
    r = a - b;
    return true;
}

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
    long binaryExp = 0;           /// binary exponent: value = sign * mant * 2^binaryExp
    bool neg = false;       /// sign bit
    Kind kind = Kind.finite;

    this(size_t precisionBits) pure nothrow @safe
    {
        prec = clampPrec(precisionBits);
    }

    this(ref return scope const RealInf other) pure nothrow @safe
    {
        prec = clampPrec(other.prec);
        mant = Bigint4dpp.copyOf(other.mant);
        binaryExp = other.binaryExp;
        neg = other.neg;
        kind = other.kind;
    }

    private static Bigint4dpp pow5(ulong k) pure nothrow @safe
    {
        Bigint4dpp p = Bigint4dpp(5);
        p.powUi(k);
        return p;
    }

    private static RealInf makeNormalized(size_t precisionBits, Bigint4dpp m, long e, bool negative) pure nothrow @safe
    {
        RealInf r;
        r.prec = clampPrec(precisionBits);
        if (m.isZero())
        {
            r.mant = Bigint4dpp.zero();
            r.binaryExp = 0;
            r.neg = false;
            r.kind = Kind.finite;
            return r;
        }
        size_t bl = m.bitLength();
        if (bl > r.prec)
        {
            size_t shift = bl - r.prec;
            bool half = m.testBit(shift - 1);
            bool sticky = m.hasLowBits(shift - 1);
            m.tdivQ2Exp(shift);
            if (half && (sticky || m.testBit(0)))
                m.addUi(1);
            if (m.bitLength() > r.prec)
            {
                m.tdivQ2Exp(1);
                if (e == long.max)
                    return infinity(negative, precisionBits);
                e += 1;
            }
            long shiftedE;
            if (!addExpChecked(e, cast(long) shift, shiftedE))
            {
                bool posOverflow = e > 0;
                return posOverflow ? infinity(negative, precisionBits) : zero(precisionBits);
            }
            e = shiftedE;
        }
        r.mant = m;
        r.binaryExp = e;
        r.neg = negative && !m.isZero();
        r.kind = Kind.finite;
        return r;
    }

    static RealInf zero(size_t precisionBits = 256) pure nothrow @safe
    {
        RealInf r;
        r.prec = clampPrec(precisionBits);
        return r;
    }

    static RealInf infinity(bool negative = false, size_t precisionBits = 256) pure nothrow @safe
    {
        RealInf r;
        r.prec = clampPrec(precisionBits);
        r.kind = Kind.infinity;
        r.neg = negative;
        return r;
    }

    static RealInf nan(size_t precisionBits = 256) pure nothrow @safe
    {
        RealInf r;
        r.prec = clampPrec(precisionBits);
        r.kind = Kind.nan;
        return r;
    }

    /// pi rounded to `precisionBits` bits.
    static RealInf pi(size_t precisionBits = 256) pure nothrow @safe
    {
        size_t p = precisionBits < 2 ? 2 : precisionBits;
        RealInf r = piAt(p + 32);
        r.setPrecision(p);
        return r;
    }

    /// Euler's number e rounded to `precisionBits` bits.
    static RealInf e(size_t precisionBits = 256) pure nothrow @safe
    {
        return fromLong(1, precisionBits).expInternal();
    }

    static RealInf fromBigint(Bigint4dpp x, size_t precisionBits = 256) pure nothrow @safe
    {
        if (x.isZero())
            return zero(precisionBits);
        bool negative = x.isNegative();
        Bigint4dpp m = x.absOp();
        return makeNormalized(precisionBits, m, 0, negative);
    }

    static RealInf fromLong(long v, size_t precisionBits = 256) pure nothrow @safe
    {
        return fromBigint(Bigint4dpp(v), precisionBits);
    }

    static RealInf fromUlong(ulong v, size_t precisionBits = 256) pure nothrow @safe
    {
        return fromBigint(Bigint4dpp.fromUlong(v), precisionBits);
    }

    static RealInf fromDouble(double v, size_t precisionBits = 256) @trusted
    {
        ulong bits;
        memcpy(&bits, &v, 8);
        bool negative = (bits >> 63) != 0;
        uint expBits = cast(uint)((bits >> 52) & 0x7FF);
        ulong frac = bits & ((1UL << 52) - 1);
        if (expBits == 0x7FF)
        {
            if (frac != 0)
                return nan(precisionBits);
            return infinity(negative, precisionBits);
        }
        if (expBits == 0 && frac == 0)
            return zero(precisionBits);
        ulong m;
        long e;
        if (expBits == 0)
        {
            m = frac;
            e = -1074;
        }
        else
        {
            m = frac | (1UL << 52);
            e = cast(long) expBits - 1023 - 52;
        }
        return makeNormalized(precisionBits, Bigint4dpp.fromUlong(m), e, negative);
    }

    /// Parses decimal scientific notation (e.g. "-1.25e-3"), "inf" or "nan".
    static RealInf fromString(const(char)[] s, size_t precisionBits = 256) pure @safe
    {
        size_t i = 0;
        while (i < s.length && (s[i] == ' ' || s[i] == '\t' || s[i] == '\n' || s[i] == '\r'))
            ++i;
        size_t end = s.length;
        while (end > i && (s[end - 1] == ' ' || s[end - 1] == '\t' || s[end - 1] == '\n' || s[end - 1] == '\r'))
            --end;
        if (i >= end)
            throw new RealInfException("RealInf: empty string");
        auto t = s[i .. end];
        bool negative = false;
        if (t[0] == '+' || t[0] == '-')
        {
            negative = t[0] == '-';
            t = t[1 .. $];
        }
        if (t == "inf" || t == "infinity" || t == "INF" || t == "Inf")
            return infinity(negative, precisionBits);
        if (t == "nan" || t == "NaN" || t == "NAN")
            return nan(precisionBits);
        if (t.length == 0)
            throw new RealInfException("RealInf: invalid number");

        char[] digits;
        long fracDigits = 0;
        bool seenDot = false;
        long explicitExp = 0;
        bool seenExp = false;
        size_t pos = 0;
        while (pos < t.length)
        {
            char c = t[pos];
            if (c >= '0' && c <= '9')
            {
                digits ~= c;
                if (seenDot)
                    ++fracDigits;
                ++pos;
            }
            else if (c == '.' && !seenDot && !seenExp)
            {
                seenDot = true;
                ++pos;
            }
            else if ((c == 'e' || c == 'E') && !seenExp && digits.length > 0)
            {
                seenExp = true;
                ++pos;
                bool eneg = false;
                if (pos < t.length && (t[pos] == '+' || t[pos] == '-'))
                {
                    eneg = t[pos] == '-';
                    ++pos;
                }
                if (pos >= t.length || t[pos] < '0' || t[pos] > '9')
                    throw new RealInfException("RealInf: invalid exponent");
                ulong ev = 0;
                while (pos < t.length && t[pos] >= '0' && t[pos] <= '9')
                {
                    ev = ev * 10 + cast(ulong)(t[pos] - '0');
                    if (ev > 1_000_000_000UL)
                        throw new RealInfException("RealInf: exponent out of range");
                    ++pos;
                }
                explicitExp = eneg ? -cast(long) ev : cast(long) ev;
            }
            else
            {
                throw new RealInfException("RealInf: invalid character in number");
            }
        }
        if (digits.length == 0)
            throw new RealInfException("RealInf: no digits in number");
        long dexp = explicitExp - fracDigits;
        if (dexp > POW10_LIMIT || dexp < -POW10_LIMIT)
            throw new RealInfException("RealInf: decimal exponent out of range");
        Bigint4dpp num = Bigint4dpp.fromString(digits, 10);
        if (num.isZero())
            return zero(precisionBits);
        Bigint4dpp den = Bigint4dpp(1);
        long binExp = dexp;
        if (dexp >= 0)
        {
            Bigint4dpp p5 = pow5(cast(ulong) dexp);
            num.mul(p5);
        }
        else
        {
            den = pow5(cast(ulong)(-dexp));
        }

        // Scale the rational num/den to roughly precisionBits + 4 mantissa bits.
        size_t target = (precisionBits < 2 ? 2 : precisionBits) + 4;
        long blNum = cast(long) num.bitLength();
        long blDen = cast(long) den.bitLength();
        long S = cast(long) target - (blNum - blDen);
        Bigint4dpp q;
        bool remNonZero = false;
        if (S >= 0)
        {
            Bigint4dpp n2 = num;
            n2.mul2Exp(cast(size_t) S);
            Bigint4dpp q2, r2;
            n2.tdivQR(den, q2, r2);
            q = q2;
            remNonZero = !r2.isZero();
        }
        else
        {
            Bigint4dpp d2 = den;
            d2.mul2Exp(cast(size_t)(-S));
            Bigint4dpp q2, r2;
            num.tdivQR(d2, q2, r2);
            q = q2;
            remNonZero = !r2.isZero();
        }
        if (remNonZero)
            q.addUi(1); // sticky marker below the guard bits
        return makeNormalized(precisionBits, q, binExp - S, negative);
    }

    static RealInf fromDecimal(const(char)[] s, size_t precisionBits = 256) pure @safe
    {
        return fromString(s, precisionBits);
    }

    // ---- properties -------------------------------------------------

    bool isZero() const pure nothrow @safe
    {
        return kind == Kind.finite && mant.isZero();
    }

    bool isFinite() const pure nothrow @safe
    {
        return kind == Kind.finite;
    }

    bool isInf() const pure nothrow @safe
    {
        return kind == Kind.infinity;
    }

    bool isNaN() const pure nothrow @safe
    {
        return kind == Kind.nan;
    }

    bool isNegative() const pure nothrow @safe
    {
        return neg;
    }

    int sign() const pure nothrow @safe
    {
        if (isNaN()) return 0;
        if (kind == Kind.infinity) return neg ? -1 : 1;
        if (mant.isZero()) return 0;
        return neg ? -1 : 1;
    }

    void setPrecision(size_t newPrec) pure nothrow @safe
    {
        newPrec = clampPrec(newPrec);
        if (kind != Kind.finite || mant.isZero())
        {
            prec = newPrec;
            return;
        }
        if (newPrec < prec)
        {
            auto n = makeNormalized(newPrec, Bigint4dpp.copyOf(mant), binaryExp, neg);
            this = n;
        }
        else
        {
            prec = newPrec;
        }
    }

    RealInf absOp() const pure nothrow @safe
    {
        RealInf r = this;
        if (!r.isNaN())
            r.neg = false;
        return r;
    }

    RealInf negated() const pure nothrow @safe
    {
        RealInf r = this;
        if (!r.isNaN())
            r.neg = !r.neg;
        return r;
    }

    // ---- comparison --------------------------------------------------

    int cmpAbs(T)(auto ref const T o) const pure nothrow @safe
        if (is(T : const RealInf))
    {
        // Preconditions: both finite and non-zero.
        long topA, topB;
        bool okA = topPos(mant.bitLength(), binaryExp, topA);
        bool okB = topPos(o.mant.bitLength(), o.binaryExp, topB);
        if (!okA || !okB)
        {
            if (!okA && okB) return 1;
            if (okA && !okB) return -1;
            long ed, td;
            if (!subExpChecked(binaryExp, o.binaryExp, ed))
                ed = binaryExp > o.binaryExp ? long.max : long.min;
            if (addExpChecked(ed, cast(long) mant.bitLength() - cast(long) o.mant.bitLength(), td))
            {
                if (td != 0) return td < 0 ? -1 : 1;
            }
            // tops equal even in the extreme-exponent path: align below
        }
        else if (topA != topB)
            return topA < topB ? -1 : 1;
        long minE = binaryExp < o.binaryExp ? binaryExp : o.binaryExp;
        ulong da = cast(ulong) binaryExp - cast(ulong) minE;
        ulong db = cast(ulong) o.binaryExp - cast(ulong) minE;
        Bigint4dpp a = Bigint4dpp.copyOf(mant);
        Bigint4dpp b = Bigint4dpp.copyOf(o.mant);
        if (da > 0) a.mul2Exp(cast(size_t) da);
        if (db > 0) b.mul2Exp(cast(size_t) db);
        return a.cmp(b);
    }

    int cmp(T)(auto ref const T o) const pure nothrow @safe
        if (is(T : const RealInf))
    {
        if (kind == Kind.nan)
            return o.kind == Kind.nan ? 0 : 1;
        if (o.kind == Kind.nan)
            return -1;
        if (kind == Kind.infinity || o.kind == Kind.infinity)
        {
            if (kind == Kind.infinity && o.kind == Kind.infinity)
            {
                if (neg == o.neg) return 0;
                return neg ? -1 : 1;
            }
            if (kind == Kind.infinity)
                return neg ? -1 : 1;
            return o.neg ? 1 : -1;
        }
        bool az = mant.isZero();
        bool bz = o.mant.isZero();
        if (az && bz) return 0;
        if (az) return o.neg ? 1 : -1;
        if (bz) return neg ? -1 : 1;
        if (neg != o.neg)
            return neg ? -1 : 1;
        int c = cmpAbs(o);
        return neg ? -c : c;
    }

    // ---- arithmetic --------------------------------------------------

    RealInf opBinary(string op, T)(auto ref const T o) const pure nothrow @safe
        if ((op == "+" || op == "-") && is(T : const RealInf))
    {
        static if (op == "-")
        {
            RealInf no = o.negated();
            return addCore(no);
        }
        else
            return addCore(o);
    }

    RealInf opBinary(string op, T)(auto ref const T o) const pure nothrow @safe
        if ((op == "+" || op == "-") && (is(T == long) || is(T == int) || is(T == ulong) || is(T == uint)))
    {
        static if (is(T == ulong) || is(T == uint))
            RealInf b = fromUlong(cast(ulong) o, prec);
        else
            RealInf b = fromLong(cast(long) o, prec);
        return opBinary!op(b);
    }

    RealInf opBinary(string op, T)(auto ref const T o) const pure nothrow @safe
        if ((op == "*" || op == "/") && (is(T == long) || is(T == int) || is(T == ulong) || is(T == uint)))
    {
        static if (is(T == ulong) || is(T == uint))
            RealInf b = fromUlong(cast(ulong) o, prec);
        else
            RealInf b = fromLong(cast(long) o, prec);
        return opBinary!op(b);
    }

    private RealInf addCore(const ref RealInf o) const pure nothrow @safe
    {
        size_t p = clampPrec(prec > o.prec ? prec : o.prec);
        if (kind == Kind.nan || o.kind == Kind.nan)
            return nan(p);
        if (kind == Kind.infinity || o.kind == Kind.infinity)
        {
            if (kind == Kind.infinity && o.kind == Kind.infinity)
            {
                if (neg != o.neg)
                    return nan(p);
                return infinity(neg, p);
            }
            if (kind == Kind.infinity)
                return infinity(neg, p);
            return infinity(o.neg, p);
        }
        if (mant.isZero() && o.mant.isZero())
            return zero(p);
        if (mant.isZero())
        {
            RealInf r = makeNormalized(p, Bigint4dpp.copyOf(o.mant), o.binaryExp, o.neg);
            return r;
        }
        if (o.mant.isZero())
            return makeNormalized(p, Bigint4dpp.copyOf(mant), binaryExp, neg);

        // Compare the actual leading-bit positions rather than raw exponents:
        // exact values such as fromLong(1) have a short mantissa and a large
        // binaryExp, so raw exponent gaps overestimate their precision. When
        // the leading bits differ by more than p+2, the smaller operand lies
        // below 1/4 ulp of the larger one and cannot change nearest-even
        // rounding at precision p.
        long topA, topB;
        bool okA = topPos(mant.bitLength(), binaryExp, topA);
        bool okB = topPos(o.mant.bitLength(), o.binaryExp, topB);
        long topDiff;
        if (!okA || !okB)
        {
            if (!okA && okB)
                topDiff = long.max;
            else if (okA && !okB)
                topDiff = long.min;
            else
            {
                long ed;
                bool okE = subExpChecked(binaryExp, o.binaryExp, ed);
                bool okD = addExpChecked(ed, cast(long) mant.bitLength() - cast(long) o.mant.bitLength(), topDiff);
                if (!okE || !okD)
                    topDiff = (binaryExp > o.binaryExp) ? long.max : long.min;
            }
        }
        else if (topA == topB)
            topDiff = 0;
        else
        {
            ulong udiff = topA > topB
                ? cast(ulong) topA - cast(ulong) topB
                : cast(ulong) topB - cast(ulong) topA;
            if (udiff > cast(ulong) long.max)
                topDiff = topA > topB ? long.max : long.min;
            else
                topDiff = topA > topB ? cast(long) udiff : -cast(long) udiff;
        }
        if (topDiff > cast(long) p + 2)
            return makeNormalized(p, Bigint4dpp.copyOf(mant), binaryExp, neg);
        if (topDiff < -(cast(long) p + 2))
            return makeNormalized(p, Bigint4dpp.copyOf(o.mant), o.binaryExp, o.neg);

        long minE = binaryExp < o.binaryExp ? binaryExp : o.binaryExp;
        ulong da = cast(ulong) binaryExp - cast(ulong) minE;
        ulong db = cast(ulong) o.binaryExp - cast(ulong) minE;
        Bigint4dpp a = Bigint4dpp.copyOf(mant);
        Bigint4dpp b = Bigint4dpp.copyOf(o.mant);
        if (da > 0) a.mul2Exp(cast(size_t) da);
        if (db > 0) b.mul2Exp(cast(size_t) db);
        if (neg == o.neg)
        {
            a.add(b);
            return makeNormalized(p, a, minE, neg);
        }
        int c = a.cmp(b);
        if (c == 0)
            return zero(p);
        if (c > 0)
        {
            a.sub(b);
            return makeNormalized(p, a, minE, neg);
        }
        b.sub(a);
        return makeNormalized(p, b, minE, o.neg);
    }

    RealInf opBinary(string op, T)(auto ref const T o) const pure nothrow @safe
        if (op == "*" && is(T : const RealInf))
    {
        size_t p = clampPrec(prec > o.prec ? prec : o.prec);
        if (kind == Kind.nan || o.kind == Kind.nan)
            return nan(p);
        if (kind == Kind.infinity || o.kind == Kind.infinity)
        {
            if (isZero() || o.isZero())
                return nan(p);
            return infinity(neg != o.neg, p);
        }
        if (isZero() || o.isZero())
            return zero(p);
        Bigint4dpp m = Bigint4dpp.copyOf(mant);
        m.mul(o.mant);
        long e;
        if (!addExpChecked(binaryExp, o.binaryExp, e))
        {
            bool posOverflow = o.binaryExp > 0;
            return posOverflow ? infinity(neg != o.neg, p) : zero(p);
        }
        return makeNormalized(p, m, e, neg != o.neg);
    }

    RealInf opBinary(string op, T)(auto ref const T o) const pure nothrow @safe
        if (op == "/" && is(T : const RealInf))
    {
        size_t p = clampPrec(prec > o.prec ? prec : o.prec);
        if (kind == Kind.nan || o.kind == Kind.nan)
            return nan(p);
        if (kind == Kind.infinity && o.kind == Kind.infinity)
            return nan(p);
        if (kind == Kind.infinity)
            return infinity(neg != o.neg, p);
        if (o.kind == Kind.infinity)
            return zero(p);
        if (o.isZero())
        {
            if (isZero())
                return nan(p);
            return infinity(neg != o.neg, p);
        }
        if (isZero())
            return zero(p);
        long target = cast(long) p + 4;
        long blA = cast(long) mant.bitLength();
        long blB = cast(long) o.mant.bitLength();
        long S = target - (blA - blB);
        Bigint4dpp q;
        bool remNonZero;
        if (S >= 0)
        {
            Bigint4dpp n2 = Bigint4dpp.copyOf(mant);
            n2.mul2Exp(cast(size_t) S);
            Bigint4dpp r2;
            n2.tdivQR(o.mant, q, r2);
            remNonZero = !r2.isZero();
        }
        else
        {
            Bigint4dpp d2 = Bigint4dpp.copyOf(o.mant);
            d2.mul2Exp(cast(size_t)(-S));
            Bigint4dpp r2;
            mant.tdivQR(d2, q, r2);
            remNonZero = !r2.isZero();
        }
        if (remNonZero)
            q.addUi(1);
        long e0, e1;
        if (!subExpChecked(binaryExp, o.binaryExp, e0) || !subExpChecked(e0, S, e1))
        {
            bool posOverflow = binaryExp > o.binaryExp;
            return posOverflow ? infinity(neg != o.neg, p) : zero(p);
        }
        return makeNormalized(p, q, e1, neg != o.neg);
    }

    /// Square root rounded to the current precision. Negative values yield NaN.
    RealInf sqrt() const pure nothrow @safe
    {
        if (kind == Kind.nan)
            return nan(prec);
        if (kind == Kind.infinity)
        {
            if (neg)
                return nan(prec);
            return infinity(false, prec);
        }
        if (isZero())
            return zero(prec);
        if (neg)
            return nan(prec);
        size_t target = prec + 3;
        size_t bl = mant.bitLength();
        size_t S = 2 * target - bl;
        if (S < 2) S = 2;
        // binaryExp - S must be even for an exact integer exponent.
        if (((binaryExp - cast(long) S) & 1) != 0)
            S += 1;
        Bigint4dpp shifted = Bigint4dpp.copyOf(mant);
        shifted.mul2Exp(S);
        Bigint4dpp q, rem;
        shifted.sqrtRem(q, rem);
        if (!rem.isZero())
            q.addUi(1); // sticky marker
        return makeNormalized(prec, q, (binaryExp - cast(long) S) / 2, false);
    }

    private RealInf powUnsigned(ulong e) const pure nothrow @safe
    {
        RealInf base = this;
        RealInf result = fromLong(1, prec);
        while (e != 0)
        {
            if (e & 1)
                result = result * base;
            e >>= 1;
            if (e != 0)
                base = base * base;
        }
        return result;
    }

    /// Raises this value to an integer power.
    RealInf pow(long n) const pure nothrow @safe
    {
        if (n == 0)
            return fromLong(1, prec);
        if (n < 0)
        {
            // Use the unsigned magnitude so long.min does not overflow on
            // negation (which previously recursed forever and smashed the stack).
            ulong magnitude = 0UL - cast(ulong) n;
            RealInf inv = fromLong(1, prec) / this;
            return inv.powUnsigned(magnitude);
        }
        return powUnsigned(cast(ulong) n);
    }

    // ---- elementary transcendental functions -------------------------

    /// Returns true when `a` is negligible relative to `b` at `bits` precision.
    private static bool transIsTiny(const ref RealInf a, const ref RealInf b, size_t bits) pure nothrow @safe
    {
        if (a.isZero())
            return true;
        if (a.kind != Kind.finite || b.kind != Kind.finite || b.isZero())
            return false;
        long topA = cast(long) a.mant.bitLength() - 1 + a.binaryExp;
        long topB = cast(long) b.mant.bitLength() - 1 + b.binaryExp;
        return topA < topB - cast(long) bits - 4;
    }

    /// atan(1/n) by its alternating Maclaurin series.
    private static RealInf atanReciprocal(long n, size_t wp) pure nothrow @safe
    {
        RealInf one = fromLong(1, wp);
        RealInf x = one / fromLong(n, wp);
        RealInf x2 = x * x;
        RealInf pow = x;
        RealInf sum = x;
        for (size_t k = 1; k < 1_000_000; ++k)
        {
            pow = pow * x2;
            RealInf term = pow / fromLong(cast(long)(2 * k + 1), wp);
            if (k & 1)
                term = term.negated();
            sum = sum + term;
            if (transIsTiny(term, sum, wp))
                break;
        }
        return sum;
    }

    /// ln(2) = 2 * atanh(1/3) = 2 * sum_{k>=0} (1/3)^(2k+1)/(2k+1).
    private static RealInf ln2At(size_t wp) pure nothrow @safe
    {
        RealInf one = fromLong(1, wp);
        RealInf x = one / fromLong(3, wp);
        RealInf x2 = x * x;
        RealInf pow = x;
        RealInf sum = x;
        for (size_t k = 1; k < 1_000_000; ++k)
        {
            pow = pow * x2;
            RealInf term = pow / fromLong(cast(long)(2 * k + 1), wp);
            sum = sum + term;
            if (transIsTiny(term, sum, wp))
                break;
        }
        return sum * fromLong(2, wp);
    }

    /// pi by Machin's formula: pi = 16 atan(1/5) - 4 atan(1/239).
    private static RealInf piAt(size_t wp) pure nothrow @safe
    {
        RealInf a = atanReciprocal(5, wp) * fromLong(16, wp);
        RealInf b = atanReciprocal(239, wp) * fromLong(4, wp);
        return a - b;
    }

    /// Rounds a finite RealInf to the nearest long (ties away from zero).
    private static bool roundToLong(const ref RealInf v, out long result) pure nothrow @safe
    {
        result = 0;
        if (v.kind != Kind.finite)
            return false;
        if (v.isZero())
            return true;
        bool negative = v.neg;
        RealInf a = v.absOp();
        RealInf half = fromLong(1, a.prec);
        half.binaryExp = -1;
        a = a + half;
        if (a.kind != Kind.finite)
            return false;
        long top = cast(long) a.mant.bitLength() - 1 + a.binaryExp;
        if (top > 62)
            return false;
        if (top < 0)
            return true;
        Bigint4dpp t = Bigint4dpp.copyOf(a.mant);
        if (a.binaryExp >= 0)
            t.mul2Exp(cast(size_t) a.binaryExp);
        else
            t.tdivQ2Exp(cast(size_t)(-a.binaryExp));
        ulong mag = t.toUlong();
        result = negative ? -cast(long) mag : cast(long) mag;
        return true;
    }

    /// True when this finite value is an exact integer representable in a long.
    private static bool integralLong(const ref RealInf v, out long result) pure nothrow @safe
    {
        result = 0;
        if (v.kind != Kind.finite || v.isZero())
            return v.kind == Kind.finite;
        if (v.binaryExp < 0)
        {
            size_t fracBits = cast(size_t)(-v.binaryExp);
            if (v.mant.hasLowBits(fracBits))
                return false;
        }
        long top = cast(long) v.mant.bitLength() - 1 + v.binaryExp;
        if (top > 62)
            return false;
        Bigint4dpp t = Bigint4dpp.copyOf(v.mant);
        if (v.binaryExp >= 0)
            t.mul2Exp(cast(size_t) v.binaryExp);
        else
            t.tdivQ2Exp(cast(size_t)(-v.binaryExp));
        ulong mag = t.toUlong();
        result = v.neg ? -cast(long) mag : cast(long) mag;
        return true;
    }

    /// e^x rounded to the current precision.
    RealInf exp() const pure nothrow @safe
    {
        return expInternal();
    }

    private RealInf expInternal() const pure nothrow @safe
    {
        if (kind == Kind.nan)
            return nan(prec);
        if (kind == Kind.infinity)
            return neg ? zero(prec) : infinity(false, prec);
        if (isZero())
            return fromLong(1, prec);

        size_t wp = prec + 48 + prec / 16;
        long top = cast(long) mant.bitLength() - 1 + binaryExp;
        if (top > 62)
            return neg ? zero(prec) : infinity(false, prec);
        size_t extra = top > 0 ? cast(size_t) top : 0;
        size_t cp = wp + extra + 8;

        RealInf ln2 = ln2At(cp);
        RealInf q = this / ln2;
        long kk;
        if (!roundToLong(q, kk))
            return neg ? zero(prec) : infinity(false, prec);
        if (kk > 4_000_000_000_000_000_000L)
            return infinity(false, prec);
        if (kk < -4_000_000_000_000_000_000L)
            return zero(prec);

        RealInf r = this - (RealInf.fromLong(kk, cp) * ln2);
        r.setPrecision(wp);

        RealInf sum = fromLong(1, wp);
        RealInf term = sum;
        for (size_t n = 1; n < 100_000; ++n)
        {
            term = (term * r) / fromLong(cast(long) n, wp);
            sum = sum + term;
            if (transIsTiny(term, sum, wp))
                break;
        }
        RealInf scale = fromLong(1, wp);
        scale.binaryExp = kk;
        RealInf res = sum * scale;
        res.setPrecision(prec);
        return res;
    }

    /// Natural logarithm rounded to the current precision.
    RealInf ln() const pure nothrow @safe
    {
        if (kind == Kind.nan)
            return nan(prec);
        if (kind == Kind.infinity)
            return neg ? nan(prec) : infinity(false, prec);
        if (isZero())
            return infinity(true, prec);
        if (neg)
            return nan(prec);
        if (mant.bitLength() == 1 && binaryExp == 0)
            return zero(prec);

        size_t wp = prec + 48 + prec / 16;
        long top = cast(long) mant.bitLength() - 1 + binaryExp;
        RealInf m = this;
        m.binaryExp = binaryExp - top;
        m.prec = wp;
        RealInf one = fromLong(1, wp);
        RealInf two = fromLong(2, wp);
        if ((m * m).cmp(two) > 0)
        {
            m.binaryExp -= 1;
            top += 1;
        }
        m.setPrecision(wp);

        RealInf z = (m - one) / (m + one);
        RealInf z2 = z * z;
        RealInf pow = z;
        RealInf sum = z;
        for (size_t k = 1; k < 1_000_000; ++k)
        {
            pow = pow * z2;
            RealInf term = pow / fromLong(cast(long)(2 * k + 1), wp);
            sum = sum + term;
            if (transIsTiny(term, sum, wp))
                break;
        }
        RealInf lnm = sum * two;
        if (top == 0)
        {
            lnm.setPrecision(prec);
            return lnm;
        }
        size_t cp = wp + 72;
        RealInf ln2 = ln2At(cp);
        RealInf res = RealInf.fromLong(top, cp) * ln2 + lnm;
        res.setPrecision(prec);
        return res;
    }

    /// Logarithm with base 10.
    RealInf log10() const pure nothrow @safe
    {
        if (kind == Kind.nan)
            return nan(prec);
        if (kind == Kind.infinity)
            return neg ? nan(prec) : infinity(false, prec);
        if (isZero())
            return infinity(true, prec);
        if (neg)
            return nan(prec);
        size_t wp = prec + 48 + prec / 16;
        RealInf xw = this;
        xw.prec = wp;
        RealInf lnx = xw.ln();
        RealInf ln10 = fromLong(10, wp).ln();
        RealInf res = lnx / ln10;
        res.setPrecision(prec);
        return res;
    }

    /// Logarithm with base 2.
    RealInf log2() const pure nothrow @safe
    {
        if (kind == Kind.nan)
            return nan(prec);
        if (kind == Kind.infinity)
            return neg ? nan(prec) : infinity(false, prec);
        if (isZero())
            return infinity(true, prec);
        if (neg)
            return nan(prec);
        size_t wp = prec + 48 + prec / 16;
        RealInf xw = this;
        xw.prec = wp;
        RealInf lnx = xw.ln();
        RealInf ln2 = ln2At(wp + 72);
        RealInf res = lnx / ln2;
        res.setPrecision(prec);
        return res;
    }

    /// Alias for `ln()`.
    RealInf log() const pure nothrow @safe
    {
        return ln();
    }

    /// Computes sin(x) and cos(x) at working precision `wp` with argument reduction.
    private void sincosAt(size_t wp, out RealInf s, out RealInf c) const pure nothrow @safe
    {
        if (kind == Kind.nan || kind == Kind.infinity)
        {
            s = nan(wp);
            c = nan(wp);
            return;
        }
        if (isZero())
        {
            s = zero(wp);
            c = fromLong(1, wp);
            return;
        }
        long top = cast(long) mant.bitLength() - 1 + binaryExp;
        if (top > 62)
        {
            // Argument reduction would require pi to more than 2^62 extra bits.
            s = nan(wp);
            c = nan(wp);
            return;
        }
        size_t extra = top > 0 ? cast(size_t) top : 0;
        size_t cp = wp + extra + 16;
        RealInf pi = piAt(cp);
        RealInf half = fromLong(1, cp);
        half.binaryExp = -1;
        RealInf halfPi = pi * half;
        RealInf q = this / halfPi;
        long kk;
        if (!roundToLong(q, kk))
        {
            s = nan(wp);
            c = nan(wp);
            return;
        }
        RealInf r = this - (RealInf.fromLong(kk, cp) * halfPi);
        r.setPrecision(wp);

        RealInf r2 = r * r;
        RealInf sinr = r;
        RealInf sterm = r;
        for (size_t n = 1; n < 100_000; ++n)
        {
            sterm = (sterm * r2) / fromLong(cast(long)((2 * n) * (2 * n + 1)), wp);
            sterm = sterm.negated();
            sinr = sinr + sterm;
            if (transIsTiny(sterm, sinr, wp))
                break;
        }
        RealInf cosr = fromLong(1, wp);
        RealInf cterm = cosr;
        for (size_t n = 1; n < 100_000; ++n)
        {
            cterm = (cterm * r2) / fromLong(cast(long)((2 * n - 1) * (2 * n)), wp);
            cterm = cterm.negated();
            cosr = cosr + cterm;
            if (transIsTiny(cterm, cosr, wp))
                break;
        }
        int quad = cast(int)(((kk % 4) + 4) % 4);
        if (quad == 0)
        {
            s = sinr;
            c = cosr;
        }
        else if (quad == 1)
        {
            s = cosr;
            c = sinr.negated();
        }
        else if (quad == 2)
        {
            s = sinr.negated();
            c = cosr.negated();
        }
        else
        {
            s = cosr.negated();
            c = sinr;
        }
    }

    /// Sine of an angle in radians.
    RealInf sin() const pure nothrow @safe
    {
        if (kind == Kind.nan || kind == Kind.infinity)
            return nan(prec);
        if (isZero())
            return zero(prec);
        size_t wp = prec + 48 + prec / 16;
        RealInf s, c;
        sincosAt(wp, s, c);
        s.setPrecision(prec);
        return s;
    }

    /// Cosine of an angle in radians.
    RealInf cos() const pure nothrow @safe
    {
        if (kind == Kind.nan || kind == Kind.infinity)
            return nan(prec);
        if (isZero())
            return fromLong(1, prec);
        size_t wp = prec + 48 + prec / 16;
        RealInf s, c;
        sincosAt(wp, s, c);
        c.setPrecision(prec);
        return c;
    }

    /// Tangent of an angle in radians.
    RealInf tan() const pure nothrow @safe
    {
        if (kind == Kind.nan || kind == Kind.infinity)
            return nan(prec);
        if (isZero())
            return zero(prec);
        size_t wp = prec + 48 + prec / 16;
        RealInf s, c;
        sincosAt(wp, s, c);
        RealInf res = s / c;
        res.setPrecision(prec);
        return res;
    }

    /// Arctangent in radians, result in (-pi/2, pi/2).
    RealInf atan() const pure nothrow @safe
    {
        if (kind == Kind.nan)
            return nan(prec);
        if (isZero())
            return zero(prec);
        size_t wp = prec + 48 + prec / 16;
        if (kind == Kind.infinity)
        {
            size_t cp = wp + 72;
            RealInf halfPi = piAt(cp) / fromLong(2, cp);
            if (neg)
                halfPi = halfPi.negated();
            halfPi.setPrecision(prec);
            return halfPi;
        }

        bool negative = neg;
        RealInf x = absOp();
        x.prec = wp;
        bool reciprocal = x.cmp(fromLong(1, wp)) > 0;
        if (reciprocal)
            x = fromLong(1, wp) / x;

        uint reductions = 0;
        RealInf limit = fromLong(1, wp);
        limit.binaryExp = -2; // 0.25
        while (x.cmp(limit) > 0 && reductions < 64)
        {
            RealInf one = fromLong(1, wp);
            x = x / (one + (one + x * x).sqrt());
            ++reductions;
        }
        RealInf x2 = x * x;
        RealInf pow = x;
        RealInf sum = x;
        for (size_t k = 1; k < 1_000_000; ++k)
        {
            pow = pow * x2;
            RealInf term = pow / fromLong(cast(long)(2 * k + 1), wp);
            if (k & 1)
                term = term.negated();
            sum = sum + term;
            if (transIsTiny(term, sum, wp))
                break;
        }
        if (reductions != 0)
        {
            RealInf scale = fromLong(cast(long)(1UL << reductions), wp);
            sum = sum * scale;
        }
        if (reciprocal)
        {
            size_t cp = wp + 72;
            RealInf halfPi = piAt(cp) / fromLong(2, cp);
            sum = halfPi - sum;
        }
        if (negative)
            sum = sum.negated();
        sum.setPrecision(prec);
        return sum;
    }

    /// Arcsine in radians, result in [-pi/2, pi/2]. Out-of-domain values yield NaN.
    RealInf asin() const pure nothrow @safe
    {
        if (kind == Kind.nan)
            return nan(prec);
        if (kind == Kind.infinity)
            return nan(prec);
        if (isZero())
            return zero(prec);
        size_t wp = prec + 48 + prec / 16;
        bool negative = neg;
        RealInf x = absOp();
        x.prec = wp;
        RealInf one = fromLong(1, wp);
        int c = x.cmp(one);
        if (c > 0)
            return nan(prec);
        if (c == 0)
        {
            size_t cp = wp + 72;
            RealInf halfPi = piAt(cp) / fromLong(2, cp);
            if (negative)
                halfPi = halfPi.negated();
            halfPi.setPrecision(prec);
            return halfPi;
        }
        RealInf denom = one - x * x;
        RealInf a = (x / denom.sqrt()).atan();
        if (negative)
            a = a.negated();
        a.setPrecision(prec);
        return a;
    }

    /// Arccosine in radians, result in [0, pi]. Out-of-domain values yield NaN.
    RealInf acos() const pure nothrow @safe
    {
        if (kind == Kind.nan)
            return nan(prec);
        if (kind == Kind.infinity)
            return nan(prec);
        size_t wp = prec + 48 + prec / 16;
        RealInf x = this;
        x.prec = wp;
        RealInf one = fromLong(1, wp);
        int c = x.cmp(one);
        if (c > 0 || x.cmp(one.negated()) < 0)
            return nan(prec);
        if (c == 0)
            return zero(prec); // acos(1) is exactly 0
        if (x.cmp(one.negated()) == 0)
        {
            size_t cp = wp + 72;
            RealInf p = piAt(cp);
            p.setPrecision(prec);
            return p; // acos(-1) = pi
        }
        RealInf as = x.asin();
        size_t cp = wp + 72;
        RealInf halfPi = piAt(cp) / fromLong(2, cp);
        RealInf res = halfPi - as;
        res.setPrecision(prec);
        return res;
    }

    /// Hyperbolic sine.
    RealInf sinh() const pure nothrow @safe
    {
        if (kind == Kind.nan)
            return nan(prec);
        if (kind == Kind.infinity)
            return infinity(neg, prec);
        if (isZero())
            return zero(prec);
        size_t wp = prec + 48 + prec / 16;
        RealInf x = this;
        x.prec = wp;
        RealInf ep = x.expInternal();
        RealInf em = x.negated().expInternal();
        RealInf two = fromLong(2, wp);
        RealInf res = (ep - em) / two;
        res.setPrecision(prec);
        return res;
    }

    /// Hyperbolic cosine.
    RealInf cosh() const pure nothrow @safe
    {
        if (kind == Kind.nan)
            return nan(prec);
        if (kind == Kind.infinity)
            return infinity(false, prec);
        if (isZero())
            return fromLong(1, prec);
        size_t wp = prec + 48 + prec / 16;
        RealInf x = this;
        x.prec = wp;
        RealInf ep = x.expInternal();
        RealInf em = x.negated().expInternal();
        RealInf two = fromLong(2, wp);
        RealInf res = (ep + em) / two;
        res.setPrecision(prec);
        return res;
    }

    /// Hyperbolic tangent.
    RealInf tanh() const pure nothrow @safe
    {
        if (kind == Kind.nan)
            return nan(prec);
        if (kind == Kind.infinity)
            return fromLong(neg ? -1 : 1, prec);
        if (isZero())
            return zero(prec);
        size_t wp = prec + 48 + prec / 16;
        RealInf x = this;
        x.prec = wp;
        RealInf ep = x.expInternal();
        RealInf em = x.negated().expInternal();
        RealInf res = (ep - em) / (ep + em);
        res.setPrecision(prec);
        return res;
    }

    /// Raises this value to a real power. Negative bases require an integral exponent.
    RealInf pow(RealInf y) const pure nothrow @safe
    {
        size_t p = clampPrec(prec > y.prec ? prec : y.prec);
        if (kind == Kind.nan || y.kind == Kind.nan)
            return nan(p);
        if (y.isZero())
            return fromLong(1, p);
        if (y.kind == Kind.finite && y.mant.bitLength() == 1 && y.binaryExp == 0 && !y.neg)
        {
            RealInf r = this; // y == 1
            return r;
        }
        // 1^y is exactly 1 for every y, including huge and infinite exponents.
        if (kind == Kind.finite && !neg && mant.bitLength() == 1 && binaryExp == 0)
            return fromLong(1, p);

        if (isZero())
        {
            int ys = y.sign();
            if (ys > 0)
                return zero(p);
            if (ys < 0)
                return infinity(false, p);
            return nan(p);
        }
        if (kind == Kind.infinity)
        {
            int ys = y.sign();
            if (neg)
            {
                RealInf yw = y;
                yw.prec = p;
                long yi;
                if (!integralLong(yw, yi))
                    return nan(p);
                if (yi == 0)
                    return fromLong(1, p);
                if (yi < 0)
                    return zero(p);
                return infinity((yi & 1) != 0, p);
            }
            if (ys > 0)
                return infinity(false, p);
            if (ys < 0)
                return zero(p);
            return nan(p);
        }
        if (y.kind == Kind.infinity)
        {
            // |x| > 1 => inf, |x| < 1 => 0, |x| == 1 => 1 or NaN already handled.
            RealInf one = fromLong(1, p);
            int xc = absOp().cmp(one);
            if (xc == 0)
                return fromLong(1, p);
            bool grows = (xc > 0) == !y.neg;
            return grows ? infinity(false, p) : zero(p);
        }

        if (neg)
        {
            RealInf yw = y;
            yw.prec = p;
            long yi;
            if (!integralLong(yw, yi))
                return nan(p);
            RealInf base = this;
            base.prec = p;
            RealInf res = base.pow(yi);
            res.setPrecision(p);
            return res;
        }

        long topY = cast(long) y.mant.bitLength() - 1 + y.binaryExp;
        if (topY > 62)
        {
            // x > 0 and x != 1; sign of ln(x)*y decides overflow.
            int xc = cmp(fromLong(1, p));
            bool grows = (xc > 0) == !y.neg;
            return grows ? infinity(false, p) : zero(p);
        }
        size_t extra = topY > 0 ? cast(size_t) topY : 0;
        size_t wp = p + 48 + p / 16 + extra;
        RealInf xw = this;
        xw.prec = wp;
        RealInf yw = y;
        yw.prec = wp;
        RealInf lnx = xw.ln();
        RealInf prod = yw * lnx;
        RealInf res = prod.expInternal();
        res.setPrecision(p);
        return res;
    }

    RealInf opUnary(string op)() const pure nothrow @safe
    {
        static if (op == "-")
            return negated();
        else static if (op == "+")
            return this;
        else
            static assert(false, "unsupported RealInf unary operator " ~ op);
    }

    bool opEquals(T)(auto ref const T o) const pure nothrow @safe
        if (is(T : const RealInf))
    {
        if (kind == Kind.nan || o.kind == Kind.nan)
            return false;
        return cmp(o) == 0;
    }

    int opCmp(T)(auto ref const T o) const pure nothrow @safe
        if (is(T : const RealInf))
    {
        return cmp(o);
    }

    RealInf opBinaryRight(string op, T)(auto ref const T lhs) const pure nothrow @safe
        if ((op == "+" || op == "-" || op == "*" || op == "/") && (is(T == long) || is(T == int) || is(T == ulong) || is(T == uint)))
    {
        static if (is(T == ulong) || is(T == uint))
            RealInf a = fromUlong(cast(ulong) lhs, prec);
        else
            RealInf a = fromLong(cast(long) lhs, prec);
        return a.opBinary!op(this);
    }

    // ---- formatting --------------------------------------------------

    /// True when |this| >= 10^p; used to pin down the decimal exponent.
    private bool magnitudeGePow10(long p) const pure nothrow @safe
    {
        Bigint4dpp lhs = Bigint4dpp.copyOf(mant);
        Bigint4dpp rhs;
        if (p >= 0)
        {
            rhs = pow10s(cast(ulong) p);
        }
        else
        {
            Bigint4dpp p10 = pow10s(cast(ulong)(-p));
            lhs.mul(p10);
            rhs = Bigint4dpp(1);
        }
        if (binaryExp >= 0)
            lhs.mul2Exp(cast(size_t) binaryExp);
        else
            rhs.mul2Exp(cast(size_t)(-binaryExp));
        return lhs.cmp(rhs) >= 0;
    }

    private static Bigint4dpp pow10s(ulong k) pure nothrow @safe
    {
        Bigint4dpp p = Bigint4dpp(10);
        p.powUi(k);
        return p;
    }

    /// Scientific decimal notation with `sigDigits` significant digits.
    string toDecimalString(size_t sigDigits = 20) const pure @safe
    {
        if (isNaN())
            return "nan";
        if (kind == Kind.infinity)
            return neg ? "-inf" : "inf";
        if (isZero())
            return "0";
        if (sigDigits < 1)
            sigDigits = 1;
        if (sigDigits > cast(size_t) POW10_LIMIT)
            throw new RealInfException("RealInf: requested significant digits out of range");
        if (binaryExp > 17_000_000 || binaryExp < -17_000_000)
            throw new RealInfException("RealInf: decimal conversion range too large");

        // Decimal exponent estimate: floor(log10(2^topBit)) is either the
        // true floor(log10(|x|)) or one below it, because the mantissa lies
        // in [1, 2). Correct the boundary case exactly (e.g. 15.5 has
        // topBit 3 and an initial k of 0, but must use k = 1).
        long topBit = cast(long) mant.bitLength() - 1 + binaryExp;
        double approx = cast(double) topBit * 0.30102999566398119521;
        long k = cast(long) (approx >= 0 ? cast(long) approx : cast(long) approx - 1);
        const cand = k + 1;
        if (cand >= -POW10_LIMIT && cand <= POW10_LIMIT &&
            binaryExp >= -16_000_000 && binaryExp <= 16_000_000 &&
            magnitudeGePow10(cand))
            ++k;

        if (k > cast(long) POW10_LIMIT + cast(long) sigDigits ||
            k < -cast(long) POW10_LIMIT - cast(long) sigDigits)
            throw new RealInfException("RealInf: decimal conversion range too large");
        long scale = cast(long) sigDigits - 1 - k;
        Bigint4dpp num = Bigint4dpp.copyOf(mant);
        Bigint4dpp den = Bigint4dpp(1);
        long e2 = binaryExp + scale;
        if (scale >= 0)
        {
            if (scale > POW10_LIMIT)
                throw new RealInfException("RealInf: decimal conversion range too large");
            Bigint4dpp p5 = pow5(cast(ulong) scale);
            num.mul(p5);
        }
        else
        {
            if (-scale > POW10_LIMIT)
                throw new RealInfException("RealInf: decimal conversion range too large");
            den = pow5(cast(ulong)(-scale));
        }
        if (e2 >= 0)
        {
            if (e2 > 16_000_000)
                throw new RealInfException("RealInf: decimal conversion range too large");
            num.mul2Exp(cast(size_t) e2);
        }
        else
        {
            if (-e2 > 16_000_000)
                throw new RealInfException("RealInf: decimal conversion range too large");
            den.mul2Exp(cast(size_t)(-e2));
        }
        Bigint4dpp q, r;
        num.tdivQR(den, q, r);
        Bigint4dpp r2 = Bigint4dpp.copyOf(r);
        r2.mulUi(2);
        int rc = r2.cmp(den);
        if (rc > 0 || (rc == 0 && q.testBit(0)))
            q.addUi(1);

        string ds = q.toString(10);
        // Normalize ds to exactly sigDigits digits.
        if (ds.length > sigDigits)
        {
            // Rounding overflowed (e.g. 999 -> 1000); keep the leading digits.
            k += cast(long)(ds.length - sigDigits);
            ds = ds[0 .. sigDigits];
        }
        else if (ds.length < sigDigits)
        {
            k -= cast(long)(sigDigits - ds.length);
            char[] padded = new char[sigDigits];
            padded[0 .. ds.length] = ds[];
            padded[ds.length .. $] = '0';
            ds = padded.idup;
        }
        char[] outb;
        if (neg)
            outb ~= '-';
        outb ~= ds[0];
        if (sigDigits > 1)
        {
            outb ~= '.';
            outb ~= ds[1 .. $];
        }
        outb ~= 'e';
        if (k >= 0)
            outb ~= '+';
        outb ~= longToStr(k);
        return outb.idup;
    }

    string toString() const pure @safe
    {
        return toDecimalString(20);
    }

    /// Nearest IEEE-754 double approximation.
    double toDouble() const @trusted
    {
        if (isNaN())
        {
            double z = double.nan;
            return z;
        }
        if (kind == Kind.infinity)
        {
            double z = double.infinity;
            return neg ? -z : z;
        }
        if (isZero())
            return 0.0;
        string s = toDecimalString(17);
        char[] z = new char[s.length + 1];
        z[0 .. s.length] = s[];
        z[s.length] = '\0';
        return strtod(z.ptr, null);
    }

    float toFloat() const @trusted
    {
        return cast(float) toDouble();
    }
}

/// e^x (free-function form so `x.binaryExp()` and `binaryExp(x)` both work via UFCS).
RealInf exp(RealInf x) pure nothrow @safe
{
    return x.expInternal();
}
