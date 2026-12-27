/**
 * Bigint4dpp -- a header-only, GMP-style arbitrary precision integer library
 * for D++, distributed under the Boost Software License 1.0.
 *
 * The implementation stores a sign and a little-endian array of 32-bit limbs.
 * It is intentionally self contained (only core.stdc.string.memcpy is
 * imported), so this single module can be copied into a project like a C
 * header-only library.
 *
 * It also provides `BigintX!(Bits, Signed)`, a fixed-width integer template
 * covering 1 through 65536 bits with Zig-like wrapping semantics, built on the
 * same arbitrary precision core.
 */
module std.bigint4dpp;

import core.stdc.string : memcpy;

/***************************************************************
 * Exceptions and small helpers
 ***************************************************************/

/// Thrown for invalid numeric strings or invalid divisors.
class BigintException : Exception
{
    this(string msg, string file = __FILE__, size_t line = __LINE__) pure nothrow @safe
    {
        super(msg, file, line);
    }
}

private enum uint BASE = 1u << 31; // unused; base is 2^32

private uint limbClz(uint x) pure nothrow @nogc @safe
{
    // x is nonzero here; portable count of leading zero bits in a 32-bit limb
    uint n = 0;
    if ((x & 0xFFFF0000u) == 0) { n += 16; x <<= 16; }
    if ((x & 0xFF000000u) == 0) { n += 8; x <<= 8; }
    if ((x & 0xF0000000u) == 0) { n += 4; x <<= 4; }
    if ((x & 0xC0000000u) == 0) { n += 2; x <<= 2; }
    if ((x & 0x80000000u) == 0) { n += 1; }
    return n;
}

private uint bsrLocal(uint x) pure nothrow @nogc @safe
{
    return 31 - limbClz(x);
}

private uint popcnt32(uint v) pure nothrow @nogc @safe
{
    v = v - ((v >> 1) & 0x55555555u);
    v = (v & 0x33333333u) + ((v >> 2) & 0x33333333u);
    return (((v + (v >> 4)) & 0x0F0F0F0Fu) * 0x01010101u) >> 24;
}

private char digitChar(uint v) pure nothrow @safe
{
    if (v < 10) return cast(char)('0' + v);
    if (v < 36) return cast(char)('a' + (v - 10));
    return cast(char)('A' + (v - 36));
}

private int digitValue(char c) pure nothrow @safe
{
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'z') return c - 'a' + 10;
    if (c >= 'A' && c <= 'Z') return c - 'A' + 36;
    return -1;
}

private bool isBuiltinInt(T)()
{
    enum bool r = is(T == bool) || is(T == byte) || is(T == ubyte) ||
        is(T == short) || is(T == ushort) || is(T == int) || is(T == uint) ||
        is(T == long) || is(T == ulong) || is(T == char) || is(T == wchar) ||
        is(T == dchar);
    return r;
}

/***************************************************************
 * Bigint4dpp: arbitrary precision signed integer (GMP `mpz_t` style)
 ***************************************************************/

struct Bigint4dpp
{
private:
    uint[] d;       /// little-endian magnitude limbs (base 2^32), canonical
    bool neg;       /// sign, false when d is empty

    void normalize() pure nothrow @safe
    {
        size_t n = d.length;
        while (n > 0 && d[n - 1] == 0)
            --n;
        if (n == 0)
        {
            d = null;
            neg = false;
        }
        else if (n != d.length)
        {
            d = d[0 .. n];
        }
    }

    void take(uint[] raw, bool negative) pure nothrow @safe
    {
        size_t n = raw.length;
        while (n > 0 && raw[n - 1] == 0)
            --n;
        if (n == 0)
        {
            d = null;
            neg = false;
        }
        else
        {
            d = raw[0 .. n];
            neg = negative;
        }
    }

    static int cmpArr(const(uint)[] a, const(uint)[] b) pure nothrow @safe
    {
        if (a.length != b.length)
            return a.length < b.length ? -1 : 1;
        for (size_t i = a.length; i-- > 0;)
        {
            if (a[i] != b[i])
                return a[i] < b[i] ? -1 : 1;
        }
        return 0;
    }

    // Strip redundant high zero limbs.  Internal limb arrays can acquire a
    // zero carry limb (and Karatsuba's (a0+a1) can grow by one limb), so the
    // length must describe the actual magnitude before doing offset math.
    static const(uint)[] trimView(const(uint)[] a) pure nothrow @safe
    {
        size_t n = a.length;
        while (n > 0 && a[n - 1] == 0)
            --n;
        return n == a.length ? a : a[0 .. n];
    }

    static uint[] trimOwned(uint[] a) pure nothrow @safe
    {
        size_t n = a.length;
        while (n > 0 && a[n - 1] == 0)
            --n;
        return n == a.length ? a : a[0 .. n];
    }

    static uint[] addArr(const(uint)[] a, const(uint)[] b) pure nothrow @safe
    {
        size_t n = a.length > b.length ? a.length : b.length;
        auto r = new uint[n + 1];
        ulong carry = 0;
        foreach (i; 0 .. n)
        {
            ulong s = carry;
            if (i < a.length) s += a[i];
            if (i < b.length) s += b[i];
            r[i] = cast(uint) s;
            carry = s >> 32;
        }
        r[n] = cast(uint) carry;
        return trimOwned(r);
    }

    // requires |a| >= |b|
    static uint[] subArr(const(uint)[] a, const(uint)[] b) pure nothrow @safe
    {
        auto r = new uint[a.length];
        ulong borrow = 0;
        foreach (i; 0 .. a.length)
        {
            ulong ai = a[i];
            ulong bi = (i < b.length ? b[i] : 0) + borrow;
            if (ai >= bi)
            {
                r[i] = cast(uint)(ai - bi);
                borrow = 0;
            }
            else
            {
                r[i] = cast(uint)((1UL << 32) + ai - bi);
                borrow = 1;
            }
        }
        return trimOwned(r);
    }

    private enum size_t KARATSUBA_THRESHOLD = 32;

    static uint[] mulArrSchoolbook(const(uint)[] a, const(uint)[] b) pure nothrow @safe
    {
        if (a.length == 0 || b.length == 0)
            return null;
        auto r = new uint[a.length + b.length];
        foreach (i; 0 .. a.length)
        {
            ulong ai = a[i];
            if (ai == 0)
                continue;
            ulong carry = 0;
            foreach (j; 0 .. b.length)
            {
                ulong cur = ai * b[j] + r[i + j] + carry;
                r[i + j] = cast(uint) cur;
                carry = cur >> 32;
            }
            size_t k = i + b.length;
            while (carry != 0 && k < r.length)
            {
                ulong cur = cast(ulong) r[k] + carry;
                r[k] = cast(uint) cur;
                carry = cur >> 32;
                ++k;
            }
        }
        return trimOwned(r);
    }

    static void addInto(uint[] dst, size_t offset, const(uint)[] src) pure nothrow @safe
    {
        if (src.length == 0)
            return;
        assert(offset <= dst.length && src.length <= dst.length - offset,
            "mulArr: Karatsuba result exceeds destination");
        ulong carry = 0;
        size_t i = 0;
        for (; i < src.length; ++i)
        {
            ulong s = cast(ulong) dst[offset + i] + src[i] + carry;
            dst[offset + i] = cast(uint) s;
            carry = s >> 32;
        }
        while (carry != 0 && offset + i < dst.length)
        {
            ulong s = cast(ulong) dst[offset + i] + carry;
            dst[offset + i] = cast(uint) s;
            carry = s >> 32;
            ++i;
        }
    }

    static uint[] mulArr(const(uint)[] a, const(uint)[] b) pure nothrow @safe
    {
        const(uint)[] aa = trimView(a);
        const(uint)[] bb = trimView(b);
        if (aa.length == 0 || bb.length == 0)
            return null;
        if (aa.length < KARATSUBA_THRESHOLD || bb.length < KARATSUBA_THRESHOLD)
            return mulArrSchoolbook(aa, bb);

        const size_t maxLen = aa.length > bb.length ? aa.length : bb.length;
        const size_t m = maxLen / 2;
        if (m == 0)
            return mulArrSchoolbook(aa, bb);

        const(uint)[] a0 = aa[0 .. (m < aa.length ? m : aa.length)];
        const(uint)[] a1 = aa.length > m ? aa[m .. $] : null;
        const(uint)[] b0 = bb[0 .. (m < bb.length ? m : bb.length)];
        const(uint)[] b1 = bb.length > m ? bb[m .. $] : null;

        auto z0 = mulArr(a0, b0);
        auto z2 = mulArr(a1, b1);
        auto sa = addArr(a0, a1);
        auto sb = addArr(b0, b1);
        auto z1 = mulArr(sa, sb);
        z1 = subArr(z1, z0);
        z1 = subArr(z1, z2);

        auto r = new uint[aa.length + bb.length];
        addInto(r, 0, z0);
        addInto(r, m, z1);
        addInto(r, 2 * m, z2);
        return trimOwned(r);
    }

    void mulSmallAdd(uint m, uint add) pure nothrow @safe
    {
        ulong carry = add;
        foreach (i; 0 .. d.length)
        {
            ulong cur = cast(ulong) d[i] * m + carry;
            d[i] = cast(uint) cur;
            carry = cur >> 32;
        }
        while (carry != 0)
        {
            d ~= cast(uint) carry;
            carry >>= 32;
        }
    }

    uint divSmall(uint divisor) pure nothrow @safe
    {
        ulong rem = 0;
        for (size_t i = d.length; i-- > 0;)
        {
            ulong cur = (rem << 32) | d[i];
            d[i] = cast(uint)(cur / divisor);
            rem = cur % divisor;
        }
        normalize();
        return cast(uint) rem;
    }

    void setUlongMagnitude(ulong v) pure nothrow @safe
    {
        if (v == 0)
        {
            d = null;
            neg = false;
            return;
        }
        auto t = new uint[2];
        t[0] = cast(uint) v;
        t[1] = cast(uint)(v >> 32);
        take(t, false);
    }

    static void divModAbs(const(uint)[] a, const(uint)[] b,
        out uint[] quotient, out uint[] remainder) pure nothrow @safe
    {
        assert(b.length > 0, "division by zero");
        if (cmpArr(a, b) < 0)
        {
            quotient = null;
            remainder = a.length ? a.dup : null;
            return;
        }
        if (b.length == 1)
        {
            auto q = new uint[a.length];
            ulong rem = 0;
            for (size_t i = a.length; i-- > 0;)
            {
                ulong cur = (rem << 32) | a[i];
                q[i] = cast(uint)(cur / b[0]);
                rem = cur % b[0];
            }
            quotient = q;
            remainder = rem == 0 ? null : [cast(uint) rem];
            return;
        }

        size_t n = b.length;
        size_t m = a.length - n;
        int shift = cast(int) limbClz(b[n - 1]);
        auto v = new uint[n];
        if (shift != 0)
        {
            foreach (i; 1 .. n)
                v[i] = (b[i] << shift) | (b[i - 1] >> (32 - shift));
            v[0] = b[0] << shift;
        }
        else
        {
            v[] = b[];
        }
        auto u = new uint[a.length + 1];
        if (shift != 0)
        {
            u[m + n] = a[m + n - 1] >> (32 - shift);
            for (size_t i = a.length - 1; i > 0; --i)
                u[i] = (a[i] << shift) | (a[i - 1] >> (32 - shift));
            u[0] = a[0] << shift;
        }
        else
        {
            u[0 .. a.length] = a[];
            u[a.length] = 0;
        }

        auto q = new uint[m + 1];
        for (size_t jj = m + 1; jj-- > 0;)
        {
            ulong numerator = (cast(ulong) u[jj + n] << 32) | u[jj + n - 1];
            ulong qhat = numerator / v[n - 1];
            ulong rhat = numerator % v[n - 1];
            if (qhat >= (1UL << 32))
            {
                qhat = (1UL << 32) - 1;
                rhat = numerator - qhat * v[n - 1];
            }
            while (rhat < (1UL << 32) &&
                qhat * v[n - 2] > ((rhat << 32) + u[jj + n - 2]))
            {
                --qhat;
                rhat += v[n - 1];
            }

            // Multiply v by qhat and subtract it from u[jj .. jj+n].
            ulong carry = 0;
            ulong borrow = 0;
            foreach (i; 0 .. n)
            {
                ulong p = qhat * v[i] + carry;
                carry = p >> 32;
                ulong sub = (p & 0xFFFF_FFFFUL) + borrow;
                ulong ui = u[jj + i];
                if (ui < sub)
                {
                    u[jj + i] = cast(uint)((1UL << 32) + ui - sub);
                    borrow = 1;
                }
                else
                {
                    u[jj + i] = cast(uint)(ui - sub);
                    borrow = 0;
                }
            }
            ulong topSub = carry + borrow;
            ulong top = u[jj + n];
            bool negative = top < topSub;
            if (negative)
                u[jj + n] = cast(uint)((1UL << 32) + top - topSub);
            else
                u[jj + n] = cast(uint)(top - topSub);
            q[jj] = cast(uint) qhat;
            if (negative)
            {
                --q[jj];
                ulong addCarry = 0;
                foreach (i; 0 .. n)
                {
                    ulong sum = cast(ulong) u[jj + i] + v[i] + addCarry;
                    u[jj + i] = cast(uint) sum;
                    addCarry = sum >> 32;
                }
                u[jj + n] = cast(uint)(cast(ulong) u[jj + n] + addCarry);
            }
        }

        auto rem = new uint[n + 1];
        rem[] = u[0 .. n + 1];
        if (shift != 0)
        {
            foreach (i; 0 .. n + 1)
            {
                uint hi = (i + 1 <= n) ? (u[i + 1] << (32 - shift)) : 0;
                rem[i] = (u[i] >> shift) | hi;
            }
        }
        quotient = q;
        remainder = rem;
    }

    static uint[] twos(const ref Bigint4dpp x, size_t n) pure nothrow @safe
    {
        auto w = new uint[n];
        if (!x.neg)
        {
            size_t lim = x.d.length < n ? x.d.length : n;
            w[0 .. lim] = x.d[0 .. lim];
            return w;
        }
        foreach (i; 0 .. n)
            w[i] = ~(i < x.d.length ? x.d[i] : 0u);
        ulong carry = 1;
        foreach (i; 0 .. n)
        {
            ulong s = cast(ulong) w[i] + carry;
            w[i] = cast(uint) s;
            carry = s >> 32;
            if (carry == 0)
                break;
        }
        return w;
    }

    static void fromTwos(uint[] w, ref Bigint4dpp result) pure nothrow @safe
    {
        bool negative = (w.length > 0) && ((w[w.length - 1] >> 31) != 0);
        if (!negative)
        {
            result.take(w, false);
            return;
        }
        // magnitude of a negative two's complement number: ~w + 1
        foreach (i; 0 .. w.length)
            w[i] = ~w[i];
        ulong carry = 1;
        foreach (i; 0 .. w.length)
        {
            ulong s = cast(ulong) w[i] + carry;
            w[i] = cast(uint) s;
            carry = s >> 32;
            if (carry == 0)
                break;
        }
        result.take(w, true);
    }

public:
    /// Constructs zero.
    this(long v) pure nothrow @safe
    {
        if (v == 0)
            return;
        bool negative = v < 0;
        ulong mag = negative ? (cast(ulong)(-(v + 1)) + 1) : cast(ulong) v;
        setUlongMagnitude(mag);
        neg = negative;
    }

    /// Constructs from a decimal (or explicit radix) string.
    this(const(char)[] s, int radix = 10) pure @safe
    {
        setStr(s, radix);
    }

    /// Deep value copy (the type has value semantics).
    this(ref return scope const Bigint4dpp other) pure nothrow @safe
    {
        if (other.d.length)
            d = other.d.dup;
        neg = other.neg;
    }

    ref Bigint4dpp opAssign(const ref Bigint4dpp rhs) return pure nothrow @safe
    {
        d = rhs.d.length ? rhs.d.dup : null;
        neg = rhs.neg;
        return this;
    }

    ref Bigint4dpp opAssign(Bigint4dpp rhs) return pure nothrow @safe
    {
        swap(rhs);
        return this;
    }

    ref Bigint4dpp opAssign(long v) return pure nothrow @safe
    {
        Bigint4dpp t = Bigint4dpp(v);
        return this.opAssign(t);
    }

    static Bigint4dpp zero() pure nothrow @safe
    {
        Bigint4dpp r;
        return r;
    }

    /// Makes a mutable deep copy of a const Bigint4dpp.
    static Bigint4dpp copyOf(const ref Bigint4dpp x) pure nothrow @safe
    {
        Bigint4dpp r;
        if (x.d.length)
            r.d = x.d.dup;
        r.neg = x.neg;
        return r;
    }

    static Bigint4dpp fromLong(long v) pure nothrow @safe
    {
        return Bigint4dpp(v);
    }

    static Bigint4dpp fromUlong(ulong v) pure nothrow @safe
    {
        Bigint4dpp r;
        r.setUlongMagnitude(v);
        return r;
    }

    static Bigint4dpp fromString(const(char)[] s, int radix = 10) pure @safe
    {
        Bigint4dpp r;
        r.setStr(s, radix);
        return r;
    }

    int sign() const pure nothrow @safe
    {
        if (d.length == 0) return 0;
        return neg ? -1 : 1;
    }

    alias sgn = sign;

    bool isZero() const pure nothrow @safe
    {
        return d.length == 0;
    }

    bool isNegative() const pure nothrow @safe
    {
        return neg;
    }

    /// Clears the value to zero (GMP `mpz_clear` equivalent for a value type).
    void clear() pure nothrow @safe
    {
        d = null;
        neg = false;
    }

    void setZero() pure nothrow @safe
    {
        clear();
    }

    void swap(ref Bigint4dpp other) pure nothrow @safe
    {
        auto td = d;
        d = other.d;
        other.d = td;
        bool tn = neg;
        neg = other.neg;
        other.neg = tn;
    }

    void set(const ref Bigint4dpp op) pure nothrow @safe
    {
        this = copyOf(op);
    }

    void setUi(ulong v) pure nothrow @safe
    {
        d = null;
        neg = false;
        setUlongMagnitude(v);
    }

    void setSi(long v) pure nothrow @safe
    {
        this = Bigint4dpp(v);
    }

    /// GMP-compatible string parser. Throws BigintException on bad input.
    void setStr(const(char)[] str, int radix = 10) pure @safe
    {
        clear();
        size_t i = 0;
        while (i < str.length && (str[i] == ' ' || str[i] == '\t' || str[i] == '\n' || str[i] == '\r'))
            ++i;
        bool negative = false;
        if (i < str.length && (str[i] == '+' || str[i] == '-'))
        {
            negative = str[i] == '-';
            ++i;
        }
        int base = radix;
        if (base == 0)
        {
            if (i + 1 < str.length && str[i] == '0' && (str[i + 1] == 'x' || str[i + 1] == 'X'))
            {
                base = 16;
                i += 2;
            }
            else if (i + 1 < str.length && str[i] == '0' && (str[i + 1] == 'b' || str[i + 1] == 'B'))
            {
                base = 2;
                i += 2;
            }
            else if (i < str.length && str[i] == '0')
            {
                base = 8;
            }
            else
            {
                base = 10;
            }
        }
        else if (base == 16 && i + 1 < str.length && str[i] == '0' && (str[i + 1] == 'x' || str[i + 1] == 'X'))
        {
            i += 2;
        }
        else if (base == 2 && i + 1 < str.length && str[i] == '0' && (str[i + 1] == 'b' || str[i + 1] == 'B'))
        {
            i += 2;
        }
        if (base < 2 || base > 62)
            throw new BigintException("Bigint4dpp: radix must be 0 or 2..62");
        bool any = false;
        for (; i < str.length; ++i)
        {
            char c = str[i];
            if (c == '_')
                continue;
            if (c == ' ' || c == '\t' || c == '\n' || c == '\r')
            {
                // allow trailing whitespace only
                size_t k = i + 1;
                while (k < str.length && (str[k] == ' ' || str[k] == '\t' || str[k] == '\n' || str[k] == '\r'))
                    ++k;
                if (k != str.length)
                    throw new BigintException("Bigint4dpp: invalid character in string");
                break;
            }
            int dv = digitValue(c);
            if (dv < 0 || dv >= base)
                throw new BigintException("Bigint4dpp: invalid digit for radix");
            mulSmallAdd(cast(uint) base, cast(uint) dv);
            any = true;
        }
        if (!any)
            throw new BigintException("Bigint4dpp: no digits in string");
        normalize();
        if (neg && d.length == 0)
            neg = false;
        else if (negative && d.length != 0)
            neg = true;
    }

    bool trySetStr(const(char)[] str, int radix = 10) pure nothrow @safe
    {
        try
        {
            setStr(str, radix);
            return true;
        }
        catch (Exception)
        {
            clear();
            return false;
        }
    }

    /// Converts to a string in the given radix (2..62, default 10).
    string toString(int radix = 10) const pure @safe
    {
        if (radix < 2 || radix > 62)
            throw new BigintException("Bigint4dpp: radix must be 2..62");
        if (d.length == 0)
            return "0";

        // Power-of-two radices: extract digit groups directly from limbs.
        int bpd = 0;
        if (radix == 2) bpd = 1;
        else if (radix == 4) bpd = 2;
        else if (radix == 8) bpd = 3;
        else if (radix == 16) bpd = 4;
        else if (radix == 32) bpd = 5;
        if (bpd != 0)
        {
            size_t totalBits = bitLength();
            size_t nDigits = (totalBits + cast(size_t)(bpd - 1)) / cast(size_t) bpd;
            char[] outb = new char[nDigits + (neg ? 1 : 0)];
            size_t outPos = 0;
            if (neg)
                outb[outPos++] = '-';
            uint mask = (1u << bpd) - 1;
            for (size_t idx = nDigits; idx-- > 0;)
            {
                size_t bitPos = idx * cast(size_t) bpd;
                size_t li = bitPos >> 5;
                uint shift = cast(uint)(bitPos & 31);
                uint v = li < d.length ? (d[li] >> shift) : 0;
                if (shift + cast(uint) bpd > 32 && li + 1 < d.length)
                    v |= d[li + 1] << (32 - shift);
                outb[outPos++] = digitChar((v & mask));
            }
            return outb.idup;
        }

        // General radix: divide by the largest radix^k that fits in uint so
        // each pass emits a whole chunk of digits instead of a single digit.
        uint chunkDiv = 1;
        size_t chunkDigits = 0;
        while (chunkDiv <= uint.max / cast(uint) radix)
        {
            chunkDiv *= cast(uint) radix;
            ++chunkDigits;
        }
        auto tmp = d.dup;
        char[] buf;
        while (tmp.length > 0)
        {
            ulong rem = 0;
            for (size_t i = tmp.length; i-- > 0;)
            {
                ulong cur = (rem << 32) | tmp[i];
                tmp[i] = cast(uint)(cur / chunkDiv);
                rem = cur % chunkDiv;
            }
            while (tmp.length > 0 && tmp[tmp.length - 1] == 0)
                --tmp.length;
            if (tmp.length == 0)
            {
                // Most significant chunk: no leading zero digits.
                do
                {
                    buf ~= digitChar(cast(uint)(rem % cast(ulong) radix));
                    rem /= cast(ulong) radix;
                } while (rem != 0);
            }
            else
            {
                foreach (_; 0 .. chunkDigits)
                {
                    buf ~= digitChar(cast(uint)(rem % cast(ulong) radix));
                    rem /= cast(ulong) radix;
                }
            }
        }
        if (neg)
            buf ~= '-';
        char[] outb = new char[buf.length];
        foreach (i; 0 .. buf.length)
            outb[i] = buf[buf.length - 1 - i];
        return outb.idup;
    }

    string toDecimal() const pure @safe
    {
        return toString(10);
    }

    /// Number of significant bits in the magnitude (0 for zero).
    size_t bitLength() const pure nothrow @safe
    {
        if (d.length == 0)
            return 0;
        return (d.length - 1) * 32 + (cast(size_t) bsrLocal(d[d.length - 1]) + 1);
    }

    alias sizeInBits = bitLength;

    /// GMP-style `mpz_sizeinbase` for radix 2..62.
    size_t sizeInBase(int base) const pure @safe
    {
        if (base < 2 || base > 62)
            return 0;
        if (d.length == 0)
            return 1;
        if (base == 2)
            return bitLength() + (neg ? 1 : 0);
        return toString(base).length - (neg ? 1 : 0);
    }

    bool testBit(size_t bit) const pure nothrow @safe
    {
        size_t li = bit >> 5;
        if (!neg)
        {
            if (li >= d.length)
                return false;
            return ((d[li] >> (bit & 31)) & 1) != 0;
        }
        // GMP uses infinite two's complement: -m == ~(m - 1).
        if (li >= d.length)
            return true;
        bool borrow = true;
        foreach (j; 0 .. li)
        {
            if (d[j] != 0)
            {
                borrow = false;
                break;
            }
        }
        uint limb = d[li];
        if (borrow)
            limb -= 1;
        return ((limb >> (bit & 31)) & 1) == 0;
    }

    private void ensureLimbs(size_t n) pure nothrow @safe
    {
        if (d.length < n)
            d.length = n;
    }

    void setBit(size_t bit) pure nothrow @safe
    {
        if (neg)
        {
            // Setting a bit of a negative value in infinite two's complement.
            Bigint4dpp mask = Bigint4dpp(1);
            mask.mul2Exp(bit);
            bitIor(mask);
            return;
        }
        ensureLimbs((bit >> 5) + 1);
        d[bit >> 5] |= (1u << (bit & 31));
    }

    void clrBit(size_t bit) pure nothrow @safe
    {
        if (neg)
        {
            // Clearing a bit of a negative value must clear the two's
            // complement bit, not the magnitude bit.
            Bigint4dpp mask = Bigint4dpp(1);
            mask.mul2Exp(bit);
            mask.bitCom();
            bitAnd(mask);
            return;
        }
        size_t li = bit >> 5;
        if (li < d.length)
        {
            d[li] &= ~(1u << (bit & 31));
            normalize();
        }
    }

    void combit(size_t bit) pure nothrow @safe
    {
        if (testBit(bit))
            clrBit(bit);
        else
            setBit(bit);
    }

    size_t popcount() const pure nothrow @safe
    {
        if (neg)
            return size_t.max; // GMP: mpz_popcount returns ULONG_MAX for negatives
        size_t c = 0;
        foreach (v; d)
            c += popcnt32(v);
        return c;
    }

    // ---- sign / magnitude helpers ------------------------------------

    Bigint4dpp absOp() const pure nothrow @safe
    {
        Bigint4dpp r = copyOf(this);
        r.neg = false;
        return r;
    }

    void negate() pure nothrow @safe
    {
        if (d.length)
            neg = !neg;
    }

    void absInPlace() pure nothrow @safe
    {
        neg = false;
    }

    int cmpAbs(const ref Bigint4dpp other) const pure nothrow @safe
    {
        return cmpArr(d, other.d);
    }

    int cmp(const ref Bigint4dpp other) const pure nothrow @safe
    {
        if (neg != other.neg)
            return neg ? -1 : 1;
        int c = cmpArr(d, other.d);
        return neg ? -c : c;
    }

    int cmpAbsUi(ulong v) const pure nothrow @safe
    {
        Bigint4dpp t;
        t.setUlongMagnitude(v);
        return cmpArr(d, t.d);
    }

    int cmpUi(ulong v) const pure nothrow @safe
    {
        if (neg)
            return -1;
        return cmpAbsUi(v);
    }

    int cmpSi(long v) const pure nothrow @safe
    {
        Bigint4dpp t = Bigint4dpp(v);
        return cmp(t);
    }

    // ---- arithmetic --------------------------------------------------

    private void addSigned(const ref Bigint4dpp other, bool subtract) pure nothrow @safe
    {
        bool bneg = other.neg;
        if (subtract && other.d.length != 0)
            bneg = !bneg;
        if (d.length == 0)
        {
            take(other.d.length ? other.d.dup : null, bneg);
            return;
        }
        if (other.d.length == 0)
            return;
        if (neg == bneg)
        {
            auto r = addArr(d, other.d);
            take(r, neg);
        }
        else
        {
            int c = cmpArr(d, other.d);
            if (c == 0)
            {
                clear();
            }
            else if (c > 0)
            {
                auto r = subArr(d, other.d);
                take(r, neg);
            }
            else
            {
                auto r = subArr(other.d, d);
                take(r, bneg);
            }
        }
    }

    void add(const ref Bigint4dpp other) pure nothrow @safe
    {
        addSigned(other, false);
    }

    void sub(const ref Bigint4dpp other) pure nothrow @safe
    {
        addSigned(other, true);
    }

    void mul(const ref Bigint4dpp other) pure nothrow @safe
    {
        if (d.length == 0 || other.d.length == 0)
        {
            clear();
            return;
        }
        bool sign = neg != other.neg;
        auto r = mulArr(d, other.d);
        take(r, sign);
    }

    void addUi(ulong v) pure nothrow @safe
    {
        Bigint4dpp t = Bigint4dpp.fromUlong(v);
        add(t);
    }

    void subUi(ulong v) pure nothrow @safe
    {
        Bigint4dpp t = Bigint4dpp.fromUlong(v);
        sub(t);
    }

    void mulUi(ulong v) pure nothrow @safe
    {
        Bigint4dpp t = Bigint4dpp.fromUlong(v);
        mul(t);
    }

    void addSi(long v) pure nothrow @safe
    {
        Bigint4dpp t = Bigint4dpp(v);
        add(t);
    }

    void subSi(long v) pure nothrow @safe
    {
        Bigint4dpp t = Bigint4dpp(v);
        sub(t);
    }

    void mulSi(long v) pure nothrow @safe
    {
        Bigint4dpp t = Bigint4dpp(v);
        mul(t);
    }

    void addmul(const ref Bigint4dpp a, const ref Bigint4dpp b) pure nothrow @safe
    {
        Bigint4dpp t = copyOf(a);
        t.mul(b);
        add(t);
    }

    void submul(const ref Bigint4dpp a, const ref Bigint4dpp b) pure nothrow @safe
    {
        Bigint4dpp t = copyOf(a);
        t.mul(b);
        sub(t);
    }

    /// Truncating division (round toward zero), GMP `mpz_tdiv_*`.
    void tdivQR(const ref Bigint4dpp divisor, out Bigint4dpp quotient,
        out Bigint4dpp remainder) const pure nothrow @safe
    {
        assert(divisor.d.length != 0, "Bigint4dpp: division by zero");
        uint[] q, r;
        divModAbs(d, divisor.d, q, r);
        quotient.take(q, (neg != divisor.neg) && q.length > 0);
        quotient.normalize();
        remainder.take(r, neg);
        remainder.normalize();
    }

    Bigint4dpp tdivQ(const ref Bigint4dpp divisor) const pure nothrow @safe
    {
        Bigint4dpp q, r;
        tdivQR(divisor, q, r);
        return q;
    }

    Bigint4dpp tdivR(const ref Bigint4dpp divisor) const pure nothrow @safe
    {
        Bigint4dpp q, r;
        tdivQR(divisor, q, r);
        return r;
    }

    /// Floor division (round toward negative infinity), GMP `mpz_fdiv_*`.
    void fdivQR(const ref Bigint4dpp divisor, out Bigint4dpp quotient,
        out Bigint4dpp remainder) const pure nothrow @safe
    {
        Bigint4dpp q, r;
        tdivQR(divisor, q, r);
        if (!r.isZero() && (neg != divisor.neg))
        {
            q.subUi(1);
            r.add(divisor);
        }
        quotient = q;
        remainder = r;
    }

    Bigint4dpp fdivQ(const ref Bigint4dpp divisor) const pure nothrow @safe
    {
        Bigint4dpp q, r;
        fdivQR(divisor, q, r);
        return q;
    }

    Bigint4dpp fdivR(const ref Bigint4dpp divisor) const pure nothrow @safe
    {
        Bigint4dpp q, r;
        fdivQR(divisor, q, r);
        return r;
    }

    /// Ceiling division (round toward positive infinity), GMP `mpz_cdiv_*`.
    void cdivQR(const ref Bigint4dpp divisor, out Bigint4dpp quotient,
        out Bigint4dpp remainder) const pure nothrow @safe
    {
        Bigint4dpp q, r;
        tdivQR(divisor, q, r);
        if (!r.isZero() && (neg == divisor.neg))
        {
            q.addUi(1);
            r.sub(divisor);
        }
        quotient = q;
        remainder = r;
    }

    Bigint4dpp cdivQ(const ref Bigint4dpp divisor) const pure nothrow @safe
    {
        Bigint4dpp q, r;
        cdivQR(divisor, q, r);
        return q;
    }

    Bigint4dpp cdivR(const ref Bigint4dpp divisor) const pure nothrow @safe
    {
        Bigint4dpp q, r;
        cdivQR(divisor, q, r);
        return r;
    }

    bool divisible(const ref Bigint4dpp divisor) const pure nothrow @safe
    {
        if (divisor.d.length == 0)
            return d.length == 0;
        uint[] q, r;
        divModAbs(d, divisor.d, q, r);
        size_t n = r.length;
        while (n > 0 && r[n - 1] == 0)
            --n;
        return n == 0;
    }

    bool divisibleUi(ulong v) const pure nothrow @safe
    {
        Bigint4dpp t = Bigint4dpp.fromUlong(v);
        return divisible(t);
    }

    void negAbs() pure nothrow @safe
    {
        negate();
    }

    void powUi(ulong exp) pure nothrow @safe
    {
        Bigint4dpp base = this;
        Bigint4dpp result = Bigint4dpp(1);
        while (exp != 0)
        {
            if (exp & 1)
                result.mul(base);
            exp >>= 1;
            if (exp != 0)
                base.mul(base);
        }
        this = result;
    }

    void uiPow(ulong base, ulong exp) pure nothrow @safe
    {
        this = Bigint4dpp.fromUlong(base);
        powUi(exp);
    }

    void mul2Exp(size_t bits) pure nothrow @safe
    {
        if (d.length == 0 || bits == 0)
            return;
        size_t wordShift = bits >> 5;
        uint bitShift = cast(uint)(bits & 31);
        size_t newLen = d.length + wordShift + (bitShift ? 1 : 0);
        auto r = new uint[newLen];
        if (bitShift == 0)
        {
            r[wordShift .. wordShift + d.length] = d[];
        }
        else
        {
            uint carry = 0;
            foreach (i; 0 .. d.length)
            {
                ulong cur = (cast(ulong) d[i] << bitShift) | carry;
                r[wordShift + i] = cast(uint) cur;
                carry = cast(uint)(cur >> 32);
            }
            r[wordShift + d.length] = carry;
        }
        take(r, neg);
    }

    void tdivQ2Exp(size_t bits) pure nothrow @safe
    {
        if (d.length == 0 || bits == 0)
            return;
        size_t wordShift = bits >> 5;
        uint bitShift = cast(uint)(bits & 31);
        if (wordShift >= d.length)
        {
            clear();
            return;
        }
        size_t newLen = d.length - wordShift;
        auto r = new uint[newLen];
        if (bitShift == 0)
        {
            r[] = d[wordShift .. $];
        }
        else
        {
            foreach (i; 0 .. newLen)
            {
                ulong cur = d[wordShift + i] >> bitShift;
                if (wordShift + i + 1 < d.length)
                    cur |= cast(ulong) d[wordShift + i + 1] << (32 - bitShift);
                r[i] = cast(uint) cur;
            }
        }
        take(r, neg);
    }

    void fdivQ2Exp(size_t bits) pure nothrow @safe
    {
        if (d.length == 0 || bits == 0)
            return;
        // Remember the sign: tdivQ2Exp can normalize a negative result that
        // rounds down to zero to positive zero, but floor division still needs
        // the -1 adjustment for the dropped non-zero bits (e.g. -1 >> 2 == -1).
        const bool wasNeg = neg;
        bool dropped = hasLowBits(bits);
        tdivQ2Exp(bits);
        if (wasNeg && dropped)
            subUi(1);
    }

    bool hasLowBits(size_t bits) const pure nothrow @safe
    {
        if (bits == 0)
            return false;
        size_t fullWords = bits >> 5;
        uint remBits = cast(uint)(bits & 31);
        size_t lim = fullWords < d.length ? fullWords : d.length;
        foreach (i; 0 .. lim)
            if (d[i] != 0)
                return true;
        if (remBits != 0 && fullWords < d.length)
        {
            uint mask = (1u << remBits) - 1;
            if ((d[fullWords] & mask) != 0)
                return true;
        }
        return false;
    }

    void sqrtRem(out Bigint4dpp rsqrt, out Bigint4dpp rrem) const pure nothrow @safe
    {
        assert(!neg, "Bigint4dpp: square root of negative value");
        if (d.length == 0)
        {
            rsqrt = Bigint4dpp.zero();
            rrem = Bigint4dpp.zero();
            return;
        }
        // Newton iteration on x = floor(sqrt(n)).
        Bigint4dpp x = Bigint4dpp(1);
        x.mul2Exp((bitLength() + 1) / 2);
        Bigint4dpp n = copyOf(this);
        while (true)
        {
            Bigint4dpp q = n.tdivQ(x);
            q.add(x);
            q.tdivQ2Exp(1);
            if (q.cmp(x) >= 0)
                break;
            x = q;
        }
        while (true)
        {
            Bigint4dpp sq = x;
            sq.mul(x);
            if (sq.cmp(n) > 0)
            {
                x.subUi(1);
                continue;
            }
            Bigint4dpp sq1 = x;
            sq1.addUi(1);
            sq1.mul(sq1);
            if (sq1.cmp(n) <= 0)
            {
                x.addUi(1);
                continue;
            }
            break;
        }
        rsqrt = x;
        Bigint4dpp sq = x;
        sq.mul(x);
        rrem = n;
        rrem.sub(sq);
    }

    Bigint4dpp sqrt() const pure nothrow @safe
    {
        Bigint4dpp q, r;
        sqrtRem(q, r);
        return q;
    }

    // ---- bitwise operations (two's complement, GMP semantics) -------

    void bitAnd(const ref Bigint4dpp other) pure nothrow @safe
    {
        size_t n = (d.length > other.d.length ? d.length : other.d.length) + 1;
        auto a = twos(this, n);
        auto b = twos(other, n);
        foreach (i; 0 .. n)
            a[i] &= b[i];
        fromTwos(a, this);
    }

    void bitIor(const ref Bigint4dpp other) pure nothrow @safe
    {
        size_t n = (d.length > other.d.length ? d.length : other.d.length) + 1;
        auto a = twos(this, n);
        auto b = twos(other, n);
        foreach (i; 0 .. n)
            a[i] |= b[i];
        fromTwos(a, this);
    }

    void bitXor(const ref Bigint4dpp other) pure nothrow @safe
    {
        size_t n = (d.length > other.d.length ? d.length : other.d.length) + 1;
        auto a = twos(this, n);
        auto b = twos(other, n);
        foreach (i; 0 .. n)
            a[i] ^= b[i];
        fromTwos(a, this);
    }

    void bitCom() pure nothrow @safe
    {
        // mpz_com(x) = -x - 1
        Bigint4dpp t = Bigint4dpp(1);
        add(t);
        negate();
    }

    // ---- number theoretic functions ----------------------------------

    static Bigint4dpp gcdOf(Bigint4dpp a, Bigint4dpp b) pure nothrow @safe
    {
        Bigint4dpp x = a.d.length ? copyOf(a) : Bigint4dpp.zero();
        Bigint4dpp y = b.d.length ? copyOf(b) : Bigint4dpp.zero();
        if (x.d.length == 0)
        {
            y.neg = false;
            return y;
        }
        if (y.d.length == 0)
        {
            x.neg = false;
            return x;
        }
        while (!y.isZero())
        {
            auto q = x.tdivQ(y);
            auto r = x.tdivR(y);
            x = y;
            y = r;
        }
        x.neg = false;
        return x;
    }

    static Bigint4dpp lcmOf(Bigint4dpp a, Bigint4dpp b) pure nothrow @safe
    {
        if (a.isZero() || b.isZero())
            return Bigint4dpp.zero();
        Bigint4dpp g = gcdOf(a, b);
        Bigint4dpp q = a.tdivQ(g);
        q.mul(b);
        q.neg = false;
        return q;
    }

    void powm(const ref Bigint4dpp exp, const ref Bigint4dpp mod) pure nothrow @safe
    {
        assert(!mod.isZero(), "Bigint4dpp: modulus is zero");
        Bigint4dpp modulus = mod.d.length ? copyOf(mod) : Bigint4dpp.zero();
        modulus.neg = false;
        if (modulus.d.length == 1 && modulus.d[0] == 1)
        {
            clear();
            return;
        }
        Bigint4dpp result = Bigint4dpp(1);
        Bigint4dpp base = this;
        Bigint4dpp e = copyOf(exp);
        bool negativeExp = e.neg;
        if (negativeExp)
        {
            e.neg = false;
            Bigint4dpp inv;
            bool ok = inverse(base, modulus, inv);
            assert(ok, "Bigint4dpp: base has no inverse for negative exponent");
            base = inv;
        }
        base = base.tdivR(modulus);
        if (base.neg)
            base.add(modulus);
        while (!e.isZero())
        {
            if (e.testBit(0))
            {
                result.mul(base);
                result = result.tdivR(modulus);
                if (result.neg)
                    result.add(modulus);
            }
            e.tdivQ2Exp(1);
            if (!e.isZero())
            {
                base.mul(base);
                base = base.tdivR(modulus);
                if (base.neg)
                    base.add(modulus);
            }
        }
        this = result;
    }

    static bool inverse(Bigint4dpp a, Bigint4dpp mod, out Bigint4dpp result) pure nothrow @safe
    {
        if (mod.isZero())
            return false;
        Bigint4dpp m = copyOf(mod);
        m.neg = false;
        if (m.d.length == 1 && m.d[0] == 1)
        {
            result = Bigint4dpp.zero();
            return true;
        }
        Bigint4dpp r0 = m;
        Bigint4dpp r1 = a.tdivR(m);
        if (r1.neg)
            r1.add(m);
        Bigint4dpp t0 = Bigint4dpp.zero();
        Bigint4dpp t1 = Bigint4dpp(1);
        while (!r1.isZero())
        {
            Bigint4dpp q, r;
            r0.tdivQR(r1, q, r);
            Bigint4dpp qt = q.mulTo(t1);
            Bigint4dpp nt = t0;
            nt.sub(qt);
            r0 = r1;
            r1 = r;
            t0 = t1;
            t1 = nt;
        }
        if (!(r0.d.length == 1 && r0.d[0] == 1))
            return false;
        t0 = t0.tdivR(m);
        if (t0.neg)
            t0.add(m);
        result = t0;
        return true;
    }

    private Bigint4dpp mulTo(const ref Bigint4dpp other) const pure nothrow @safe
    {
        Bigint4dpp r = copyOf(this);
        r.mul(other);
        return r;
    }

    // ---- integer conversion -----------------------------------------

    bool fitsUlong() const pure nothrow @safe
    {
        return !neg && (d.length == 0 || (d.length <= 2 && bitLength() <= 64));
    }

    bool fitsLong() const pure nothrow @safe
    {
        if (d.length == 0)
            return true;
        size_t bl = bitLength();
        if (!neg)
            return bl <= 63;
        if (bl < 64)
            return true;
        if (bl > 64)
            return false;
        return d.length == 2 && d[1] == 0x8000_0000u && d[0] == 0;
    }

    bool fitsUint() const pure nothrow @safe
    {
        return !neg && (d.length == 0 || (d.length == 1));
    }

    bool fitsInt() const pure nothrow @safe
    {
        if (d.length == 0)
            return true;
        if (neg)
            return bitLength() <= 32;
        return bitLength() <= 31;
    }

    ulong toUlong() const pure nothrow @safe
    {
        if (d.length == 0)
            return 0;
        ulong v = d[0];
        if (d.length > 1)
            v |= cast(ulong) d[1] << 32;
        return v;
    }

    long toLong() const pure nothrow @safe
    {
        ulong mag = toUlong();
        if (!neg)
            return cast(long) mag;
        if (mag == 0x8000_0000_0000_0000UL)
            return long.min;
        return -cast(long) mag;
    }

    uint toUint() const pure nothrow @safe
    {
        return d.length ? d[0] : 0;
    }

    int toInt() const pure nothrow @safe
    {
        ulong mag = toUlong();
        long v = neg ? -cast(long) mag : cast(long) mag;
        return cast(int) v;
    }

    // ---- operator overloads -----------------------------------------

    Bigint4dpp opUnary(string op)() const pure nothrow @safe
    {
        static if (op == "-")
        {
            Bigint4dpp r = copyOf(this);
            r.negate();
            return r;
        }
        else static if (op == "+")
        {
            return copyOf(this);
        }
        else static if (op == "~")
        {
            Bigint4dpp r = copyOf(this);
            r.bitCom();
            return r;
        }
        else
            static assert(false, "unsupported unary operator " ~ op);
    }

    Bigint4dpp opBinary(string op, T)(T rhs) const pure nothrow @safe
        if (isBuiltinInt!T())
    {
        Bigint4dpp r = copyOf(this);
        Bigint4dpp b = Bigint4dpp(rhs);
        return r.opBinary!op(b);
    }

    Bigint4dpp opBinary(string op, T)(T rhs) const pure nothrow @safe
        if (is(T == Bigint4dpp))
    {
        Bigint4dpp r = copyOf(this);
        static if (op == "+")
            r.add(rhs);
        else static if (op == "-")
            r.sub(rhs);
        else static if (op == "*")
            r.mul(rhs);
        else static if (op == "/")
            r = r.tdivQ(rhs);
        else static if (op == "%")
            r = r.tdivR(rhs);
        else static if (op == "^^")
        {
            assert(!rhs.neg, "Bigint4dpp: negative exponent");
            assert(rhs.fitsUlong(), "Bigint4dpp: exponent too large");
            r.powUi(rhs.toUlong());
        }
        else static if (op == "<<")
        {
            assert(!rhs.neg, "Bigint4dpp: negative shift count");
            assert(rhs.fitsUlong(), "Bigint4dpp: shift count too large");
            r.mul2Exp(cast(size_t) rhs.toUlong());
        }
        else static if (op == ">>")
        {
            assert(!rhs.neg, "Bigint4dpp: negative shift count");
            size_t n = rhs.fitsUlong() ? cast(size_t) rhs.toUlong() : size_t.max;
            if (r.neg && r.hasLowBits(n))
                r.fdivQ2Exp(n);
            else
                r.tdivQ2Exp(n);
        }
        else static if (op == "&")
            r.bitAnd(rhs);
        else static if (op == "|")
            r.bitIor(rhs);
        else static if (op == "^")
            r.bitXor(rhs);
        else static assert(false, "unsupported binary operator " ~ op);
        return r;
    }

    Bigint4dpp opBinaryRight(string op, T)(T lhs) const pure nothrow @safe
        if (isBuiltinInt!T() && (op == "+" || op == "*" || op == "-" || op == "/" || op == "%"))
    {
        Bigint4dpp a = Bigint4dpp(lhs);
        return a.opBinary!op(copyOf(this));
    }

    ref Bigint4dpp opOpAssign(string op, T)(T rhs) pure nothrow @safe
    {
        static if (isBuiltinInt!T())
        {
            Bigint4dpp b = Bigint4dpp(rhs);
            return opOpAssign!op(b);
        }
        else
        {
            static if (op == "+")
                add(rhs);
            else static if (op == "-")
                sub(rhs);
            else static if (op == "*")
                mul(rhs);
            else static if (op == "/")
                this = tdivQ(rhs);
            else static if (op == "%")
                this = tdivR(rhs);
            else static if (op == "&")
                bitAnd(rhs);
            else static if (op == "|")
                bitIor(rhs);
            else static if (op == "^")
                bitXor(rhs);
            else static assert(false, "unsupported assignment operator " ~ op);
            return this;
        }
    }

    bool opEquals(const ref Bigint4dpp other) const pure nothrow @safe
    {
        return cmp(other) == 0;
    }

    bool opEquals(T)(T rhs) const pure nothrow @safe
        if (isBuiltinInt!T())
    {
        Bigint4dpp b = Bigint4dpp(rhs);
        return opEquals(b);
    }

    int opCmp(const ref Bigint4dpp other) const pure nothrow @safe
    {
        return cmp(other);
    }

    int opCmp(T)(T rhs) const pure nothrow @safe
        if (isBuiltinInt!T())
    {
        Bigint4dpp b = Bigint4dpp(rhs);
        return cmp(b);
    }

    size_t toHash() const pure nothrow @safe
    {
        size_t h = neg ? 0x9e3779b9 : 0x85ebca6b;
        foreach (v; d)
            h = (h ^ v) * 16777619;
        return h;
    }
}

/***************************************************************
 * GMP-style free function interface (mpz_* names)
 ***************************************************************/

alias mpz_t = Bigint4dpp;
alias mp_bitcnt_t = size_t;

Bigint4dpp mpz_init() pure nothrow @safe
{
    return Bigint4dpp.zero();
}

void mpz_init(ref Bigint4dpp x) pure nothrow @safe
{
    x.clear();
}

void mpz_init_set(ref Bigint4dpp rop, const ref Bigint4dpp op) pure nothrow @safe
{
    rop = op;
}

void mpz_init_set_ui(ref Bigint4dpp rop, ulong op) pure nothrow @safe
{
    rop.setUi(op);
}

void mpz_init_set_si(ref Bigint4dpp rop, long op) pure nothrow @safe
{
    rop.setSi(op);
}

void mpz_clear(ref Bigint4dpp x) pure nothrow @safe
{
    x.clear();
}

void mpz_set(ref Bigint4dpp rop, const ref Bigint4dpp op) pure nothrow @safe
{
    rop = op;
}

void mpz_set_ui(ref Bigint4dpp rop, ulong op) pure nothrow @safe
{
    rop.setUi(op);
}

void mpz_set_si(ref Bigint4dpp rop, long op) pure nothrow @safe
{
    rop.setSi(op);
}

void mpz_set_str(ref Bigint4dpp rop, const(char)[] s, int base = 10) pure @safe
{
    rop.setStr(s, base);
}

void mpz_swap(ref Bigint4dpp a, ref Bigint4dpp b) pure nothrow @safe
{
    a.swap(b);
}

string mpz_get_str(int base, const ref Bigint4dpp op) pure @safe
{
    return op.toString(base);
}

void mpz_add(ref Bigint4dpp rop, const ref Bigint4dpp a, const ref Bigint4dpp b) pure nothrow @safe
{
    rop = a;
    rop.add(b);
}

void mpz_sub(ref Bigint4dpp rop, const ref Bigint4dpp a, const ref Bigint4dpp b) pure nothrow @safe
{
    rop = a;
    rop.sub(b);
}

void mpz_mul(ref Bigint4dpp rop, const ref Bigint4dpp a, const ref Bigint4dpp b) pure nothrow @safe
{
    rop = a;
    rop.mul(b);
}

void mpz_add_ui(ref Bigint4dpp rop, const ref Bigint4dpp a, ulong b) pure nothrow @safe
{
    rop = a;
    rop.addUi(b);
}

void mpz_sub_ui(ref Bigint4dpp rop, const ref Bigint4dpp a, ulong b) pure nothrow @safe
{
    rop = a;
    rop.subUi(b);
}

void mpz_mul_ui(ref Bigint4dpp rop, const ref Bigint4dpp a, ulong b) pure nothrow @safe
{
    rop = a;
    rop.mulUi(b);
}

void mpz_add_si(ref Bigint4dpp rop, const ref Bigint4dpp a, long b) pure nothrow @safe
{
    rop = a;
    rop.addSi(b);
}

void mpz_sub_si(ref Bigint4dpp rop, const ref Bigint4dpp a, long b) pure nothrow @safe
{
    rop = a;
    rop.subSi(b);
}

void mpz_mul_si(ref Bigint4dpp rop, const ref Bigint4dpp a, long b) pure nothrow @safe
{
    rop = a;
    rop.mulSi(b);
}

void mpz_addmul(ref Bigint4dpp rop, const ref Bigint4dpp a, const ref Bigint4dpp b) pure nothrow @safe
{
    rop.addmul(a, b);
}

void mpz_submul(ref Bigint4dpp rop, const ref Bigint4dpp a, const ref Bigint4dpp b) pure nothrow @safe
{
    rop.submul(a, b);
}

void mpz_neg(ref Bigint4dpp rop, const ref Bigint4dpp op) pure nothrow @safe
{
    rop = op;
    rop.negate();
}

void mpz_abs(ref Bigint4dpp rop, const ref Bigint4dpp op) pure nothrow @safe
{
    rop = op;
    rop.neg = false;
}

void mpz_tdiv_qr(ref Bigint4dpp q, ref Bigint4dpp r, const ref Bigint4dpp a, const ref Bigint4dpp b) pure @safe
{
    a.tdivQR(b, q, r);
}

void mpz_tdiv_q(ref Bigint4dpp q, const ref Bigint4dpp a, const ref Bigint4dpp b) pure @safe
{
    q = a.tdivQ(b);
}

void mpz_tdiv_r(ref Bigint4dpp r, const ref Bigint4dpp a, const ref Bigint4dpp b) pure @safe
{
    r = a.tdivR(b);
}

void mpz_fdiv_qr(ref Bigint4dpp q, ref Bigint4dpp r, const ref Bigint4dpp a, const ref Bigint4dpp b) pure @safe
{
    a.fdivQR(b, q, r);
}

void mpz_fdiv_q(ref Bigint4dpp q, const ref Bigint4dpp a, const ref Bigint4dpp b) pure @safe
{
    q = a.fdivQ(b);
}

void mpz_fdiv_r(ref Bigint4dpp r, const ref Bigint4dpp a, const ref Bigint4dpp b) pure @safe
{
    r = a.fdivR(b);
}

void mpz_cdiv_qr(ref Bigint4dpp q, ref Bigint4dpp r, const ref Bigint4dpp a, const ref Bigint4dpp b) pure @safe
{
    a.cdivQR(b, q, r);
}

void mpz_cdiv_q(ref Bigint4dpp q, const ref Bigint4dpp a, const ref Bigint4dpp b) pure @safe
{
    q = a.cdivQ(b);
}

void mpz_cdiv_r(ref Bigint4dpp r, const ref Bigint4dpp a, const ref Bigint4dpp b) pure @safe
{
    r = a.cdivR(b);
}

int mpz_divisible_p(const ref Bigint4dpp a, const ref Bigint4dpp d) pure nothrow @safe
{
    return a.divisible(d) ? 1 : 0;
}

void mpz_pow_ui(ref Bigint4dpp rop, const ref Bigint4dpp base, ulong exp) pure nothrow @safe
{
    rop = base;
    rop.powUi(exp);
}

void mpz_ui_pow_ui(ref Bigint4dpp rop, ulong base, ulong exp) pure nothrow @safe
{
    rop.uiPow(base, exp);
}

void mpz_powm(ref Bigint4dpp rop, const ref Bigint4dpp base, const ref Bigint4dpp exp, const ref Bigint4dpp mod) pure nothrow @safe
{
    rop = base;
    rop.powm(exp, mod);
}

void mpz_gcd(ref Bigint4dpp rop, const ref Bigint4dpp a, const ref Bigint4dpp b) pure nothrow @safe
{
    rop = Bigint4dpp.gcdOf(Bigint4dpp.copyOf(a), Bigint4dpp.copyOf(b));
}

void mpz_lcm(ref Bigint4dpp rop, const ref Bigint4dpp a, const ref Bigint4dpp b) pure nothrow @safe
{
    rop = Bigint4dpp.lcmOf(Bigint4dpp.copyOf(a), Bigint4dpp.copyOf(b));
}

int mpz_invert(ref Bigint4dpp rop, const ref Bigint4dpp a, const ref Bigint4dpp mod) pure nothrow @safe
{
    Bigint4dpp res;
    if (!Bigint4dpp.inverse(Bigint4dpp.copyOf(a), Bigint4dpp.copyOf(mod), res))
        return 0;
    rop = res;
    return 1;
}

int mpz_cmp(const ref Bigint4dpp a, const ref Bigint4dpp b) pure nothrow @safe
{
    return a.cmp(b);
}

int mpz_cmp_ui(const ref Bigint4dpp a, ulong b) pure nothrow @safe
{
    return a.cmpUi(b);
}

int mpz_cmp_si(const ref Bigint4dpp a, long b) pure nothrow @safe
{
    return a.cmpSi(b);
}

int mpz_cmpabs(const ref Bigint4dpp a, const ref Bigint4dpp b) pure nothrow @safe
{
    return a.cmpAbs(b);
}

int mpz_sgn(const ref Bigint4dpp a) pure nothrow @safe
{
    return a.sign();
}

int mpz_fits_ulong_p(const ref Bigint4dpp a) pure nothrow @safe
{
    return a.fitsUlong() ? 1 : 0;
}

int mpz_fits_slong_p(const ref Bigint4dpp a) pure nothrow @safe
{
    return a.fitsLong() ? 1 : 0;
}

int mpz_fits_uint_p(const ref Bigint4dpp a) pure nothrow @safe
{
    return a.fitsUint() ? 1 : 0;
}

int mpz_fits_sint_p(const ref Bigint4dpp a) pure nothrow @safe
{
    return a.fitsInt() ? 1 : 0;
}

ulong mpz_get_ui(const ref Bigint4dpp a) pure nothrow @safe
{
    return a.toUlong();
}

long mpz_get_si(const ref Bigint4dpp a) pure nothrow @safe
{
    return a.toLong();
}

void mpz_and(ref Bigint4dpp rop, const ref Bigint4dpp a, const ref Bigint4dpp b) pure nothrow @safe
{
    rop = a;
    rop.bitAnd(b);
}

void mpz_ior(ref Bigint4dpp rop, const ref Bigint4dpp a, const ref Bigint4dpp b) pure nothrow @safe
{
    rop = a;
    rop.bitIor(b);
}

void mpz_xor(ref Bigint4dpp rop, const ref Bigint4dpp a, const ref Bigint4dpp b) pure nothrow @safe
{
    rop = a;
    rop.bitXor(b);
}

void mpz_com(ref Bigint4dpp rop, const ref Bigint4dpp a) pure nothrow @safe
{
    rop = a;
    rop.bitCom();
}

void mpz_mul_2exp(ref Bigint4dpp rop, const ref Bigint4dpp a, size_t n) pure nothrow @safe
{
    rop = a;
    rop.mul2Exp(n);
}

void mpz_tdiv_q_2exp(ref Bigint4dpp rop, const ref Bigint4dpp a, size_t n) pure nothrow @safe
{
    rop = a;
    rop.tdivQ2Exp(n);
}

void mpz_fdiv_q_2exp(ref Bigint4dpp rop, const ref Bigint4dpp a, size_t n) pure nothrow @safe
{
    rop = a;
    rop.fdivQ2Exp(n);
}

int mpz_tstbit(const ref Bigint4dpp a, size_t bit) pure nothrow @safe
{
    return a.testBit(bit) ? 1 : 0;
}

void mpz_setbit(ref Bigint4dpp a, size_t bit) pure nothrow @safe
{
    a.setBit(bit);
}

void mpz_clrbit(ref Bigint4dpp a, size_t bit) pure nothrow @safe
{
    a.clrBit(bit);
}

void mpz_combit(ref Bigint4dpp a, size_t bit) pure nothrow @safe
{
    a.combit(bit);
}

size_t mpz_popcount(const ref Bigint4dpp a) pure nothrow @safe
{
    return a.popcount();
}

size_t mpz_sizeinbase(const ref Bigint4dpp a, int base) pure @safe
{
    return a.sizeInBase(base);
}

void mpz_sqrt(ref Bigint4dpp rop, const ref Bigint4dpp op) pure nothrow @safe
{
    rop = op.sqrt();
}

void mpz_sqrtrem(ref Bigint4dpp rop, ref Bigint4dpp r, const ref Bigint4dpp op) pure nothrow @safe
{
    op.sqrtRem(rop, r);
}

/***************************************************************
 * BigintX: 1..65536 bit fixed-width integer (Zig-like uN/iN)
 ***************************************************************/

/**
 * Fixed-width integer with 1..65536 bits.
 */
struct BigintX(uint Bits, bool Signed = false) if (Bits >= 1 && Bits <= 65536)
{
    static enum uint bitWidth = Bits;
    static enum bool isSigned = Signed;

private:
    Bigint4dpp value; // canonical unsigned bit pattern in [0, 2^Bits)

    void wrap() pure nothrow @safe
    {
        // Mask to Bits bits.
        if (value.isZero())
            return;
        Bigint4dpp mask = Bigint4dpp(1);
        mask.mul2Exp(Bits);
        mask.subUi(1);
        value.bitAnd(mask);
    }

    static Bigint4dpp signedValueOf(const ref Bigint4dpp raw) pure nothrow @safe
    {
        if (raw.isZero())
            return Bigint4dpp.zero();
        if (raw.testBit(Bits - 1))
        {
            Bigint4dpp twoPow = Bigint4dpp(1);
            twoPow.mul2Exp(Bits);
            twoPow.sub(raw);
            twoPow.negate();
            return twoPow;
        }
        return raw;
    }

    Bigint4dpp interpretation() const pure nothrow @safe
    {
        static if (Signed)
            return signedValueOf(value);
        else
            return value;
    }

    static uint digitsNeeded() pure nothrow @safe
    {
        return (Bits + 31) / 32;
    }

public:
    /// Constructs zero.
    this(long v) pure nothrow @safe
    {
        Bigint4dpp t = Bigint4dpp(v);
        value = t;
        wrap();
    }

    static BigintX zero() pure nothrow @safe
    {
        BigintX r;
        return r;
    }

    static BigintX one() pure nothrow @safe
    {
        BigintX r;
        r.value = Bigint4dpp(1);
        return r;
    }

    /// Maximum representable value (2^Bits-1 for unsigned, 2^(Bits-1)-1 for signed).
    static BigintX maxValue() pure nothrow @safe
    {
        Bigint4dpp m = Bigint4dpp(1);
        static if (Signed)
            m.mul2Exp(Bits - 1);
        else
            m.mul2Exp(Bits);
        m.subUi(1);
        BigintX r;
        r.value = m;
        return r;
    }

    /// Minimum representable value (0 for unsigned, -2^(Bits-1) for signed).
    static BigintX minValue() pure nothrow @safe
    {
        BigintX r;
        static if (!Signed)
            return r;
        // bit pattern 100..0
        Bigint4dpp m = Bigint4dpp(1);
        m.mul2Exp(Bits - 1);
        r.value = m;
        return r;
    }

    static BigintX fromBigint(Bigint4dpp x) pure nothrow @safe
    {
        BigintX r;
        r.value = x;
        r.wrap();
        return r;
    }

    static BigintX fromUlong(ulong v) pure nothrow @safe
    {
        return fromBigint(Bigint4dpp.fromUlong(v));
    }

    static BigintX fromString(const(char)[] s, int radix = 10) pure @safe
    {
        return fromBigint(Bigint4dpp.fromString(s, radix));
    }

    /// Raw unsigned bit pattern as an arbitrary precision integer.
    Bigint4dpp toUnsignedBigint() const pure nothrow @safe
    {
        return Bigint4dpp.copyOf(value);
    }

    /// Mathematical value as an arbitrary precision integer (signed if Signed).
    Bigint4dpp toBigint4dpp() const pure nothrow @safe
    {
        return interpretation();
    }

    /// True if the represented behavior (unsigned or signed) is negative.
    bool isNegative() const pure nothrow @safe
    {
        static if (Signed)
            return !value.isZero() && value.testBit(Bits - 1);
        else
            return false;
    }

    bool isZero() const pure nothrow @safe
    {
        return value.isZero();
    }

    size_t bitLength() const pure nothrow @safe
    {
        return value.bitLength();
    }

    bool testBit(size_t bit) const pure nothrow @safe
    {
        if (bit >= Bits)
            return false;
        return value.testBit(bit);
    }

    void setBit(size_t bit) pure nothrow @safe
    {
        if (bit < Bits)
        {
            value.setBit(bit);
            wrap();
        }
    }

    void clrBit(size_t bit) pure nothrow @safe
    {
        if (bit < Bits)
            value.clrBit(bit);
    }

    string toString(int radix = 10) const pure @safe
    {
        static if (Signed)
            return toBigint4dpp().toString(radix);
        else
            return value.toString(radix);
    }

    string toDecimal() const pure @safe
    {
        return toBigint4dpp().toString(10);
    }

    BigintX opUnary(string op)() const pure nothrow @safe
    {
        static if (op == "-")
        {
            Bigint4dpp t = Bigint4dpp.zero();
            t.sub(value);
            BigintX r;
            r.value = t;
            r.wrap();
            return r;
        }
        else static if (op == "+")
            return this;
        else static if (op == "~")
        {
            Bigint4dpp mask = Bigint4dpp(1);
            mask.mul2Exp(Bits);
            mask.subUi(1);
            Bigint4dpp t = Bigint4dpp.copyOf(value);
            t.bitCom();
            t.bitAnd(mask);
            BigintX r;
            r.value = t;
            r.wrap();
            return r;
        }
        else
            static assert(false, "unsupported unary operator " ~ op);
    }

    private Bigint4dpp rhsAsBigint(T)(T rhs) const pure nothrow @safe
    {
        static if (is(T == BigintX))
            return rhs.interpretation();
        else static if (is(T == Bigint4dpp))
            return rhs;
        else static if (isBuiltinInt!T())
            return Bigint4dpp(rhs);
        else
            static assert(false, "unsupported BigintX operand");
    }

    BigintX opBinary(string op, T)(T rhs) const pure nothrow @safe
    {
        Bigint4dpp a = interpretation();
        Bigint4dpp b = rhsAsBigint(rhs);
        Bigint4dpp rr;
        static if (op == "+")
            rr = a.opBinary!"+"(b);
        else static if (op == "-")
            rr = a.opBinary!"-"(b);
        else static if (op == "*")
            rr = a.opBinary!"*"(b);
        else static if (op == "/")
            rr = a.opBinary!"/"(b);
        else static if (op == "%")
            rr = a.opBinary!"%"(b);
        else static if (op == "&")
            rr = value.opBinary!"&"(rhsAsRaw(rhs));
        else static if (op == "|")
            rr = value.opBinary!"|"(rhsAsRaw(rhs));
        else static if (op == "^")
            rr = value.opBinary!"^"(rhsAsRaw(rhs));
        else static if (op == "<<")
        {
            rr = Bigint4dpp.copyOf(value);
            if (b.isNegative() || !b.fitsUlong() || b.toUlong() >= Bits)
                rr = Bigint4dpp.zero();
            else
                rr.mul2Exp(cast(size_t) b.toUlong());
        }
        else static if (op == ">>")
        {
            size_t n = (b.isNegative() || !b.fitsUlong()) ? size_t.max : cast(size_t) b.toUlong();
            static if (Signed)
            {
                Bigint4dpp sv = interpretation();
                if (n >= Bits)
                    rr = sv.isNegative() ? Bigint4dpp(-1) : Bigint4dpp.zero();
                else
                {
                    Bigint4dpp tmp = sv;
                    if (sv.isNegative() && sv.hasLowBits(n))
                        tmp.fdivQ2Exp(n);
                    else
                        tmp.tdivQ2Exp(n);
                    rr = tmp;
                }
            }
            else
            {
                rr = Bigint4dpp.copyOf(value);
                if (n >= Bits)
                    rr = Bigint4dpp.zero();
                else
                    rr.tdivQ2Exp(n);
            }
        }
        else static assert(false, "unsupported BigintX operator " ~ op);
        return fromBigint(rr);
    }

    private Bigint4dpp rhsAsRaw(T)(T rhs) const pure nothrow @safe
    {
        static if (is(T == BigintX))
            return Bigint4dpp.copyOf(rhs.value);
        else static if (is(T == Bigint4dpp))
            return rhs;
        else static if (isBuiltinInt!T())
            return Bigint4dpp(rhs);
        else
            static assert(false, "unsupported BigintX operand");
    }

    ref BigintX opOpAssign(string op, T)(T rhs) pure nothrow @safe
    {
        BigintX r = opBinary!op(rhs);
        this.value = r.value;
        return this;
    }

    BigintX opBinary(string op)(size_t shiftAmount) const pure nothrow @safe
        if (op == "<<" || op == ">>")
    {
        Bigint4dpp b = Bigint4dpp.fromUlong(shiftAmount);
        return opBinary!op(b);
    }

    int opCmp(const ref BigintX other) const pure nothrow @safe
    {
        Bigint4dpp a = interpretation();
        Bigint4dpp b = other.interpretation();
        return a.cmp(b);
    }

    int opCmp(T)(T rhs) const pure nothrow @safe
    {
        Bigint4dpp b = rhsAsBigint(rhs);
        return interpretation().cmp(b);
    }

    bool opEquals(const ref BigintX other) const pure nothrow @safe
    {
        return value.cmp(other.value) == 0;
    }

    bool opEquals(T)(T rhs) const pure nothrow @safe
    {
        Bigint4dpp b = rhsAsBigint(rhs);
        return interpretation().cmp(b) == 0;
    }

    size_t toHash() const pure nothrow @safe
    {
        return value.toHash();
    }
}

alias UintX(uint Bits) = BigintX!(Bits, false);
alias IntX(uint Bits) = BigintX!(Bits, true);
