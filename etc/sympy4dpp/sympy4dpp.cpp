//===- sympy4dpp.cpp - Native C++ symbolic algebra core -------------------===//
//
// Part of the dlangplus project. See LICENSE for details.
//
//===----------------------------------------------------------------------===//

#include "sympy4dpp.hpp"

#include <boost/math/constants/constants.hpp>
#include <boost/multiprecision/cpp_dec_float.hpp>
#include <boost/multiprecision/integer.hpp>

#include <algorithm>
#include <cctype>
#include <cmath>
#include <iomanip>
#include <limits>
#include <map>
#include <set>
#include <sstream>
#include <unordered_map>
#include <unordered_set>

namespace sympy4dpp {
namespace {

//===----------------------------------------------------------------------===//
// BigInt / Rational helpers
//===----------------------------------------------------------------------===//

BigInt absBig(BigInt x) { return x < 0 ? -x : x; }

BigInt gcdBig(BigInt a, BigInt b) {
    a = absBig(a);
    b = absBig(b);
    while (b != 0) {
        BigInt r = a % b;
        a = b;
        b = r;
    }
    return a;
}

BigInt lcmBig(const BigInt &a, const BigInt &b) {
    if (a == 0 || b == 0)
        return 0;
    return absBig((a / gcdBig(a, b)) * b);
}

BigInt powBig(BigInt base, unsigned long long exp) {
    BigInt result = 1;
    while (exp != 0) {
        if (exp & 1ULL)
            result *= base;
        exp >>= 1ULL;
        if (exp != 0)
            base *= base;
    }
    return result;
}

BigInt isqrtBig(const BigInt &n) {
    if (n <= 0)
        return 0;
    const unsigned bits = boost::multiprecision::msb(n) + 1;
    BigInt x = BigInt(1) << ((bits + 1) / 2);
    while (true) {
        BigInt y = (x + n / x) >> 1;
        if (y >= x)
            return x;
        x = y;
    }
}

bool exactSqrtBig(const BigInt &n, BigInt &root) {
    if (n < 0)
        return false;
    root = isqrtBig(n);
    return root * root == n;
}

BigInt integerNthRootFloor(const BigInt &n, unsigned q) {
    if (q == 0 || n <= 1)
        return n;
    if (q == 2)
        return isqrtBig(n);
    const unsigned bits = boost::multiprecision::msb(n) + 1;
    if (q >= bits)
        return 1;
    unsigned rootBits = (bits + q - 1) / q;
    BigInt lo = 1;
    BigInt hi = BigInt(1) << rootBits;
    while (lo < hi) {
        BigInt mid = (lo + hi + 1) >> 1;
        if (powBig(mid, q) <= n)
            lo = mid;
        else
            hi = mid - 1;
    }
    return lo;
}

bool exactNthRootBig(const BigInt &n, unsigned q, BigInt &root) {
    if (n < 0)
        return false;
    root = integerNthRootFloor(n, q);
    return powBig(root, q) == n;
}

struct Rat {
    BigInt n = 0;
    BigInt d = 1;

    Rat() = default;
    Rat(long long v) : n(v), d(1) {}
    Rat(const BigInt &nn, const BigInt &dd) : n(nn), d(dd) { normalize(); }
    explicit Rat(const BigInt &v) : n(v), d(1) {}

    void normalize() {
        if (d == 0)
            throw SympyError("division by zero");
        if (d < 0) {
            n = -n;
            d = -d;
        }
        if (n == 0) {
            d = 1;
            return;
        }
        BigInt g = gcdBig(n, d);
        n /= g;
        d /= g;
    }

    bool isZero() const { return n == 0; }
    bool isOne() const { return n == 1 && d == 1; }
    bool isInteger() const { return d == 1; }
    int sign() const { return n > 0 ? 1 : (n < 0 ? -1 : 0); }
};

Rat operator+(const Rat &a, const Rat &b) { return Rat(a.n * b.d + b.n * a.d, a.d * b.d); }
Rat operator-(const Rat &a, const Rat &b) { return Rat(a.n * b.d - b.n * a.d, a.d * b.d); }
Rat operator-(const Rat &a) { return Rat(-a.n, a.d); }
Rat operator*(const Rat &a, const Rat &b) { return Rat(a.n * b.n, a.d * b.d); }
Rat operator/(const Rat &a, const Rat &b) {
    if (b.n == 0)
        throw SympyError("division by zero");
    return Rat(a.n * b.d, a.d * b.n);
}
bool operator==(const Rat &a, const Rat &b) { return a.n == b.n && a.d == b.d; }

int compareRat(const Rat &a, const Rat &b) {
    const BigInt lhs = a.n * b.d;
    const BigInt rhs = b.n * a.d;
    if (lhs < rhs)
        return -1;
    if (lhs > rhs)
        return 1;
    return 0;
}

bool operator<(const Rat &a, const Rat &b) { return compareRat(a, b) < 0; }

