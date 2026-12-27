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

//===----------------------------------------------------------------------===//
// Expression factory helpers
//===----------------------------------------------------------------------===//

std::shared_ptr<Expr> makeNode(Kind kind) {
    auto e = std::make_shared<Expr>();
    e->kind = kind;
    return e;
}

ExprPtr integerNode(const BigInt &v) {
    auto e = std::make_shared<Expr>();
    e->kind = Kind::Integer;
    e->num = v;
    e->den = 1;
    return e;
}

ExprPtr rationalNode(BigInt n, BigInt d) {
    if (d == 0)
        throw SympyError("division by zero");
    if (d < 0) {
        n = -n;
        d = -d;
    }
    if (n == 0)
        return integerNode(0);
    BigInt g = gcdBig(n, d);
    n /= g;
    d /= g;
    if (d == 1)
        return integerNode(n);
    auto e = std::make_shared<Expr>();
    e->kind = Kind::Rational;
    e->num = n;
    e->den = d;
    return e;
}

ExprPtr symbolNode(const std::string &name) {
    auto e = std::make_shared<Expr>();
    e->kind = Kind::Symbol;
    e->name = name;
    return e;
}

ExprPtr constantNode(const std::string &name) {
    auto e = std::make_shared<Expr>();
    e->kind = Kind::Constant;
    e->name = name;
    return e;
}

bool numericRat(const ExprPtr &e, Rat &out) {
    if (!e)
        return false;
    if (e->kind == Kind::Integer) {
        out = Rat(e->num);
        return true;
    }
    if (e->kind == Kind::Rational) {
        out = Rat(e->num, e->den);
        return true;
    }
    return false;
}

bool asIntegerValue(const ExprPtr &e, BigInt &out) {
    Rat r;
    if (!numericRat(e, r) || !r.isInteger())
        return false;
    out = r.n;
    return true;
}

bool isNumberNode(const ExprPtr &e) {
    return e && (e->kind == Kind::Integer || e->kind == Kind::Rational);
}

//===----------------------------------------------------------------------===//
// Canonical ordering
//===----------------------------------------------------------------------===//

int functionPriority(const std::string &name) {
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

// Symbols, powers of symbols and their numeric multiples sort together
// (x, x**2, -y, y), mirroring SymPy's default_sort_key where Pow inherits
// the base class ordering and Mul(-1, y) sorts as y with coefficient -1.
bool symbolPowerKey(const ExprPtr &e, std::string &name, Rat &exponent,
                    Rat &coefficient) {
    if (e->kind == Kind::Symbol) {
        name = e->name;
        exponent = Rat(1);
        coefficient = Rat(1);
        return true;
    }
    if (e->kind == Kind::Pow && e->args[0]->kind == Kind::Symbol) {
        Rat er;
        if (numericRat(e->args[1], er)) {
            name = e->args[0]->name;
            exponent = er;
            coefficient = Rat(1);
            return true;
        }
    }
    if (e->kind == Kind::Mul && e->args.size() == 2 &&
        isNumberNode(e->args[0])) {
        Rat c;
        numericRat(e->args[0], c);
        const ExprPtr &rest = e->args[1];
        if (rest->kind == Kind::Symbol) {
            name = rest->name;
            exponent = Rat(1);
            coefficient = c;
            return true;
        }
        if (rest->kind == Kind::Pow && rest->args[0]->kind == Kind::Symbol) {
            Rat er;
            if (numericRat(rest->args[1], er)) {
                name = rest->args[0]->name;
                exponent = er;
                coefficient = c;
                return true;
            }
        }
    }
    return false;
}

int kindRank(const ExprPtr &e) {
    switch (e->kind) {
    case Kind::Integer:
    case Kind::Rational:
        return 0;
    case Kind::Constant:
        return 1;
    case Kind::Symbol:
        return 2;
    case Kind::Pow: {
        std::string n;
        Rat exp, c;
        if (symbolPowerKey(e, n, exp, c))
            return 2;
        return 5;
    }
    case Kind::Function:
        return 4;
    case Kind::Mul: {
        std::string n;
        Rat exp, c;
        if (symbolPowerKey(e, n, exp, c))
            return 2;
        return 3;
    }
    case Kind::Add:
        return 6;
    }
    return 7;
}

int compareExpr(const ExprPtr &a, const ExprPtr &b) {
    if (a.get() == b.get())
        return 0;
    if (!a)
        return -1;
    if (!b)
        return 1;

    const int ra = kindRank(a);
    const int rb = kindRank(b);
    if (ra != rb)
        return ra < rb ? -1 : 1;

    if (isNumberNode(a) && isNumberNode(b)) {
        Rat x, y;
        numericRat(a, x);
        numericRat(b, y);
        return compareRat(x, y);
    }

    if (ra == 2) {
        std::string an, bn;
        Rat ae, be, ac, bc;
        if (symbolPowerKey(a, an, ae, ac) && symbolPowerKey(b, bn, be, bc)) {
            if (an != bn)
                return an < bn ? -1 : 1;
            int ce = compareRat(ae, be);
            if (ce != 0)
                return ce;
            return compareRat(ac, bc);
        }
    }

    if (a->kind == Kind::Constant || a->kind == Kind::Symbol) {
        if (a->name != b->name)
            return a->name < b->name ? -1 : 1;
    }

    if (a->kind == Kind::Function && b->kind == Kind::Function) {
        const int pa = functionPriority(a->name);
        const int pb = functionPriority(b->name);
        if (pa != pb)
            return pa < pb ? -1 : 1;
        if (a->name != b->name)
            return a->name < b->name ? -1 : 1;
    }

    if (a->kind == Kind::Pow && b->kind == Kind::Pow) {
        int c = compareExpr(a->args[0], b->args[0]);
        if (c != 0)
            return c;
        return compareExpr(a->args[1], b->args[1]);
    }

    // Add terms are stored with the numeric constant first and symbolic
    // terms after it; SymPy compares sums starting from the leading symbolic
    // term, so compare in reverse (e.g. x + 2 sorts before 2*x + 1).
    if (a->kind == Kind::Add && b->kind == Kind::Add) {
        std::size_t ia = a->args.size();
        std::size_t ib = b->args.size();
        while (ia > 0 && ib > 0) {
            --ia;
            --ib;
            int c = compareExpr(a->args[ia], b->args[ib]);
            if (c != 0)
                return c;
        }
        if (a->args.size() != b->args.size())
            return a->args.size() < b->args.size() ? -1 : 1;
        return 0;
    }

    if (a->args.size() != b->args.size())
        return a->args.size() < b->args.size() ? -1 : 1;
    for (std::size_t i = 0; i < a->args.size(); ++i) {
        int c = compareExpr(a->args[i], b->args[i]);
        if (c != 0)
            return c;
    }
    return 0;
}

struct ExprLess {
    bool operator()(const ExprPtr &a, const ExprPtr &b) const {
        return compareExpr(a, b) < 0;
    }
};

