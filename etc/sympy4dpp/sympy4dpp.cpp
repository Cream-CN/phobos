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

// Forward declarations for mutually recursive canonicalization routines.
ExprPtr addImpl(std::vector<ExprPtr> terms);
ExprPtr mulImpl(std::vector<ExprPtr> factors);
ExprPtr powerImpl(const ExprPtr &base, const ExprPtr &exponent);
ExprPtr functionImpl(const std::string &name, const ExprPtr &arg);
ExprPtr expandImpl(const ExprPtr &e);
ExprPtr simplifyImpl(const ExprPtr &e);
ExprPtr factorImpl(const ExprPtr &e);
ExprPtr cancelImpl(const ExprPtr &e);

ExprPtr mulRaw(const std::vector<ExprPtr> &factors) {
    if (factors.empty())
        return integerNode(1);
    if (factors.size() == 1)
        return factors.front();
    auto e = makeNode(Kind::Mul);
    e->args = factors;
    return e;
}

ExprPtr powRaw(const ExprPtr &base, const ExprPtr &exponent) {
    auto e = makeNode(Kind::Pow);
    e->args = {base, exponent};
    return e;
}

ExprPtr buildMul(const Rat &coeffIn, std::vector<ExprPtr> factors) {
    Rat coeff = coeffIn;
    std::vector<ExprPtr> flat;
    for (const auto &f : factors) {
        if (!f)
            continue;
        if (isNumberNode(f)) {
            Rat r;
            numericRat(f, r);
            coeff = coeff * r;
            continue;
        }
        if (f->kind == Kind::Mul) {
            std::size_t start = 0;
            if (!f->args.empty() && isNumberNode(f->args[0])) {
                Rat r;
                numericRat(f->args[0], r);
                coeff = coeff * r;
                start = 1;
            }
            for (std::size_t i = start; i < f->args.size(); ++i)
                flat.push_back(f->args[i]);
        } else {
            flat.push_back(f);
        }
    }
    if (coeff.isZero())
        return integerNode(0);

    std::sort(flat.begin(), flat.end(), ExprLess());

    std::vector<ExprPtr> out;
    if (!coeff.isOne())
        out.push_back(rationalNode(coeff.n, coeff.d));
    for (const auto &f : flat)
        out.push_back(f);
    if (out.empty())
        return integerNode(1);
    if (out.size() == 1)
        return out.front();
    return mulRaw(out);
}

struct SplitTerm {
    Rat coeff;
    ExprPtr body; // null for pure numbers
};

SplitTerm splitCoeff(const ExprPtr &e) {
    if (isNumberNode(e)) {
        Rat r;
        numericRat(e, r);
        return {r, nullptr};
    }
    if (e->kind == Kind::Mul) {
        Rat r(1);
        std::size_t start = 0;
        if (!e->args.empty() && isNumberNode(e->args[0])) {
            numericRat(e->args[0], r);
            start = 1;
        }
        std::vector<ExprPtr> rest(e->args.begin() + static_cast<long>(start),
                                  e->args.end());
        if (rest.empty()) {
            Rat rv = r;
            return {rv, nullptr};
        }
        if (rest.size() == 1)
            return {r, rest.front()};
        return {r, mulRaw(rest)};
    }
    return {Rat(1), e};
}

ExprPtr buildTerm(const Rat &coeff, const ExprPtr &body) {
    if (coeff.isZero())
        return integerNode(0);
    if (!body)
        return rationalNode(coeff.n, coeff.d);
    if (coeff.isOne())
        return body;
    return buildMul(coeff, {body});
}

ExprPtr addImpl(std::vector<ExprPtr> terms) {
    std::vector<ExprPtr> flat;
    for (const auto &t : terms) {
        if (!t)
            continue;
        if (t->kind == Kind::Add) {
            for (const auto &a : t->args)
                flat.push_back(a);
        } else {
            flat.push_back(t);
        }
    }

    Rat numeric;
    std::map<ExprPtr, Rat, ExprLess> groups;
    for (const auto &t : flat) {
        SplitTerm s = splitCoeff(t);
        if (!s.body) {
            numeric = numeric + s.coeff;
        } else {
            auto it = groups.find(s.body);
            if (it == groups.end())
                groups.emplace(s.body, s.coeff);
            else
                it->second = it->second + s.coeff;
        }
    }

    std::vector<ExprPtr> out;
    if (!numeric.isZero())
        out.push_back(rationalNode(numeric.n, numeric.d));
    for (const auto &kv : groups) {
        if (!kv.second.isZero())
            out.push_back(buildTerm(kv.second, kv.first));
    }

    if (out.empty())
        return integerNode(0);
    if (out.size() == 1)
        return out.front();
    auto e = makeNode(Kind::Add);
    e->args = std::move(out);
    return e;
}

// Extract the max perfect square factor from a positive integer, limited to
// small trial factors followed by an integer square root check.
void extractSquareFactor(BigInt value, BigInt &outRoot, BigInt &outRem) {
    outRoot = 1;
    outRem = 1;
    BigInt n = value;
    if (n <= 0) {
        outRem = n;
        return;
    }

    for (unsigned p = 2; p <= 100000 && p <= 100000; ++p) {
        bool prime = true;
        for (unsigned q = 2; q * q <= p; ++q) {
            if (p % q == 0) {
                prime = false;
                break;
            }
        }
        if (!prime)
            continue;
        if (n % p != 0)
            continue;
        unsigned e = 0;
        while (n % p == 0) {
            n /= p;
            ++e;
        }
        for (unsigned i = 0; i < e / 2; ++i)
            outRoot *= p;
        for (unsigned i = 0; i < e % 2; ++i)
            outRem *= p;
    }

    BigInt r;
    if (n > 1 && exactSqrtBig(n, r)) {
        outRoot *= r;
    } else if (n > 1) {
        outRem *= n;
    }
}

ExprPtr sqrtPositiveRat(const Rat &base) {
    // sqrt(base) where base > 0, using sqrt(n/d) = sqrt(n*d)/d.
    const BigInt rad = absBig(base.n) * base.d;
    BigInt out, rem;
    extractSquareFactor(rad, out, rem);
    Rat coeff(out, base.d);
    if (rem == 1)
        return rationalNode(coeff.n, coeff.d);
    ExprPtr sqrtRem = powRaw(integerNode(rem), rationalNode(1, 2));
    if (coeff.isZero())
        return integerNode(0);
    if (coeff.isOne())
        return sqrtRem;
    return buildMul(coeff, {sqrtRem});
}

ExprPtr powerNumericRational(const Rat &base, const BigInt &en, const BigInt &ed) {
    if (ed == 0)
        throw SympyError("zero denominator in exponent");
    if (en == 0)
        return integerNode(1);
    if (base.isZero()) {
        if (en < 0)
            throw SympyError("division by zero (negative power of zero)");
        return integerNode(0);
    }
    if (base.isOne())
        return integerNode(1);

    if (ed == 1) {
        const BigInt ae = absBig(en);
        if (boost::multiprecision::msb(ae) > 24)
            throw SympyError("integer exponent too large");
        const unsigned long long e = ae.convert_to<unsigned long long>();
        Rat r(powBig(base.n, e), powBig(base.d, e));
        if (en < 0)
            r = Rat(r.d, r.n);
        return rationalNode(r.n, r.d);
    }

    // Negative radicands: handle square roots via the imaginary unit.
    if (base.n < 0) {
        if (ed == 2 && (en & 1) != 0) {
            Rat positive(-base.n, base.d);
            Rat expR(en, ed);
            ExprPtr posRoot = powerNumericRational(positive, en, ed);
            // I^en
            long long mod = (en % 4).convert_to<long long>();
            if (mod < 0)
                mod += 4;
            ExprPtr imag;
            if (mod == 1)
                imag = constantNode("I");
            else if (mod == 3)
                imag = integerNode(-1);
            else if (mod == 2)
                imag = integerNode(-1);
            else
                imag = integerNode(1);
            (void)expR;
            return buildMul(Rat(1), {imag, posRoot});
        }
        return powRaw(rationalNode(base.n, base.d),
                      rationalNode(en, ed));
    }

    // First see whether numerator and denominator are exact q-th powers.
    BigInt rn, rd;
    if (exactNthRootBig(base.n, ed.convert_to<unsigned>(), rn) &&
        exactNthRootBig(base.d, ed.convert_to<unsigned>(), rd)) {
        Rat root(rn, rd);
        return powerNumericRational(root, en, 1);
    }

    if (ed == 2) {
        // sqrt(n/d) = sqrt(n*d)/d, then pull out square factors.
        ExprPtr root = sqrtPositiveRat(base);
        if (en == 1)
            return root;
        if (en == -1) {
            // 1/sqrt(n/d) = sqrt(d/n) = sqrt(n*d)/n.
            return sqrtPositiveRat(Rat(base.d, base.n));
        }
        if (en < 0) {
            ExprPtr pos = powerNumericRational(base, -en, ed);
            return powerImpl(pos, integerNode(-1));
        }
        // base**(en/2) = base**(en/2 integer part) * (sqrt(base) if odd).
        BigInt half = en / 2;
        ExprPtr rationalPart = powerNumericRational(base, half, 1);
        if ((en & 1) == 0)
            return rationalPart;
        return mulImpl({rationalPart, root});
    }

    return powRaw(rationalNode(base.n, base.d), rationalNode(en, ed));
}

bool isImaginaryUnit(const ExprPtr &e) {
    return e && e->kind == Kind::Constant && e->name == "I";
}

ExprPtr powerImpl(const ExprPtr &base, const ExprPtr &exponent) {
    if (!base || !exponent)
        throw SympyError("null expression in power");
    if (isNumberNode(exponent)) {
        Rat er;
        numericRat(exponent, er);
        if (er.isZero())
            return integerNode(1);
        if (er.isOne())
            return base;

        bool baseIsNum = isNumberNode(base);
        Rat br;
        if (baseIsNum) {
            numericRat(base, br);
            return powerNumericRational(br, er.n, er.d);
        }

        if (isImaginaryUnit(base) && er.isInteger()) {
            long long mod = (er.n % 4).convert_to<long long>();
            if (mod < 0)
                mod += 4;
            if (mod == 0)
                return integerNode(1);
            if (mod == 1)
                return constantNode("I");
            if (mod == 2)
                return integerNode(-1);
            return buildMul(Rat(-1), {constantNode("I")});
        }

        if (base->kind == Kind::Integer) {
            return powerNumericRational(Rat(base->num), er.n, er.d);
        }

        if (er.isInteger()) {
            if (base->kind == Kind::Mul) {
                std::vector<ExprPtr> parts;
                for (const auto &f : base->args)
                    parts.push_back(powerImpl(f, exponent));
                return mulImpl(parts);
            }
            if (base->kind == Kind::Pow) {
                ExprPtr innerBase = base->args[0];
                ExprPtr innerExp = base->args[1];
                ExprPtr newExp = mulImpl({innerExp, exponent});
                return powerImpl(innerBase, newExp);
            }
        }
    } else {
        if (isNumberNode(base)) {
            Rat br;
            numericRat(base, br);
            if (br.isOne())
                return integerNode(1);
            if (br.isZero())
                return integerNode(0);
        }
    }

    return powRaw(base, exponent);
}

ExprPtr functionImpl(const std::string &rawName, const ExprPtr &arg) {
    if (!arg)
        throw SympyError("null function argument");

    std::string name = rawName;
    if (name == "ln" || name == "ln_")
        name = "log";
    if (name == "sqrt")
        return powerImpl(arg, rationalNode(1, 2));

    if (isNumberNode(arg)) {
        Rat r;
        numericRat(arg, r);
        if (name == "sin" && r.isZero())
            return integerNode(0);
        if (name == "tan" && r.isZero())
            return integerNode(0);
        if (name == "cos" && r.isZero())
            return integerNode(1);
        if (name == "exp" && r.isZero())
            return integerNode(1);
        if (name == "log" && r.isOne())
            return integerNode(0);
        if (name == "abs") {
            if (r.sign() < 0)
                return rationalNode(-r.n, r.d);
            return rationalNode(r.n, r.d);
        }
        if (r.sign() < 0) {
            ExprPtr posArg = rationalNode(-r.n, r.d);
            if (name == "sin" || name == "tan")
                return buildMul(Rat(-1), {functionImpl(name, posArg)});
            if (name == "cos" || name == "abs")
                return functionImpl(name, posArg);
        }
    }

    // Even/odd symmetry for symbolic negative arguments: sin(-x) -> -sin(x),
    // cos(-x) -> cos(x), tan(-x) -> -tan(x).
    if (name == "sin" || name == "cos" || name == "tan") {
        SplitTerm argSplit = splitCoeff(arg);
        if (argSplit.coeff.sign() < 0) {
            ExprPtr posArg = buildTerm(-argSplit.coeff, argSplit.body);
            ExprPtr folded = functionImpl(name, posArg);
            if (name == "cos")
                return folded;
            return buildMul(Rat(-1), {folded});
        }
    }

    if (name == "log" && arg->kind == Kind::Constant && arg->name == "E")
        return integerNode(1);
    if (name == "exp" && arg->kind == Kind::Function && arg->name == "log" &&
        arg->args.size() == 1)
        return arg->args[0];

    // Exact trigonometric values for rational multiples of pi.
    if ((name == "sin" || name == "cos" || name == "tan") &&
        arg->kind != Kind::Add) {
        Rat k(0);
        bool isPiMultiple = false;
        if (arg->kind == Kind::Constant && arg->name == "pi") {
            k = Rat(1);
            isPiMultiple = true;
        } else if (arg->kind == Kind::Mul) {
            Rat c(1);
            bool onlyPi = false;
            std::size_t start = 0;
            if (!arg->args.empty() && isNumberNode(arg->args[0])) {
                numericRat(arg->args[0], c);
                start = 1;
            }
            if (arg->args.size() == start + 1 &&
                arg->args[start]->kind == Kind::Constant &&
                arg->args[start]->name == "pi") {
                k = c;
                onlyPi = true;
            }
            isPiMultiple = onlyPi;
        }
        if (isPiMultiple) {
            // Reduce k modulo 2 so that k lies in [0, 2).
            Rat reduced = k - Rat(2) * Rat((k / Rat(2)).n / (k / Rat(2)).d);
            if (reduced.sign() < 0)
                reduced = reduced + Rat(2);
            if (reduced.n >= 2 * reduced.d)
                reduced = reduced - Rat(2);
            auto isMultiple = [](const BigInt &a, const BigInt &b) { return a % b == 0; };

            auto sqrtMul = [&](long long num, long long den, long long rad) -> ExprPtr {
                return buildMul(Rat(num, den),
                                {powRaw(integerNode(rad), rationalNode(1, 2))});
            };
            auto sinValue = [&](const Rat &r) -> ExprPtr {
                const BigInt &p = r.n;
                const BigInt &q = r.d;
                if (p == 0 || p == q || p == 2 * q)
                    return integerNode(0);
                if (q == 1)
                    return integerNode(0);
                if (!isMultiple(p * 12, q))
                    return nullptr;
                const int idx = static_cast<int>(((p * 12) / q).convert_to<int>()) % 24;
                // Common angles whose sine is expressible with square roots.
                switch (idx) {
                case 0: return integerNode(0);                 // 0
                case 2: return rationalNode(1, 2);             // pi/6
                case 3: return sqrtMul(1, 2, 2);               // pi/4
                case 4: return sqrtMul(1, 2, 3);               // pi/3
                case 6: return integerNode(1);                 // pi/2
                case 8: return sqrtMul(1, 2, 3);               // 2pi/3
                case 9: return sqrtMul(1, 2, 2);               // 3pi/4
                case 10: return rationalNode(1, 2);            // 5pi/6
                case 12: return integerNode(0);                // pi
                case 14: return rationalNode(-1, 2);           // 7pi/6
                case 15: return sqrtMul(-1, 2, 2);             // 5pi/4
                case 16: return sqrtMul(-1, 2, 3);             // 4pi/3
                case 18: return integerNode(-1);               // 3pi/2
                case 20: return sqrtMul(-1, 2, 3);             // 5pi/3
                case 21: return sqrtMul(-1, 2, 2);             // 7pi/4
                case 22: return rationalNode(-1, 2);           // 11pi/6
                default:
                    return nullptr;
                }
            };
            auto cosValue = [&](const Rat &r) -> ExprPtr {
                return sinValue(r + Rat(1, 2));
            };
            if (name == "sin") {
                if (ExprPtr v = sinValue(reduced))
                    return v;
            } else if (name == "cos") {
                if (ExprPtr v = cosValue(reduced))
                    return v;
            } else if (name == "tan") {
                ExprPtr s = sinValue(reduced);
                ExprPtr c = cosValue(reduced);
                Rat cn;
                if (s && c && numericRat(c, cn) && !cn.isZero())
                    return div(s, c);
                // tan(pi/4) etc. when cosine is not rational: use s/c when both
                // are exact square-root expressions.
                if (s && c)
                    return simplifyImpl(div(s, c));
            }
        }
    }

    auto e = makeNode(Kind::Function);
    e->name = name;
    e->args = {arg};
    return e;
}

//===----------------------------------------------------------------------===//
// Public basic constructors
//===----------------------------------------------------------------------===//

} // namespace

ExprPtr integer(long long value) { return integerNode(BigInt(value)); }

ExprPtr integer(const BigInt &value) { return integerNode(value); }

ExprPtr integer(const std::string &decimal) {
    const std::string s = decimal;
    std::size_t pos = 0;
    while (pos < s.size() && std::isspace(static_cast<unsigned char>(s[pos])))
        ++pos;
    if (pos == s.size())
        throw SympyError("empty integer literal");
    bool neg = false;
    if (s[pos] == '+' || s[pos] == '-') {
        neg = s[pos] == '-';
        ++pos;
    }
    BigInt value = 0;
    bool any = false;
    for (; pos < s.size(); ++pos) {
        if (!std::isdigit(static_cast<unsigned char>(s[pos])))
            throw SympyError("invalid integer literal: `" + decimal + "`");
        value *= 10;
        value += s[pos] - '0';
        any = true;
    }
    if (!any)
        throw SympyError("invalid integer literal: `" + decimal + "`");
    return integerNode(neg ? -value : value);
}

ExprPtr rational(long long numerator, long long denominator) {
    return rationalNode(BigInt(numerator), BigInt(denominator));
}

ExprPtr rational(const BigInt &numerator, const BigInt &denominator) {
    return rationalNode(numerator, denominator);
}

ExprPtr rational(const std::string &numerator, const std::string &denominator) {
    BigInt n = integer(numerator)->num;
    BigInt d = integer(denominator)->num;
    return rationalNode(n, d);
}

ExprPtr symbol(const std::string &name) {
    if (name.empty())
        throw SympyError("symbol name must not be empty");
    if (name == "pi" || name == "E" || name == "I")
        return constantNode(name);
    return symbolNode(name);
}

ExprPtr constant(const std::string &name) {
    if (name != "pi" && name != "E" && name != "I")
        throw SympyError("unknown constant `" + name + "`");
    return constantNode(name);
}

ExprPtr add(const ExprPtr &a, const ExprPtr &b) { return addImpl({a, b}); }

ExprPtr add(const std::vector<ExprPtr> &terms) { return addImpl(terms); }

ExprPtr add(std::initializer_list<ExprPtr> terms) {
    return addImpl(std::vector<ExprPtr>(terms));
}

ExprPtr mul(const ExprPtr &a, const ExprPtr &b) { return mulImpl({a, b}); }

ExprPtr mul(const std::vector<ExprPtr> &factors) { return mulImpl(factors); }

ExprPtr mul(std::initializer_list<ExprPtr> factors) {
    return mulImpl(std::vector<ExprPtr>(factors));
}

ExprPtr pow(const ExprPtr &base, const ExprPtr &exponent) {
    return powerImpl(base, exponent);
}

ExprPtr pow(const ExprPtr &base, long long exponent) {
    return powerImpl(base, integerNode(BigInt(exponent)));
}

ExprPtr neg(const ExprPtr &a) {
    if (a->kind == Kind::Add) {
        std::vector<ExprPtr> out;
        for (const auto &t : a->args)
            out.push_back(neg(t));
        return addImpl(out);
    }
    return buildMul(Rat(-1), {a});
}

ExprPtr sub(const ExprPtr &a, const ExprPtr &b) { return addImpl({a, neg(b)}); }

ExprPtr div(const ExprPtr &a, const ExprPtr &b) {
    return mulImpl({a, powerImpl(b, integerNode(-1))});
}

ExprPtr function(const std::string &name, const ExprPtr &arg) {
    return functionImpl(name, arg);
}

//===----------------------------------------------------------------------===//
// Internal mulImpl (needs powerImpl declared)
//===----------------------------------------------------------------------===//

namespace {

ExprPtr mulImpl(std::vector<ExprPtr> factors) {
    std::vector<ExprPtr> flat;
    for (const auto &f : factors) {
        if (!f)
            continue;
        if (f->kind == Kind::Mul) {
            for (const auto &a : f->args)
                flat.push_back(a);
        } else {
            flat.push_back(f);
        }
    }

    Rat coeff(1);
    std::map<ExprPtr, ExprPtr, ExprLess> powers;
    for (const auto &f : flat) {
        if (isNumberNode(f)) {
            Rat r;
            numericRat(f, r);
            coeff = coeff * r;
            continue;
        }
        ExprPtr base = f;
        ExprPtr exponent = integerNode(1);
        if (f->kind == Kind::Pow) {
            base = f->args[0];
            exponent = f->args[1];
        }
        auto it = powers.find(base);
        if (it == powers.end())
            powers.emplace(base, exponent);
        else
            it->second = addImpl({it->second, exponent});
    }

    if (coeff.isZero())
        return integerNode(0);

    std::vector<ExprPtr> outFactors;
    for (const auto &kv : powers) {
        if (isNumberNode(kv.second)) {
            Rat er;
            numericRat(kv.second, er);
            if (er.isZero())
                continue;
            if (er.isOne()) {
                outFactors.push_back(kv.first);
                continue;
            }
        }
        outFactors.push_back(powerImpl(kv.first, kv.second));
    }
    std::sort(outFactors.begin(), outFactors.end(), ExprLess());
    // SymPy distributes a purely numeric coefficient over a single sum
    // factor: 2*(x + 1) -> 2*x + 2, while x*(y + 1) stays factored.
    if (!coeff.isOne() && outFactors.size() == 1 &&
        outFactors[0]->kind == Kind::Add) {
        std::vector<ExprPtr> terms;
        terms.reserve(outFactors[0]->args.size());
        ExprPtr c = rationalNode(coeff.n, coeff.d);
        for (const auto &t : outFactors[0]->args)
            terms.push_back(mulImpl({c, t}));
        return addImpl(terms);
    }
    return buildMul(coeff, outFactors);
}

} // namespace

//===----------------------------------------------------------------------===//
// Inspection
//===----------------------------------------------------------------------===//

bool equals(const ExprPtr &a, const ExprPtr &b) {
    return compareExpr(a, b) == 0;
}

bool isNumber(const ExprPtr &e) { return isNumberNode(e); }

bool isInteger(const ExprPtr &e) {
    return e && e->kind == Kind::Integer;
}

bool isRational(const ExprPtr &e) {
    return e && (e->kind == Kind::Integer || e->kind == Kind::Rational);
}

bool asInteger(const ExprPtr &e, BigInt &out) { return asIntegerValue(e, out); }

bool asRational(const ExprPtr &e, BigInt &num, BigInt &den) {
    Rat r;
    if (!numericRat(e, r))
        return false;
    num = r.n;
    den = r.d;
    return true;
}

bool hasSymbol(const ExprPtr &e, const std::string &name) {
    if (!e)
        return false;
    if (e->kind == Kind::Symbol)
        return e->name == name;
    for (const auto &a : e->args)
        if (hasSymbol(a, name))
            return true;
    return false;
}

namespace {

bool containsExpr(const ExprPtr &e, const ExprPtr &needle) {
    if (!e)
        return false;
    if (equals(e, needle))
        return true;
    for (const auto &a : e->args)
        if (containsExpr(a, needle))
            return true;
    return false;
}

void collectFreeSymbols(const ExprPtr &e, std::set<std::string> &out) {
    if (!e)
        return;
    if (e->kind == Kind::Symbol) {
        out.insert(e->name);
        return;
    }
    for (const auto &a : e->args)
        collectFreeSymbols(a, out);
}

} // namespace

std::vector<std::string> freeSymbols(const ExprPtr &e) {
    std::set<std::string> names;
    collectFreeSymbols(e, names);
    return std::vector<std::string>(names.begin(), names.end());
}

bool isConstant(const ExprPtr &e) {
    if (e->kind == Kind::Symbol)
        return false;
    for (const auto &a : e->args)
        if (!isConstant(a))
            return false;
    return true;
}

//===----------------------------------------------------------------------===//
// Printer
//===----------------------------------------------------------------------===//

namespace {

int displayTermDegree(const ExprPtr &e);

int factorDegree(const ExprPtr &e) {
    if (!e)
        return 0;
    if (e->kind == Kind::Pow) {
        Rat r;
        if (numericRat(e->args[1], r) && r.isInteger() && r.n > 0) {
            BigInt n = r.n;
            if (n > 1000000)
                return 1000000;
            int inner = factorDegree(e->args[0]);
            if (inner > 0)
                return inner * n.convert_to<int>();
        }
    }
    if (e->kind == Kind::Mul) {
        int total = 0;
        for (const auto &a : e->args)
            total += factorDegree(a);
        return total;
    }
    if (e->kind == Kind::Symbol)
        return 1;
    if (e->kind == Kind::Add) {
        int best = 0;
        for (const auto &a : e->args)
            best = std::max(best, factorDegree(a));
        return best;
    }
    return 0;
}

int displayTermDegree(const ExprPtr &e) {
    return factorDegree(e);
}

std::string render(const ExprPtr &e, int parentPrec);

std::string renderNumber(const ExprPtr &e) {
    if (e->kind == Kind::Integer)
        return e->num.str();
    std::string out;
    if (e->num < 0) {
        out += "-";
        out += absBig(e->num).str();
    } else {
        out += e->num.str();
    }
    out += "/";
    out += e->den.str();
    return out;
}

bool isNegativePowFactor(const ExprPtr &f, ExprPtr &invBase, ExprPtr &invExp) {
    if (f->kind != Kind::Pow)
        return false;
    Rat er;
    if (numericRat(f->args[1], er)) {
        if (er.sign() < 0) {
            invBase = f->args[0];
            Rat pos(-er.n, er.d);
            if (pos.isOne())
                invExp = nullptr;
            else
                invExp = rationalNode(pos.n, pos.d);
            return true;
        }
    } else if (f->args[1]->kind == Kind::Mul) {
        // e.g. x**(-a): treat as denominator with exponent a if leading sign is -1.
        SplitTerm s = splitCoeff(f->args[1]);
        if (s.coeff.sign() < 0) {
            invBase = f->args[0];
            Rat pos(-s.coeff.n, s.coeff.d);
            if (!s.body) {
                invExp = pos.isOne() ? nullptr : rationalNode(pos.n, pos.d);
            } else {
                ExprPtr newExp = buildTerm(pos, s.body);
                invExp = newExp;
            }
            return true;
        }
    }
    return false;
}

std::vector<std::pair<std::string, int>> monomialKey(const ExprPtr &e) {
    std::map<std::string, int> acc;
    std::vector<ExprPtr> factors;
    if (e->kind == Kind::Mul)
        factors = e->args;
    else
        factors.push_back(e);
    for (const auto &f : factors) {
        if (isNumberNode(f))
            continue;
        if (f->kind == Kind::Symbol || f->kind == Kind::Constant) {
            acc[f->name] += 1;
            continue;
        }
        if (f->kind == Kind::Pow) {
            BigInt n;
            if (asIntegerValue(f->args[1], n) && n > 0) {
                auto inner = monomialKey(f->args[0]);
                if (inner.size() == 1) {
                    acc[inner[0].first] += inner[0].second * n.convert_to<int>();
                    continue;
                }
            }
        }
        if (f->kind == Kind::Function) {
            acc[f->name] += 1;
            continue;
        }
        acc[str(f)] += 1;
    }
    return std::vector<std::pair<std::string, int>>(acc.begin(), acc.end());
}

bool monomialLess(const ExprPtr &a, const ExprPtr &b) {
    auto ka = monomialKey(a);
    auto kb = monomialKey(b);
    for (std::size_t i = 0; i < ka.size() && i < kb.size(); ++i) {
        if (ka[i].first != kb[i].first)
            return ka[i].first < kb[i].first;
        if (ka[i].second != kb[i].second)
            return ka[i].second > kb[i].second;
    }
    if (ka.size() != kb.size())
        return ka.size() < kb.size();
    return compareExpr(a, b) < 0;
}

std::string renderAdd(const ExprPtr &e) {
    struct Item {
        ExprPtr term;
        Rat coeff;
        ExprPtr body;
        int degree;
    };

    std::vector<Item> items;
    Rat numeric;
    for (const auto &t : e->args) {
        SplitTerm s = splitCoeff(t);
        if (!s.body) {
            numeric = numeric + s.coeff;
            continue;
        }
        Item it;
        it.term = t;
        it.coeff = s.coeff;
        it.body = s.body;
        it.degree = displayTermDegree(s.body);
        items.push_back(it);
    }

    // Sort non-constant terms: higher total degree first, then by monomial
    // variable ordering (x^2, x*y, y^2) for polynomial-like expressions.
    std::sort(items.begin(), items.end(), [](const Item &a, const Item &b) {
        if (a.degree != b.degree)
            return a.degree > b.degree;
        if (monomialLess(a.body, b.body))
            return true;
        if (monomialLess(b.body, a.body))
            return false;
        return a.coeff.sign() > b.coeff.sign();
    });

    bool constantFirst = false;
    if (!numeric.isZero() && numeric.sign() > 0 && !items.empty()) {
        bool allNegative = true;
        for (const auto &it : items)
            if (it.coeff.sign() >= 0)
                allNegative = false;
        constantFirst = allNegative;
    }

    std::string out;
    auto appendSigned = [&](const std::string &text, bool negative,
                            bool &first) {
        if (first) {
            if (negative)
                out += "-";
            out += text;
            first = false;
        } else {
            out += negative ? " - " : " + ";
            out += text;
        }
    };

    auto renderItem = [&](const Item &it) -> std::string {
        Rat absCoeff = it.coeff.sign() < 0 ? -it.coeff : it.coeff;
        if (absCoeff.isOne()) {
            if (it.body->kind == Kind::Add)
                return "(" + render(it.body, 0) + ")";
            return render(it.body, 2);
        }
        return render(buildTerm(absCoeff, it.body), 2);
    };

    bool first = true;
    if (constantFirst) {
        Rat absN = numeric.sign() < 0 ? -numeric : numeric;
        appendSigned(renderNumber(rationalNode(absN.n, absN.d)), false, first);
        for (const auto &it : items)
            appendSigned(renderItem(it), it.coeff.sign() < 0, first);
        return out;
    }

    for (const auto &it : items)
        appendSigned(renderItem(it), it.coeff.sign() < 0, first);

    if (!numeric.isZero()) {
        Rat absN = numeric.sign() < 0 ? -numeric : numeric;
        appendSigned(renderNumber(rationalNode(absN.n, absN.d)),
                     numeric.sign() < 0, first);
    }
    return out;
}

std::string renderMul(const ExprPtr &e) {
    Rat coeff(1);
    std::size_t start = 0;
    if (!e->args.empty() && isNumberNode(e->args[0])) {
        numericRat(e->args[0], coeff);
        start = 1;
    }

    std::vector<ExprPtr> numFactors;
    std::vector<ExprPtr> denFactors;
    for (std::size_t i = start; i < e->args.size(); ++i) {
        const ExprPtr &f = e->args[i];
        ExprPtr invBase, invExp;
        if (isNegativePowFactor(f, invBase, invExp)) {
            if (!invExp)
                denFactors.push_back(invBase);
            else
                denFactors.push_back(powRaw(invBase, invExp));
        } else {
            numFactors.push_back(f);
        }
    }

    bool negative = coeff.sign() < 0;
    Rat absCoeff = negative ? -coeff : coeff;

    std::vector<std::string> numParts;
    if (absCoeff.n != 1 || numFactors.empty()) {
        // Only show numerator integer when it is not 1, or there is nothing else.
        if (!(absCoeff.n == 1 && !numFactors.empty()))
            numParts.push_back(absCoeff.n.str());
    }
    for (const auto &f : numFactors) {
        std::string s = render(f, 2);
        if (f->kind == Kind::Add)
            s = "(" + s + ")";
        numParts.push_back(s);
    }
    if (numParts.empty())
        numParts.push_back("1");

    std::vector<std::string> denParts;
    if (absCoeff.d != 1)
        denParts.push_back(absCoeff.d.str());
    for (const auto &f : denFactors) {
        std::string s = render(f, 3);
        if (f->kind == Kind::Add || f->kind == Kind::Mul)
            s = "(" + s + ")";
        denParts.push_back(s);
    }

    std::string numStr;
    for (std::size_t i = 0; i < numParts.size(); ++i) {
        if (i)
            numStr += "*";
        numStr += numParts[i];
    }

    std::string out;
    if (negative)
        out += "-";
    out += numStr;
    if (!denParts.empty()) {
        std::string denStr;
        for (std::size_t i = 0; i < denParts.size(); ++i) {
            if (i)
                denStr += "*";
            denStr += denParts[i];
        }
        out += "/";
        if (denParts.size() > 1 || denStr.find('+') != std::string::npos ||
            denStr.find(' ') != std::string::npos)
            out += "(" + denStr + ")";
        else if (numParts.size() > 1 && denStr.find('*') != std::string::npos)
            out += "(" + denStr + ")";
        else
            out += denStr;
    }
    return out;
}

std::string renderPow(const ExprPtr &e) {
    const ExprPtr &base = e->args[0];
    const ExprPtr &exp = e->args[1];

    Rat er;
    bool expNumeric = numericRat(exp, er);

    if (expNumeric && er.d == 2 && er.n == 1) {
        return "sqrt(" + render(base, 0) + ")";
    }
    if (expNumeric && er.d == 2 && er.n == -1) {
        return "1/sqrt(" + render(base, 0) + ")";
    }
    if (expNumeric && er.isInteger() && er.n == -1) {
        std::string b = render(base, 4);
        if (base->kind == Kind::Add || base->kind == Kind::Mul)
            b = "(" + b + ")";
        return "1/" + b;
    }

    std::string b = render(base, 4);
    if (base->kind == Kind::Add || base->kind == Kind::Mul ||
        (base->kind == Kind::Integer && base->num < 0) ||
        (base->kind == Kind::Rational && base->num < 0) ||
        base->kind == Kind::Pow)
        b = "(" + b + ")";

    std::string es;
    if (isNumberNode(exp)) {
        es = renderNumber(exp);
        if (exp->kind == Kind::Rational)
            es = "(" + es + ")";
        else if (exp->kind == Kind::Integer && exp->num < 0)
            es = "(" + es + ")";
    } else {
        es = render(exp, 0);
        if (exp->kind == Kind::Add || exp->kind == Kind::Mul)
            es = "(" + es + ")";
    }
    return b + "**" + es;
}

std::string render(const ExprPtr &e, int parentPrec) {
    (void)parentPrec;
    if (!e)
        return "<null>";
    std::string out;
    switch (e->kind) {
    case Kind::Integer:
    case Kind::Rational:
        out = renderNumber(e);
        break;
    case Kind::Symbol:
    case Kind::Constant:
        out = e->name;
        break;
    case Kind::Add:
        out = renderAdd(e);
        break;
    case Kind::Mul:
        out = renderMul(e);
        break;
    case Kind::Pow:
        out = renderPow(e);
        break;
    case Kind::Function: {
        out = e->name + "(";
        for (std::size_t i = 0; i < e->args.size(); ++i) {
            if (i)
                out += ", ";
            out += render(e->args[i], 0);
        }
        out += ")";
        break;
    }
    }
    return out;
}

} // namespace

std::string str(const ExprPtr &e) { return render(e, 0); }

//===----------------------------------------------------------------------===//
// Parser
//===----------------------------------------------------------------------===//

namespace {

enum class TokType {
    Number,
    Ident,
    Plus,
    Minus,
    Star,
    Slash,
    Pow,
    LParen,
    RParen,
    Comma,
    End,
};

struct Token {
    TokType type;
    std::string text;
    std::size_t pos;
};

std::vector<Token> tokenize(const std::string &text) {
    std::vector<Token> toks;
    std::size_t i = 0;
    while (i < text.size()) {
        unsigned char c = static_cast<unsigned char>(text[i]);
        if (std::isspace(c)) {
            ++i;
            continue;
        }
        if (std::isdigit(c) || (c == '.' && i + 1 < text.size() &&
                                std::isdigit(static_cast<unsigned char>(text[i + 1])))) {
            const std::size_t start = i;
            while (i < text.size() && std::isdigit(static_cast<unsigned char>(text[i])))
                ++i;
            if (i < text.size() && text[i] == '.') {
                ++i;
                while (i < text.size() &&
                       std::isdigit(static_cast<unsigned char>(text[i])))
                    ++i;
            }
            toks.push_back({TokType::Number, text.substr(start, i - start), start});
            continue;
        }
        if (std::isalpha(c) || c == '_') {
            const std::size_t start = i;
            ++i;
            while (i < text.size() &&
                   (std::isalnum(static_cast<unsigned char>(text[i])) ||
                    text[i] == '_'))
                ++i;
            toks.push_back({TokType::Ident, text.substr(start, i - start), start});
            continue;
        }
        if (c == '*') {
            if (i + 1 < text.size() && text[i + 1] == '*') {
                toks.push_back({TokType::Pow, "**", i});
                i += 2;
            } else {
                toks.push_back({TokType::Star, "*", i});
                ++i;
            }
            continue;
        }
        if (c == '^') {
            toks.push_back({TokType::Pow, "^", i});
            ++i;
            continue;
        }
        if (c == '+') {
            toks.push_back({TokType::Plus, "+", i});
            ++i;
            continue;
        }
        if (c == '-') {
            toks.push_back({TokType::Minus, "-", i});
            ++i;
            continue;
        }
        if (c == '/') {
            toks.push_back({TokType::Slash, "/", i});
            ++i;
            continue;
        }
        if (c == '(') {
            toks.push_back({TokType::LParen, "(", i});
            ++i;
            continue;
        }
        if (c == ')') {
            toks.push_back({TokType::RParen, ")", i});
            ++i;
            continue;
        }
        if (c == ',') {
            toks.push_back({TokType::Comma, ",", i});
            ++i;
            continue;
        }
        throw ParseError(std::string("unexpected character `") + text[i] + "`", i);
    }
    toks.push_back({TokType::End, "", text.size()});
    return toks;
}

ExprPtr parseDecimalLiteral(const std::string &text, std::size_t pos) {
    const std::size_t dot = text.find('.');
    if (dot == std::string::npos)
        return integer(text);
    std::string whole = text.substr(0, dot);
    std::string frac = text.substr(dot + 1);
    if (whole.empty())
        whole = "0";
    if (frac.empty())
        return integer(whole);
    BigInt n = 0;
    for (char c : whole) {
        if (!std::isdigit(static_cast<unsigned char>(c)))
            throw ParseError("invalid number", pos);
        n *= 10;
        n += c - '0';
    }
    BigInt scale = 1;
    for (char c : frac) {
        if (!std::isdigit(static_cast<unsigned char>(c)))
            throw ParseError("invalid number", pos);
        n *= 10;
        n += c - '0';
        scale *= 10;
    }
    return rationalNode(n, scale);
}

class Parser {
public:
    explicit Parser(std::vector<Token> tokens) : toks_(std::move(tokens)) {}

    ExprPtr parse() {
        ExprPtr e = parseExpr();
        if (peek().type != TokType::End)
            throw ParseError("unexpected token `" + peek().text + "`", peek().pos);
        return e;
    }

private:
    const Token &peek(std::size_t offset = 0) const {
        std::size_t i = pos_ + offset;
        if (i >= toks_.size())
            return toks_.back();
        return toks_[i];
    }
    Token take() {
        Token t = peek();
        if (pos_ < toks_.size())
            ++pos_;
        return t;
    }
    bool match(TokType t) {
        if (peek().type == t) {
            ++pos_;
            return true;
        }
        return false;
    }

    ExprPtr parseExpr() {
        ExprPtr left = parseTerm();
        while (peek().type == TokType::Plus || peek().type == TokType::Minus) {
            TokType t = take().type;
            ExprPtr right = parseTerm();
            left = t == TokType::Plus ? addImpl({left, right})
                                      : addImpl({left, neg(right)});
        }
        return left;
    }

    bool startsImplicitFactor() const {
        const TokType t = peek().type;
        return t == TokType::Number || t == TokType::Ident ||
               t == TokType::LParen;
    }

    ExprPtr parseTerm() {
        ExprPtr left = parseUnary();
        while (true) {
            if (match(TokType::Star)) {
                left = mulImpl({left, parseUnary()});
            } else if (match(TokType::Slash)) {
                left = mulImpl({left, powerImpl(parseUnary(), integerNode(-1))});
            } else if (startsImplicitFactor()) {
                left = mulImpl({left, parseUnary()});
            } else {
                break;
            }
        }
        return left;
    }

    ExprPtr parseUnary() {
        if (match(TokType::Plus))
            return parseUnary();
        if (match(TokType::Minus))
            return neg(parseUnary());
        return parsePower();
    }

    ExprPtr parsePower() {
        ExprPtr base = parsePrimary();
        if (match(TokType::Pow)) {
            ExprPtr exponent = parseUnary();
            return powerImpl(base, exponent);
        }
        return base;
    }

    ExprPtr parsePrimary() {
        Token t = peek();
        if (t.type == TokType::Number) {
            take();
            return parseDecimalLiteral(t.text, t.pos);
        }
        if (t.type == TokType::Ident) {
            take();
            if (match(TokType::LParen)) {
                std::vector<ExprPtr> args;
                if (peek().type != TokType::RParen) {
                    while (true) {
                        args.push_back(parseExpr());
                        if (!match(TokType::Comma))
                            break;
                    }
                }
                if (!match(TokType::RParen))
                    throw ParseError("expected `)` after function arguments", peek().pos);

                if (t.text == "Rational") {
                    if (args.size() != 2)
                        throw ParseError("Rational expects two arguments", t.pos);
                    BigInt n, d;
                    if (!asIntegerValue(args[0], n) || !asIntegerValue(args[1], d))
                        throw ParseError("Rational arguments must be integers", t.pos);
                    return rationalNode(n, d);
                }
                if ((t.text == "sqrt" || t.text == "sin" || t.text == "cos" ||
                     t.text == "tan" || t.text == "exp" || t.text == "log" ||
                     t.text == "ln" || t.text == "abs") &&
                    args.size() != 1)
                    throw ParseError(t.text + " expects one argument", t.pos);
                if (args.size() == 1)
                    return functionImpl(t.text, args[0]);
                if (args.empty())
                    throw ParseError("function call requires an argument", t.pos);
                // General n-ary function node.
                auto e = makeNode(Kind::Function);
                e->name = t.text;
                e->args = args;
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
        if (match(TokType::LParen)) {
            ExprPtr inner = parseExpr();
            if (!match(TokType::RParen))
                throw ParseError("expected `)`", peek().pos);
            return inner;
        }
        throw ParseError("unexpected token `" + t.text + "`", t.pos);
    }

    std::vector<Token> toks_;
    std::size_t pos_ = 0;
};

} // namespace

ExprPtr parse(const std::string &text) {
    Parser parser(tokenize(text));
    return parser.parse();
}

//===----------------------------------------------------------------------===//
// Expansion
//===----------------------------------------------------------------------===//

namespace {

ExprPtr expandProduct(const ExprPtr &a, const ExprPtr &b) {
    if ((isInteger(a) && a->num == 0) || (isInteger(b) && b->num == 0))
        return integerNode(0);
    const std::vector<ExprPtr> aTerms =
        a->kind == Kind::Add ? a->args : std::vector<ExprPtr>{a};
    const std::vector<ExprPtr> bTerms =
        b->kind == Kind::Add ? b->args : std::vector<ExprPtr>{b};
    std::vector<ExprPtr> out;
    out.reserve(aTerms.size() * bTerms.size());
    for (const auto &x : aTerms)
        for (const auto &y : bTerms)
            out.push_back(mulImpl({x, y}));
    return addImpl(out);
}

ExprPtr expandIntegerPower(const ExprPtr &base, unsigned long long n) {
    ExprPtr result = integerNode(1);
    ExprPtr power = base;
    while (n != 0) {
        if (n & 1ULL)
            result = expandProduct(result, power);
        n >>= 1ULL;
        if (n != 0)
            power = expandProduct(power, power);
    }
    return result;
}

ExprPtr expandImpl(const ExprPtr &e) {
    if (!e)
        return e;
    switch (e->kind) {
    case Kind::Integer:
    case Kind::Rational:
    case Kind::Symbol:
    case Kind::Constant:
        return e;
    case Kind::Add: {
        std::vector<ExprPtr> out;
        out.reserve(e->args.size());
        for (const auto &a : e->args)
            out.push_back(expandImpl(a));
        return addImpl(out);
    }
    case Kind::Mul: {
        ExprPtr acc = integerNode(1);
        for (const auto &f : e->args)
            acc = expandProduct(acc, expandImpl(f));
        return acc;
    }
    case Kind::Pow: {
        ExprPtr base = expandImpl(e->args[0]);
        ExprPtr exponent = e->args[1];
        BigInt n;
        if (asIntegerValue(exponent, n) && n > 0 && base->kind == Kind::Add) {
            if (boost::multiprecision::msb(n) > 12)
                throw SympyError("power too large to expand");
            return expandIntegerPower(base, n.convert_to<unsigned long long>());
        }
        return powerImpl(base, expandImpl(exponent));
    }
    case Kind::Function: {
        std::vector<ExprPtr> args;
        args.reserve(e->args.size());
        for (const auto &a : e->args)
            args.push_back(expandImpl(a));
        if (args.size() == 1)
            return functionImpl(e->name, args[0]);
        auto out = makeNode(Kind::Function);
        out->name = e->name;
        out->args = std::move(args);
        return out;
    }
    }
    return e;
}

} // namespace

ExprPtr expand(const ExprPtr &e) { return expandImpl(e); }

//===----------------------------------------------------------------------===//
// Univariate polynomial helpers over Q
//===----------------------------------------------------------------------===//

namespace {

struct Poly {
    std::map<int, Rat> c; // ascending degree

    void trim() {
        for (auto it = c.begin(); it != c.end();) {
            if (it->second.isZero())
                it = c.erase(it);
            else
                ++it;
        }
    }
    bool isZero() const { return c.empty(); }
    int degree() const { return c.empty() ? -1 : c.rbegin()->first; }
    Rat leading() const { return c.empty() ? Rat(0) : c.rbegin()->second; }
    Rat constant() const {
        auto it = c.find(0);
        return it == c.end() ? Rat(0) : it->second;
    }
};

Poly polyConst(const Rat &r) {
    Poly p;
    if (!r.isZero())
        p.c[0] = r;
    return p;
}

Poly polyX() {
    Poly p;
    p.c[1] = Rat(1);
    return p;
}

Poly polyAdd(const Poly &a, const Poly &b) {
    Poly r = a;
    for (const auto &kv : b.c) {
        auto it = r.c.find(kv.first);
        if (it == r.c.end())
            r.c.emplace(kv.first, kv.second);
        else
            it->second = it->second + kv.second;
    }
    r.trim();
    return r;
}


Poly polyMul(const Poly &a, const Poly &b) {
    Poly r;
    for (const auto &x : a.c)
        for (const auto &y : b.c) {
            Rat v = x.second * y.second;
            auto it = r.c.find(x.first + y.first);
            if (it == r.c.end())
                r.c.emplace(x.first + y.first, v);
            else
                it->second = it->second + v;
        }
    r.trim();
    return r;
}

Poly polyScale(const Poly &a, const Rat &s) {
    Poly r;
    for (const auto &kv : a.c)
        r.c[kv.first] = kv.second * s;
    r.trim();
    return r;
}

Poly polyPow(Poly base, unsigned exp) {
    Poly r = polyConst(Rat(1));
    while (exp != 0) {
        if (exp & 1U)
            r = polyMul(r, base);
        exp >>= 1U;
        if (exp != 0)
            base = polyMul(base, base);
    }
    return r;
}

bool polyDivMod(const Poly &a, const Poly &b, Poly &q, Poly &r) {
    if (b.isZero())
        return false;
    q = Poly();
    r = a;
    const int db = b.degree();
    const Rat lb = b.leading();
    while (!r.isZero() && r.degree() >= db) {
        const int shift = r.degree() - db;
        Rat factor = r.leading() / lb;
        q.c[shift] = q.c[shift] + factor;
        Poly sub = polyScale(b, factor);
        for (const auto &kv : sub.c) {
            auto it = r.c.find(kv.first + shift);
            if (it != r.c.end()) {
                it->second = it->second - kv.second;
                if (it->second.isZero())
                    r.c.erase(it);
            } else {
                Rat v = -kv.second;
                if (!v.isZero())
                    r.c.emplace(kv.first + shift, v);
            }
        }
        r.trim();
    }
    q.trim();
    return true;
}

Poly polyGcd(Poly a, Poly b) {
    while (!b.isZero()) {
        Poly q, r;
        polyDivMod(a, b, q, r);
        a = b;
        b = r;
    }
    if (a.isZero())
        return a;
    // Make monic.
    return polyScale(a, Rat(1) / a.leading());
}

Rat polyEval(const Poly &p, const Rat &x) {
    Rat result(0);
    if (p.c.empty())
        return result;
    const int maxDeg = p.degree();
    for (int d = maxDeg; d >= 0; --d) {
        result = result * x;
        auto it = p.c.find(d);
        if (it != p.c.end())
            result = result + it->second;
    }
    return result;
}


bool exprToPoly(const ExprPtr &e, const ExprPtr &sym, Poly &out) {
    switch (e->kind) {
    case Kind::Integer:
    case Kind::Rational: {
        Rat r;
        numericRat(e, r);
        out = polyConst(r);
        return true;
    }
    case Kind::Symbol:
        if (e->name == sym->name) {
            out = polyX();
            return true;
        }
        return false;
    case Kind::Constant:
        return false;
    case Kind::Add: {
        Poly sum;
        for (const auto &a : e->args) {
            Poly p;
            if (!exprToPoly(a, sym, p))
                return false;
            sum = polyAdd(sum, p);
        }
        out = sum;
        return true;
    }
    case Kind::Mul: {
        Poly prod = polyConst(Rat(1));
        for (const auto &a : e->args) {
            Poly p;
            if (!exprToPoly(a, sym, p))
                return false;
            prod = polyMul(prod, p);
        }
        out = prod;
        return true;
    }
    case Kind::Pow: {
        BigInt n;
        if (!asIntegerValue(e->args[1], n) || n < 0)
            return false;
        if (boost::multiprecision::msb(n) > 20)
            return false;
        Poly base;
        if (!exprToPoly(e->args[0], sym, base))
            return false;
        out = polyPow(base, n.convert_to<unsigned>());
        return true;
    }
    case Kind::Function:
        return false;
    }
    return false;
}

ExprPtr polyToExpr(const Poly &p, const ExprPtr &sym) {
    if (p.isZero())
        return integerNode(0);
    std::vector<ExprPtr> terms;
    for (const auto &kv : p.c) {
        if (kv.second.isZero())
            continue;
        ExprPtr mono;
        if (kv.first == 0)
            mono = integerNode(1);
        else if (kv.first == 1)
            mono = sym;
        else
            mono = powerImpl(sym, integerNode(kv.first));
        terms.push_back(buildTerm(kv.second, mono));
    }
    return addImpl(terms);
}

void integerContent(const Poly &p, Rat &content, Poly &primitive) {
    BigInt lcm = 1;
    for (const auto &kv : p.c)
        lcm = lcmBig(lcm, kv.second.d);
    BigInt g = 0;
    for (const auto &kv : p.c) {
        BigInt v = absBig(kv.second.n * (lcm / kv.second.d));
        g = gcdBig(g, v);
    }
    if (g == 0) {
        content = Rat(0);
        primitive = Poly();
        return;
    }
    content = Rat(g, lcm);
    primitive = polyScale(p, Rat(1) / content);
}

std::vector<BigInt> divisorsOf(BigInt n, std::size_t cap = 512) {
    n = absBig(n);
    std::vector<BigInt> result;
    if (n == 0)
        return result;
    std::vector<std::pair<BigInt, unsigned>> factors;
    BigInt rem = n;
    for (unsigned p = 2; p <= 100000 && rem > 1; ++p) {
        bool prime = true;
        for (unsigned q = 2; q * q <= p; ++q) {
            if (p % q == 0) {
                prime = false;
                break;
            }
        }
        if (!prime)
            continue;
        if (rem % p != 0)
            continue;
        unsigned e = 0;
        while (rem % p == 0) {
            rem /= p;
            ++e;
        }
        factors.push_back({BigInt(p), e});
    }
    if (rem > 1)
        factors.push_back({rem, 1});

    result.push_back(1);
    for (const auto &f : factors) {
        const std::size_t baseCount = result.size();
        BigInt power = 1;
        for (unsigned e = 1; e <= f.second; ++e) {
            power *= f.first;
            for (std::size_t i = 0; i < baseCount; ++i) {
                if (result.size() >= cap)
                    break;
                result.push_back(result[i] * power);
            }
            if (result.size() >= cap)
                break;
        }
        if (result.size() >= cap)
            break;
    }
    std::sort(result.begin(), result.end());
    result.erase(std::unique(result.begin(), result.end()), result.end());
    return result;
}

struct FactorResult {
    Rat content;
    std::map<Rat, int> linearRoots; // root -> multiplicity
    Poly remaining;
};

Poly primitiveLinearForRoot(const Rat &root) {
    // Primitive integer factor q*x - p for root p/q.
    Poly l;
    l.c[1] = Rat(root.d);
    l.c[0] = Rat(-root.n);
    return l;
}

FactorResult factorPoly(const Poly &input) {
    FactorResult result;
    result.remaining = input;
    result.content = Rat(1);
    if (input.isZero())
        return result;

    Poly primitive;
    Rat content;
    integerContent(input, content, primitive);
    result.content = content;

    Poly p = primitive;
    // Strip zero roots (factor x).
    while (!p.isZero() && p.c.find(0) != p.c.end()) {
        Poly l = primitiveLinearForRoot(Rat(0));
        Poly q, r;
        polyDivMod(p, l, q, r);
        if (!r.isZero())
            break;
        result.linearRoots[Rat(0)] += 1;
        p = q;
    }

    if (p.degree() >= 1) {
        Rat lead = p.leading();
        Rat constant = p.constant();
        std::vector<BigInt> numDiv = divisorsOf(constant.n);
        std::vector<BigInt> denDiv = divisorsOf(lead.n);
        std::set<std::string> seen;
        std::vector<Rat> candidates;
        for (const auto &num : numDiv) {
            for (const auto &den : denDiv) {
                if (den == 0)
                    continue;
                for (int sign : {-1, 1}) {
                    Rat c(sign < 0 ? -num : num, den);
                    std::string key = c.n.str() + "/" + c.d.str();
                    if (seen.insert(key).second)
                        candidates.push_back(c);
                }
            }
        }
        std::sort(candidates.begin(), candidates.end(),
                  [](const Rat &a, const Rat &b) { return compareRat(a, b) < 0; });

        for (const auto &cand : candidates) {
            while (p.degree() >= 1 && polyEval(p, cand).isZero()) {
                Poly l = primitiveLinearForRoot(cand);
                Poly q, r;
                polyDivMod(p, l, q, r);
                if (!r.isZero())
                    break;
                result.linearRoots[cand] += 1;
                p = q;
            }
        }

        if (p.degree() == 2) {
            Rat a = p.c[2];
            Rat b = p.c.count(1) ? p.c[1] : Rat(0);
            Rat c = p.c.count(0) ? p.c[0] : Rat(0);
            Rat disc = b * b - Rat(4) * a * c;
            if (disc.sign() >= 0) {
                BigInt rn, rd;
                if (exactSqrtBig(disc.n, rn) && exactSqrtBig(disc.d, rd)) {
                    Rat sq(rn, rd);
                    Rat r1 = (-b - sq) / (Rat(2) * a);
                    Rat r2 = (-b + sq) / (Rat(2) * a);
                    for (const Rat &root : {r1, r2}) {
                        while (p.degree() >= 1 && polyEval(p, root).isZero()) {
                            Poly l = primitiveLinearForRoot(root);
                            Poly q, r;
                            polyDivMod(p, l, q, r);
                            if (!r.isZero())
                                break;
                            result.linearRoots[root] += 1;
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

} // namespace

namespace {

ExprPtr factorUnivariate(const Poly &p, const ExprPtr &sym) {
    FactorResult fr = factorPoly(p);
    std::vector<ExprPtr> factors;
    if (!fr.content.isOne() && !fr.content.isZero())
        factors.push_back(rationalNode(fr.content.n, fr.content.d));

    for (const auto &kv : fr.linearRoots) {
        // Primitive integer linear factor q*x - p for root p/q.
        ExprPtr qx = mulImpl({integerNode(kv.first.d), sym});
        ExprPtr linear = addImpl({qx, integerNode(-kv.first.n)});
        if (kv.second == 1)
            factors.push_back(linear);
        else
            factors.push_back(powerImpl(linear, integerNode(kv.second)));
    }

    if (!fr.remaining.isZero() && fr.remaining.degree() >= 0) {
        ExprPtr rem = polyToExpr(fr.remaining, sym);
        if (fr.remaining.degree() == 0) {
            Rat c = fr.remaining.constant();
            if (!c.isOne()) {
                // Merge the constant into the content by appending as factor.
                factors.push_back(rationalNode(c.n, c.d));
            }
        } else {
            factors.push_back(rem);
        }
    }

    if (factors.empty())
        return integerNode(0);
    if (factors.size() == 1)
        return factors.front();
    // Keep factorized form (e.g. 2*(x + 1)) without re-distributing the
    // numeric content over a single linear factor.
    std::sort(factors.begin(), factors.end(), ExprLess());
    return mulRaw(factors);
}

bool asPerfectSquare(const ExprPtr &term, ExprPtr &root) {
    SplitTerm s = splitCoeff(term);
    if (s.coeff.sign() < 0)
        return false;
    BigInt rn, rd;
    if (!exactSqrtBig(s.coeff.n, rn) || !exactSqrtBig(s.coeff.d, rd))
        return false;
    Rat coeffRoot(rn, rd);

    std::vector<ExprPtr> rootFactors;
    if (s.body) {
        std::vector<ExprPtr> factors;
        if (s.body->kind == Kind::Mul)
            factors = s.body->args;
        else
            factors.push_back(s.body);
        for (const auto &f : factors) {
            if (isNumberNode(f)) {
                // Shouldn't normally appear in body, but handle rational squares.
                Rat fr;
                numericRat(f, fr);
                if (fr.sign() < 0)
                    return false;
                BigInt a, b;
                if (!exactSqrtBig(fr.n, a) || !exactSqrtBig(fr.d, b))
                    return false;
                coeffRoot = coeffRoot * Rat(a, b);
                continue;
            }
            if (f->kind == Kind::Pow) {
                BigInt exp;
                if (!asIntegerValue(f->args[1], exp) || exp <= 0 ||
                    (exp & 1) != 0)
                    return false;
                rootFactors.push_back(
                    powerImpl(f->args[0], integerNode(exp / 2)));
            } else {
                return false;
            }
        }
    }

    if (coeffRoot.isZero()) {
        root = integerNode(0);
        return true;
    }
    std::vector<ExprPtr> all = rootFactors;
    root = buildMul(coeffRoot, all);
    return true;
}

ExprPtr factorCommonAdd(const ExprPtr &e) {
    // Extract common numeric content and common monomial factors across terms.
    std::vector<SplitTerm> terms;
    for (const auto &t : e->args)
        terms.push_back(splitCoeff(t));
    if (terms.empty())
        return e;

    // Numeric content gcd.
    BigInt lcmDen = 1;
    for (const auto &t : terms)
        lcmDen = lcmBig(lcmDen, t.coeff.d);
    BigInt numGcd = 0;
    for (const auto &t : terms) {
        BigInt v = absBig(t.coeff.n * (lcmDen / t.coeff.d));
        numGcd = gcdBig(numGcd, v);
    }
    Rat content(numGcd, lcmDen);
    if (content.isZero())
        return e;

    // Common factors (only integer positive powers).
    std::map<ExprPtr, int, ExprLess> common;
    bool first = true;
    for (const auto &t : terms) {
        if (!t.body) {
            common.clear();
            first = false;
            break;
        }
        std::map<ExprPtr, int, ExprLess> local;
        std::vector<ExprPtr> factors = t.body->kind == Kind::Mul
                                           ? t.body->args
                                           : std::vector<ExprPtr>{t.body};
        for (const auto &f : factors) {
            if (f->kind == Kind::Pow) {
                BigInt n;
                if (asIntegerValue(f->args[1], n) && n > 0) {
                    int ni = n.convert_to<int>();
                    local[f->args[0]] += ni;
                } else {
                    local[f] += 1;
                }
            } else {
                local[f] += 1;
            }
        }
        if (first) {
            common = local;
            first = false;
        } else {
            for (auto it = common.begin(); it != common.end();) {
                auto jt = local.find(it->first);
                if (jt == local.end()) {
                    it = common.erase(it);
                } else {
                    it->second = std::min(it->second, jt->second);
                    ++it;
                }
            }
        }
    }

    if (content.isOne() && common.empty())
        return e;

    std::vector<ExprPtr> commonFactors;
    for (const auto &kv : common) {
        if (kv.second <= 0)
            continue;
        if (kv.second == 1)
            commonFactors.push_back(kv.first);
        else
            commonFactors.push_back(powerImpl(kv.first, integerNode(kv.second)));
    }

    // Divide each term by the extracted common factor.
    std::vector<ExprPtr> residualTerms;
    for (const auto &t : terms) {
        Rat c = t.coeff / content;
        if (!t.body) {
            residualTerms.push_back(rationalNode(c.n, c.d));
            continue;
        }
        std::vector<ExprPtr> factors = t.body->kind == Kind::Mul
                                           ? t.body->args
                                           : std::vector<ExprPtr>{t.body};
        std::vector<ExprPtr> remaining;
        for (const auto &f : factors) {
            ExprPtr base = f;
            int exp = 1;
            if (f->kind == Kind::Pow) {
                BigInt n;
                if (asIntegerValue(f->args[1], n) && n > 0) {
                    base = f->args[0];
                    exp = n.convert_to<int>();
                }
            }
            auto it = common.find(base);
            int take = (it == common.end()) ? 0 : it->second;
            int left = exp - take;
            if (left > 0) {
                if (left == 1)
                    remaining.push_back(base);
                else
                    remaining.push_back(powerImpl(base, integerNode(left)));
            }
        }
        residualTerms.push_back(buildTerm(c, mulImpl(remaining)));
    }
    ExprPtr residual = addImpl(residualTerms);
    std::vector<ExprPtr> factors = commonFactors;
    factors.push_back(factorImpl(residual));
    if (!content.isOne())
        factors.push_back(rationalNode(content.n, content.d));
    return mulImpl(factors);
}

ExprPtr factorImpl(const ExprPtr &e) {
    if (!e)
        return e;
    switch (e->kind) {
    case Kind::Integer:
    case Kind::Rational:
    case Kind::Symbol:
    case Kind::Constant:
        return e;
    case Kind::Pow: {
        if (e->args.size() == 2) {
            BigInt n;
            if (asIntegerValue(e->args[1], n) && n > 0) {
                ExprPtr fb = factorImpl(e->args[0]);
                if (!equals(fb, e->args[0]))
                    return powerImpl(fb, e->args[1]);
            }
        }
        return e;
    }
    case Kind::Mul: {
        std::vector<ExprPtr> fs;
        bool changed = false;
        for (const auto &f : e->args) {
            ExprPtr ff = factorImpl(f);
            if (!equals(ff, f))
                changed = true;
            fs.push_back(ff);
        }
        return changed ? mulImpl(fs) : e;
    }
    case Kind::Add: {
        ExprPtr commonFactored = factorCommonAdd(e);
        if (!equals(commonFactored, e))
            return commonFactored;

        // Difference of squares: A^2 - B^2.
        if (e->args.size() == 2) {
            SplitTerm a = splitCoeff(e->args[0]);
            SplitTerm b = splitCoeff(e->args[1]);
            ExprPtr posTerm, negTerm;
            if (a.coeff.sign() > 0 && b.coeff.sign() < 0) {
                posTerm = e->args[0];
                negTerm = buildTerm(-b.coeff, b.body);
            } else if (b.coeff.sign() > 0 && a.coeff.sign() < 0) {
                posTerm = e->args[1];
                negTerm = buildTerm(-a.coeff, a.body);
            }
            ExprPtr A, B;
            if (posTerm && asPerfectSquare(posTerm, A) &&
                asPerfectSquare(negTerm, B)) {
                return mulImpl({addImpl({A, neg(B)}), addImpl({A, B})});
            }
        }

        // Univariate polynomial factorization over Q.
        std::vector<std::string> syms = freeSymbols(e);
        if (syms.size() == 1) {
            ExprPtr x = symbolNode(syms[0]);
            Poly p;
            if (exprToPoly(e, x, p) && p.degree() >= 1) {
                ExprPtr factored = factorUnivariate(p, x);
                if (!equals(factored, e))
                    return factored;
            }
        }
        return e;
    }
    case Kind::Function:
        return e;
    }
    return e;
}

ExprPtr factorImplWrapper(const ExprPtr &e) { return factorImpl(e); }

} // namespace

ExprPtr factor(const ExprPtr &e) { return factorImplWrapper(e); }

//===----------------------------------------------------------------------===//
// Rational cancellation and simplify
//===----------------------------------------------------------------------===//

namespace {

void splitNumDen(const ExprPtr &e, ExprPtr &num, ExprPtr &den) {
    Rat coeff(1);
    std::vector<ExprPtr> numFactors;
    std::vector<ExprPtr> denFactors;

    auto addFactor = [&](const ExprPtr &f) {
        if (isNumberNode(f)) {
            Rat r;
            numericRat(f, r);
            coeff = coeff * r;
            return;
        }
        if (f->kind == Kind::Pow) {
            Rat er;
            if (numericRat(f->args[1], er) && er.sign() < 0) {
                Rat pos(-er.n, er.d);
                if (pos.isOne())
                    denFactors.push_back(f->args[0]);
                else
                    denFactors.push_back(
                        powRaw(f->args[0], rationalNode(pos.n, pos.d)));
                return;
            }
        }
        numFactors.push_back(f);
    };

    if (e->kind == Kind::Mul) {
        for (const auto &f : e->args)
            addFactor(f);
    } else {
        addFactor(e);
    }

    if (coeff.sign() < 0) {
        numFactors.push_back(integerNode(-1));
        coeff = -coeff;
    }
    if (!(coeff.n == 1 && coeff.d == 1)) {
        if (coeff.n != 1)
            numFactors.push_back(integerNode(coeff.n));
        if (coeff.d != 1)
            denFactors.push_back(integerNode(coeff.d));
    }
    num = mulImpl(numFactors);
    den = mulImpl(denFactors);
}

ExprPtr rebuildFraction(const ExprPtr &num, const ExprPtr &den) {
    if (den->kind == Kind::Integer && den->num == 1)
        return num;
    return mulImpl({num, powerImpl(den, integerNode(-1))});
}

ExprPtr cancelImpl(const ExprPtr &e) {
    ExprPtr num, den;
    splitNumDen(e, num, den);
    if (isInteger(den) && den->num == 1)
        return e;

    std::vector<std::string> ns = freeSymbols(num);
    std::vector<std::string> ds = freeSymbols(den);
    std::set<std::string> all(ns.begin(), ns.end());
    all.insert(ds.begin(), ds.end());
    if (all.size() == 1) {
        ExprPtr x = symbolNode(*all.begin());
        Poly np, dp;
        if (exprToPoly(num, x, np) && exprToPoly(den, x, dp)) {
            Poly g = polyGcd(np, dp);
            if (g.degree() > 0) {
                Poly nq, nr, dq, dr;
                polyDivMod(np, g, nq, nr);
                polyDivMod(dp, g, dq, dr);
                ExprPtr nExpr = polyToExpr(nq, x);
                ExprPtr dExpr = polyToExpr(dq, x);
                if (dExpr->kind == Kind::Integer && dExpr->num == 0)
                    return e;
                return rebuildFraction(nExpr, dExpr);
            }
        }
    }
    return e;
}

ExprPtr simplifyImpl(const ExprPtr &e) {
    if (!e)
        return e;
    switch (e->kind) {
    case Kind::Integer:
    case Kind::Rational:
    case Kind::Symbol:
    case Kind::Constant:
        return e;
    case Kind::Pow: {
        ExprPtr b = simplifyImpl(e->args[0]);
        ExprPtr x = simplifyImpl(e->args[1]);
        return powerImpl(b, x);
    }
    case Kind::Mul: {
        std::vector<ExprPtr> fs;
        for (const auto &f : e->args)
            fs.push_back(simplifyImpl(f));
        return cancelImpl(mulImpl(fs));
    }
    case Kind::Function: {
        std::vector<ExprPtr> args;
        for (const auto &a : e->args)
            args.push_back(simplifyImpl(a));
        if (args.size() == 1)
            return functionImpl(e->name, args[0]);
        auto out = makeNode(Kind::Function);
        out->name = e->name;
        out->args = args;
        return out;
    }
    case Kind::Add: {
        // Simplify children and look for sin(u)^2 + cos(u)^2 pairs.
        std::vector<ExprPtr> others;
        // Use a simpler map keyed by argument string.
        struct Pair {
            bool hasSin = false;
            bool hasCos = false;
            Rat sinCoeff;
            Rat cosCoeff;
            ExprPtr sinTerm;
            ExprPtr cosTerm;
        };
        std::map<std::string, Pair> pairs;

        for (const auto &raw : e->args) {
            ExprPtr t = simplifyImpl(raw);
            SplitTerm s = splitCoeff(t);
            bool handled = false;
            if (s.body && s.body->kind == Kind::Pow) {
                ExprPtr base = s.body->args[0];
                BigInt exp;
                if (asIntegerValue(s.body->args[1], exp) && exp == 2 &&
                    base->kind == Kind::Function && base->args.size() == 1 &&
                    (base->name == "sin" || base->name == "cos")) {
                    const std::string key = str(base->args[0]);
                    auto &p = pairs[key];
                    if (base->name == "sin") {
                        p.hasSin = true;
                        p.sinCoeff = s.coeff;
                        p.sinTerm = t;
                    } else {
                        p.hasCos = true;
                        p.cosCoeff = s.coeff;
                        p.cosTerm = t;
                    }
                    handled = true;
                }
            }
            if (!handled)
                others.push_back(t);
        }

        for (const auto &kv : pairs) {
            const Pair &p = kv.second;
            if (p.hasSin && p.hasCos && p.sinCoeff == p.cosCoeff &&
                p.sinCoeff.sign() > 0) {
                others.push_back(rationalNode(p.sinCoeff.n, p.sinCoeff.d));
            } else {
                if (p.hasSin)
                    others.push_back(p.sinTerm);
                if (p.hasCos)
                    others.push_back(p.cosTerm);
            }
        }
        ExprPtr rebuilt = addImpl(others);
        return cancelImpl(rebuilt);
    }
    }
    return e;
}

} // namespace

ExprPtr cancel(const ExprPtr &e) { return cancelImpl(e); }

ExprPtr simplify(const ExprPtr &e) { return simplifyImpl(e); }

//===----------------------------------------------------------------------===//
// Substitution
//===----------------------------------------------------------------------===//

namespace {

ExprPtr subsImpl(const ExprPtr &e,
                 const std::vector<std::pair<ExprPtr, ExprPtr>> &repl) {
    for (const auto &kv : repl) {
        if (equals(e, kv.first))
            return kv.second;
    }
    if (e->kind == Kind::Integer || e->kind == Kind::Rational ||
        e->kind == Kind::Symbol || e->kind == Kind::Constant)
        return e;
    if (e->kind == Kind::Function) {
        std::vector<ExprPtr> args;
        for (const auto &a : e->args)
            args.push_back(subsImpl(a, repl));
        if (args.size() == 1)
            return functionImpl(e->name, args[0]);
        auto out = makeNode(Kind::Function);
        out->name = e->name;
        out->args = args;
        return out;
    }
    std::vector<ExprPtr> args;
    for (const auto &a : e->args)
        args.push_back(subsImpl(a, repl));
    if (e->kind == Kind::Add)
        return addImpl(args);
    if (e->kind == Kind::Mul)
        return mulImpl(args);
    if (e->kind == Kind::Pow)
        return powerImpl(args[0], args[1]);
    return e;
}

} // namespace

ExprPtr subs(const ExprPtr &e, const ExprPtr &sym, const ExprPtr &replacement) {
    return subsImpl(e, {{sym, replacement}});
}

ExprPtr subs(const ExprPtr &e, const std::string &symbolName,
             const ExprPtr &replacement) {
    return subs(e, symbol(symbolName), replacement);
}

ExprPtr subs(const ExprPtr &e,
             const std::vector<std::pair<ExprPtr, ExprPtr>> &replacements) {
    return subsImpl(e, replacements);
}

//===----------------------------------------------------------------------===//
// Differentiation
//===----------------------------------------------------------------------===//

namespace {

ExprPtr diffImpl(const ExprPtr &e, const ExprPtr &sym) {
    if (!containsExpr(e, sym))
        return integerNode(0);

    switch (e->kind) {
    case Kind::Symbol:
    case Kind::Constant:
        return equals(e, sym) ? integerNode(1) : integerNode(0);
    case Kind::Integer:
    case Kind::Rational:
        return integerNode(0);
    case Kind::Add: {
        std::vector<ExprPtr> out;
        for (const auto &a : e->args)
            out.push_back(diffImpl(a, sym));
        return addImpl(out);
    }
    case Kind::Mul: {
        std::vector<ExprPtr> terms;
        for (std::size_t i = 0; i < e->args.size(); ++i) {
            ExprPtr d = diffImpl(e->args[i], sym);
            if (isInteger(d) && d->num == 0)
                continue;
            std::vector<ExprPtr> factors;
            factors.push_back(d);
            for (std::size_t j = 0; j < e->args.size(); ++j)
                if (j != i)
                    factors.push_back(e->args[j]);
            terms.push_back(mulImpl(factors));
        }
        return addImpl(terms);
    }
    case Kind::Pow: {
        const ExprPtr &u = e->args[0];
        const ExprPtr &v = e->args[1];
        const bool du = containsExpr(u, sym);
        const bool dv = containsExpr(v, sym);
        if (!du && !dv)
            return integerNode(0);
        if (du && !dv) {
            ExprPtr factor = mulImpl({v, powerImpl(u, addImpl({v, integerNode(-1)}))});
            return mulImpl({factor, diffImpl(u, sym)});
        }
        if (!du && dv) {
            return mulImpl({e, functionImpl("log", u), diffImpl(v, sym)});
        }
        ExprPtr inner = addImpl({
            mulImpl({diffImpl(v, sym), functionImpl("log", u)}),
            mulImpl({v, diffImpl(u, sym), powerImpl(u, integerNode(-1))}),
        });
        return mulImpl({e, inner});
    }
    case Kind::Function: {
        if (e->args.size() != 1)
            return functionImpl("Derivative", mulImpl({e, sym}));
        const ExprPtr &u = e->args[0];
        const ExprPtr du = diffImpl(u, sym);
        if (e->name == "sin")
            return mulImpl({functionImpl("cos", u), du});
        if (e->name == "cos")
            return mulImpl({neg(functionImpl("sin", u)), du});
        if (e->name == "tan") {
            ExprPtr sec2 = addImpl({powerImpl(functionImpl("tan", u), integerNode(2)),
                                    integerNode(1)});
            return mulImpl({sec2, du});
        }
        if (e->name == "exp")
            return mulImpl({e, du});
        if (e->name == "log")
            return mulImpl({du, powerImpl(u, integerNode(-1))});
        if (e->name == "atan")
            return mulImpl({du, powerImpl(addImpl({powerImpl(u, integerNode(2)), integerNode(1)}),
                                         integerNode(-1))});
        if (e->name == "sinh")
            return mulImpl({functionImpl("cosh", u), du});
        if (e->name == "cosh")
            return mulImpl({functionImpl("sinh", u), du});
        if (e->name == "tanh") {
            ExprPtr sech2 = addImpl({integerNode(1),
                                     neg(powerImpl(functionImpl("tanh", u), integerNode(2)))});
            return mulImpl({sech2, du});
        }
        // Unknown functions: represent as Derivative(f(u), u) * u'.
        auto out = makeNode(Kind::Function);
        out->name = "Derivative";
        out->args = {e, sym};
        return mulImpl({out, du});
    }
    }
    return integerNode(0);
}

} // namespace

ExprPtr diff(const ExprPtr &e, const ExprPtr &sym) { return diffImpl(e, sym); }

ExprPtr diff(const ExprPtr &e, const ExprPtr &sym, int order) {
    if (order < 0)
        throw SympyError("derivative order must be non-negative");
    ExprPtr cur = e;
    for (int i = 0; i < order; ++i)
        cur = diffImpl(cur, sym);
    return cur;
}

ExprPtr diff(const ExprPtr &e, const std::string &symbolName) {
    return diffImpl(e, symbol(symbolName));
}

//===----------------------------------------------------------------------===//
// Symbolic polynomial collection and integration
//===----------------------------------------------------------------------===//

namespace {

bool collectPolySymbolic(const ExprPtr &input, const ExprPtr &x,
                         std::map<int, ExprPtr> &coeffs) {
    ExprPtr e = expandImpl(input);
    std::vector<ExprPtr> terms;
    if (e->kind == Kind::Add)
        terms = e->args;
    else
        terms.push_back(e);

    for (const auto &t : terms) {
        SplitTerm s = splitCoeff(t);
        ExprPtr body = s.body;
        int deg = 0;
        std::vector<ExprPtr> nonX;
        if (!body) {
            // pure numeric term
        } else {
            std::vector<ExprPtr> factors = body->kind == Kind::Mul
                                               ? body->args
                                               : std::vector<ExprPtr>{body};
            for (const auto &f : factors) {
                if (equals(f, x)) {
                    ++deg;
                    continue;
                }
                if (f->kind == Kind::Pow && equals(f->args[0], x)) {
                    BigInt n;
                    if (!asIntegerValue(f->args[1], n) || n < 0)
                        return false;
                    if (boost::multiprecision::msb(n) > 20)
                        return false;
                    deg += n.convert_to<int>();
                    continue;
                }
                if (containsExpr(f, x))
                    return false;
                nonX.push_back(f);
            }
        }
        ExprPtr coeff = buildTerm(s.coeff, mulImpl(nonX));
        auto it = coeffs.find(deg);
        if (it == coeffs.end())
            coeffs[deg] = coeff;
        else
            coeffs[deg] = addImpl({it->second, coeff});
    }
    for (auto it = coeffs.begin(); it != coeffs.end();) {
        if (isInteger(it->second) && it->second->num == 0)
            it = coeffs.erase(it);
        else
            ++it;
    }
    return true;
}

bool linearDecompose(const ExprPtr &e, const ExprPtr &x, ExprPtr &a, ExprPtr &b) {
    std::map<int, ExprPtr> coeffs;
    if (!collectPolySymbolic(e, x, coeffs))
        return false;
    for (const auto &kv : coeffs) {
        if (kv.first < 0 || kv.first > 1)
            return false;
        if (containsExpr(kv.second, x))
            return false;
    }
    auto it1 = coeffs.find(1);
    auto it0 = coeffs.find(0);
    a = it1 == coeffs.end() ? integerNode(0) : it1->second;
    b = it0 == coeffs.end() ? integerNode(0) : it0->second;
    return !(isInteger(a) && a->num == 0);
}

ExprPtr integrateImpl(const ExprPtr &input, const ExprPtr &x) {
    if (!containsExpr(input, x))
        return mulImpl({input, x});

    if (input->kind == Kind::Add) {
        std::vector<ExprPtr> out;
        for (const auto &t : input->args)
            out.push_back(integrateImpl(t, x));
        return addImpl(out);
    }

    // Pull out constant factors from products.
    if (input->kind == Kind::Mul) {
        std::vector<ExprPtr> constFactors;
        std::vector<ExprPtr> depFactors;
        for (const auto &f : input->args) {
            if (containsExpr(f, x))
                depFactors.push_back(f);
            else
                constFactors.push_back(f);
        }
        if (!depFactors.empty() && !constFactors.empty()) {
            ExprPtr dep = mulImpl(depFactors);
            ExprPtr anti = integrateImpl(dep, x);
            if (anti->kind == Kind::Function && anti->name == "Integral")
                return mulImpl({mulImpl(constFactors), anti});
            return mulImpl({mulImpl(constFactors), anti});
        }
    }

    // x^n
    if (equals(input, x)) {
        return mulImpl({rationalNode(1, 2), powerImpl(x, integerNode(2))});
    }

    if (input->kind == Kind::Pow) {
        const ExprPtr &base = input->args[0];
        const ExprPtr &exp = input->args[1];
        Rat er;
        if (numericRat(exp, er) && er.isInteger()) {
            BigInt n = er.n;
            // SymPy expands positive integer powers of sums before integrating.
            if (n > 0 && base->kind == Kind::Add) {
                ExprPtr expanded = expandImpl(input);
                if (!equals(expanded, input))
                    return integrateImpl(expanded, x);
            }
            if (equals(base, x)) {
                if (n == -1)
                    return functionImpl("log", x);
                Rat np1(n + 1);
                return mulImpl({rationalNode(1, np1.n), powerImpl(x, integerNode(n + 1))});
            }
            ExprPtr a, b;
            if (linearDecompose(base, x, a, b)) {
                if (n == -1)
                    return mulImpl({powerImpl(a, integerNode(-1)),
                                    functionImpl("log", base)});
                Rat np1(n + 1);
                ExprPtr coeff = mulImpl({powerImpl(a, integerNode(-1)),
                                         rationalNode(np1.d, np1.n)});
                return mulImpl({coeff, powerImpl(base, integerNode(n + 1))});
            }
        }
        // 1/(1+x^2) -> atan(x) when base = 1 + x^2 and exp = -1.
        if (er.isInteger() && er.n == -1) {
            ExprPtr a, b;
            // Recognize 1 + x^2 or a^2 + b^2*x^2 forms with numeric coefficients.
            if (base->kind == Kind::Add && base->args.size() == 2) {
                SplitTerm s0 = splitCoeff(base->args[0]);
                SplitTerm s1 = splitCoeff(base->args[1]);
                Rat c0, c1;
                bool ok0 = !s0.body && numericRat(base->args[0], c0);
                bool ok1 = s1.body && s1.body->kind == Kind::Pow &&
                           equals(s1.body->args[0], x);
                if (ok0 && ok1) {
                    BigInt p;
                    if (asIntegerValue(s1.body->args[1], p) && p == 2 &&
                        c0.sign() > 0 && s1.coeff.sign() > 0) {
                        // sqrt(c0) = a; sqrt(s1.coeff) = b; integral = atan(b*x/a)/(a*b)
                        ExprPtr sqrtC0 = powerImpl(rationalNode(c0.n, c0.d),
                                                   rationalNode(1, 2));
                        ExprPtr sqrtC1 = powerImpl(rationalNode(s1.coeff.n, s1.coeff.d),
                                                   rationalNode(1, 2));
                        ExprPtr arg = mulImpl({sqrtC1, x, powerImpl(sqrtC0, integerNode(-1))});
                        return mulImpl({functionImpl("atan", arg),
                                        powerImpl(mulImpl({sqrtC0, sqrtC1}), integerNode(-1))});
                    }
                }
            }
        }
    }

    if (input->kind == Kind::Function && input->args.size() == 1) {
        const ExprPtr &u = input->args[0];
        ExprPtr a, b;
        if (linearDecompose(u, x, a, b)) {
            ExprPtr invA = powerImpl(a, integerNode(-1));
            if (input->name == "sin")
                return mulImpl({neg(mulImpl({functionImpl("cos", u), invA}))});
            if (input->name == "cos")
                return mulImpl({functionImpl("sin", u), invA});
            if (input->name == "exp")
                return mulImpl({input, invA});
            if (input->name == "log") {
                // Integral of log(a*x + b) = x*log(a*x+b) - x + (b/a)*log(a*x+b).
                ExprPtr logU = functionImpl("log", u);
                return addImpl({
                    mulImpl({x, logU}),
                    neg(x),
                    mulImpl({b, powerImpl(a, integerNode(-1)), logU}),
                });
            }
        }
    }

    // sin(x)^2 / cos(x)^2 using half-angle identities.
    if (input->kind == Kind::Pow) {
        BigInt n;
        if (asIntegerValue(input->args[1], n) && n == 2) {
            ExprPtr base = input->args[0];
            if (base->kind == Kind::Function &&
                (base->name == "sin" || base->name == "cos")) {
                ExprPtr u = base->args[0];
                ExprPtr a, b;
                if (linearDecompose(u, x, a, b)) {
                    ExprPtr invA = powerImpl(a, integerNode(-1));
                    ExprPtr half = mulImpl({rationalNode(1, 2), invA, u});
                    ExprPtr sinCos = mulImpl({rationalNode(1, 2), invA,
                                              functionImpl("sin", u),
                                              functionImpl("cos", u)});
                    if (base->name == "sin")
                        return sub(half, sinCos);
                    return addImpl({half, sinCos});
                }
            }
        }
    }

    // Try expanding polynomials/products before giving up.
    ExprPtr expanded = expandImpl(input);
    if (!equals(expanded, input)) {
        if (expanded->kind == Kind::Add || expanded->kind == Kind::Mul ||
            expanded != input) {
            // Guard against repeated expansion loops: expanded expression has
            // no unexpanded products, so recursion is bounded.
            if (!equals(expanded, input))
                return integrateImpl(expanded, x);
        }
    }

    auto out = makeNode(Kind::Function);
    out->name = "Integral";
    out->args = {input, x};
    return out;
}

} // namespace

ExprPtr integrate(const ExprPtr &e, const ExprPtr &sym) {
    return integrateImpl(e, sym);
}

//===----------------------------------------------------------------------===//
// Numeric evaluation
//===----------------------------------------------------------------------===//

namespace {

using Dec = boost::multiprecision::number<
    boost::multiprecision::cpp_dec_float<100>>;

Dec bigToDec(const BigInt &v) { return Dec(v.str()); }

Dec evalDec(const ExprPtr &e) {
    switch (e->kind) {
    case Kind::Integer:
    case Kind::Rational: {
        Dec n = bigToDec(e->num);
        Dec d = bigToDec(e->den);
        return n / d;
    }
    case Kind::Constant: {
        if (e->name == "pi")
            return boost::math::constants::pi<Dec>();
        if (e->name == "E")
            return exp(Dec(1));
        throw SympyError("cannot numerically evaluate constant `" + e->name + "`");
    }
    case Kind::Symbol:
        throw SympyError("cannot numerically evaluate free symbol `" + e->name + "`");
    case Kind::Add: {
        Dec sum = 0;
        for (const auto &a : e->args)
            sum += evalDec(a);
        return sum;
    }
    case Kind::Mul: {
        Dec prod = 1;
        for (const auto &a : e->args)
            prod *= evalDec(a);
        return prod;
    }
    case Kind::Pow: {
        Dec b = evalDec(e->args[0]);
        BigInt n;
        if (asIntegerValue(e->args[1], n)) {
            Dec r = 1;
            BigInt ae = absBig(n);
            if (boost::multiprecision::msb(ae) > 24)
                throw SympyError("exponent too large for evalf");
            unsigned long long k = ae.convert_to<unsigned long long>();
            Dec base = b;
            while (k != 0) {
                if (k & 1ULL)
                    r *= base;
                k >>= 1ULL;
                if (k)
                    base *= base;
            }
            return n < 0 ? Dec(1) / r : r;
        }
        Dec ex = evalDec(e->args[1]);
        return pow(b, ex);
    }
    case Kind::Function: {
        if (e->args.size() != 1)
            throw SympyError("cannot numerically evaluate multi-argument function");
        Dec x = evalDec(e->args[0]);
        if (e->name == "sin")
            return sin(x);
        if (e->name == "cos")
            return cos(x);
        if (e->name == "tan")
            return tan(x);
        if (e->name == "exp")
            return exp(x);
        if (e->name == "log")
            return log(x);
        if (e->name == "atan")
            return atan(x);
        if (e->name == "sinh")
            return sinh(x);
        if (e->name == "cosh")
            return cosh(x);
        if (e->name == "tanh")
            return tanh(x);
        if (e->name == "sqrt")
            return sqrt(x);
        if (e->name == "abs")
            return abs(x);
        throw SympyError("cannot numerically evaluate function `" + e->name + "`");
    }
    }
    throw SympyError("unsupported expression in evalf");
}

std::string formatDec(const Dec &value, int digits) {
    if (digits < 1)
        throw SympyError("evalf digits must be positive");
    if (digits > 90)
        digits = 90;

    Dec v = value;
    if (v == 0) {
        if (digits == 1)
            return "0";
        return "0." + std::string(static_cast<std::size_t>(digits - 1), '0');
    }

    const bool negative = v < 0;
    if (negative)
        v = -v;

    // Determine decimal exponent.
    int exp10 = 0;
    Dec scaled = v;
    while (scaled >= 10) {
        scaled /= 10;
        ++exp10;
    }
    while (scaled < 1) {
        scaled *= 10;
        --exp10;
    }

    std::ostringstream oss;
    if (std::abs(exp10) > 60) {
        oss << std::setprecision(digits - 1) << std::scientific << v;
    } else {
        int decimals = digits - 1 - exp10;
        if (decimals < 0)
            decimals = 0;
        oss << std::fixed << std::setprecision(decimals) << v;
    }
    std::string out = oss.str();
    if (negative)
        out = "-" + out;
    return out;
}

} // namespace

std::string evalf(const ExprPtr &e, int digits) {
    if (!isConstant(e)) {
        std::vector<std::string> syms = freeSymbols(e);
        std::string msg = "evalf requires a constant expression; free symbols:";
        for (const auto &s : syms)
            msg += " " + s;
        throw SympyError(msg);
    }
    return formatDec(evalDec(e), digits);
}

//===----------------------------------------------------------------------===//
// Solve
//===----------------------------------------------------------------------===//

namespace {

ExprPtr simplifyForSolve(const ExprPtr &e) {
    return simplifyImpl(e);
}

double approxDouble(const ExprPtr &e) {
    try {
        return evalDec(e).convert_to<double>();
    } catch (...) {
        return 0.0;
    }
}

void solveImpl(const ExprPtr &expr, const ExprPtr &x,
               std::vector<ExprPtr> &roots, int depth) {
    if (depth > 16)
        throw SympyError("solve recursion limit exceeded");

    std::map<int, ExprPtr> coeffs;
    if (!collectPolySymbolic(expr, x, coeffs)) {
        throw SympyError("solve currently supports polynomial equations only");
    }
    if (coeffs.empty())
        return; // 0 == 0: no isolated roots reported
    const int deg = coeffs.rbegin()->first;
    if (deg <= 0)
        return;

    auto coeffAt = [&](int d) -> ExprPtr {
        auto it = coeffs.find(d);
        return it == coeffs.end() ? integerNode(0) : it->second;
    };

    if (deg == 1) {
        ExprPtr a = coeffAt(1);
        ExprPtr b = coeffAt(0);
        roots.push_back(simplifyForSolve(neg(div(b, a))));
        return;
    }
    if (deg == 2) {
        ExprPtr a = coeffAt(2);
        ExprPtr b = coeffAt(1);
        ExprPtr c = coeffAt(0);
        ExprPtr disc = simplifyForSolve(
            sub(mulImpl({b, b}), mulImpl({integerNode(4), a, c})));
        ExprPtr sqrtDisc = powerImpl(disc, rationalNode(1, 2));
        ExprPtr denom = mulImpl({integerNode(2), a});
        ExprPtr r1 = simplifyForSolve(div(sub(neg(b), sqrtDisc), denom));
        ExprPtr r2 = simplifyForSolve(div(addImpl({neg(b), sqrtDisc}), denom));
        roots.push_back(r1);
        if (!equals(r1, r2))
            roots.push_back(r2);
        return;
    }

    // Higher degrees: factor over Q and solve each factor.
    ExprPtr factored = factorImpl(expr);
    if (equals(factored, expr))
        throw SympyError("solve cannot solve polynomial of degree " +
                         std::to_string(deg));
    if (factored->kind == Kind::Mul) {
        for (const auto &f : factored->args) {
            if (isConstant(f) && !containsExpr(f, x))
                continue;
            solveImpl(f, x, roots, depth + 1);
        }
        return;
    }
    throw SympyError("solve cannot split polynomial into solvable factors");
}

} // namespace

std::vector<ExprPtr> solve(const ExprPtr &e, const ExprPtr &sym) {
    std::vector<ExprPtr> roots;
    solveImpl(e, sym, roots, 0);

    // Deduplicate and sort.
    std::vector<ExprPtr> unique;
    for (const auto &r : roots) {
        bool seen = false;
        for (const auto &u : unique)
            if (equals(r, u))
                seen = true;
        if (!seen)
            unique.push_back(r);
    }
    bool allConstant = true;
    for (const auto &r : unique)
        if (!isConstant(r))
            allConstant = false;
    if (allConstant) {
        std::sort(unique.begin(), unique.end(),
                  [](const ExprPtr &a, const ExprPtr &b) {
                      return approxDouble(a) < approxDouble(b);
                  });
    }
    return unique;
}

std::vector<ExprPtr> solve(const ExprPtr &e, const std::string &symbolName) {
    return solve(e, symbol(symbolName));
}

} // namespace sympy4dpp