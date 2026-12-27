//===- sympy4dpp.hpp - Native C++ symbolic algebra core -------------------===//
//
// Part of the dlangplus project. See LICENSE for details.
//
// Sympy4dpp is a compact, native C++ computer algebra library modelled after
// SymPy's core expression model. It is intentionally dependency-light: the
// only third-party dependency is Boost.Multiprecision (header-only), used for
// arbitrary precision integers, rationals and numeric evaluation.
//
//===----------------------------------------------------------------------===//

#ifndef SYMPY4DPP_HPP
#define SYMPY4DPP_HPP

#include <boost/multiprecision/cpp_int.hpp>

#include <cstddef>
#include <initializer_list>
#include <map>
#include <memory>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace sympy4dpp {

using BigInt = boost::multiprecision::cpp_int;

class Expr;
using ExprPtr = std::shared_ptr<const Expr>;

enum class Kind {
    Integer,
    Rational,
    Symbol,
    Constant,
    Add,
    Mul,
    Pow,
    Function,
};

class SympyError : public std::runtime_error {
public:
    explicit SympyError(const std::string &msg) : std::runtime_error(msg) {}
};

class ParseError : public SympyError {
public:
    ParseError(const std::string &msg, std::size_t pos)
        : SympyError(msg + " at position " + std::to_string(pos)), pos_(pos) {}
    std::size_t position() const { return pos_; }

private:
    std::size_t pos_;
};

// Immutable expression node. All construction goes through the canonical
// factory functions below, which maintain SymPy-like automatic simplification.
class Expr {
public:
    Kind kind = Kind::Integer;

    // Integer value (den == 1), or normalized Rational numerator/denominator.
    BigInt num = 1;
    BigInt den = 1;

    // Symbol name, Constant name ("pi", "E", "I"), or Function name.
    std::string name;

    // Add: terms; Mul: coefficient (if not 1) followed by sorted factors;
    // Pow: [base, exponent]; Function: arguments.
    std::vector<ExprPtr> args;

    mutable std::size_t cachedHash = 0;
};

// --- Basic constructors ----------------------------------------------------

ExprPtr integer(long long value);
ExprPtr integer(const BigInt &value);
ExprPtr integer(const std::string &decimal);
ExprPtr rational(long long numerator, long long denominator);
ExprPtr rational(const BigInt &numerator, const BigInt &denominator);
ExprPtr rational(const std::string &numerator, const std::string &denominator);
ExprPtr symbol(const std::string &name);
ExprPtr constant(const std::string &name); // "pi", "E", "I"

// --- Canonical arithmetic --------------------------------------------------

ExprPtr add(const ExprPtr &a, const ExprPtr &b);
ExprPtr add(const std::vector<ExprPtr> &terms);
ExprPtr add(std::initializer_list<ExprPtr> terms);
ExprPtr mul(const ExprPtr &a, const ExprPtr &b);
ExprPtr mul(const std::vector<ExprPtr> &factors);
ExprPtr mul(std::initializer_list<ExprPtr> factors);
ExprPtr pow(const ExprPtr &base, const ExprPtr &exponent);
ExprPtr pow(const ExprPtr &base, long long exponent);
ExprPtr neg(const ExprPtr &a);
ExprPtr sub(const ExprPtr &a, const ExprPtr &b);
ExprPtr div(const ExprPtr &a, const ExprPtr &b);
ExprPtr function(const std::string &name, const ExprPtr &arg);

// --- Inspection ------------------------------------------------------------

bool equals(const ExprPtr &a, const ExprPtr &b);
bool isNumber(const ExprPtr &e);
bool isInteger(const ExprPtr &e);
bool isRational(const ExprPtr &e);
bool asInteger(const ExprPtr &e, BigInt &out);
bool asRational(const ExprPtr &e, BigInt &num, BigInt &den);
bool isConstant(const ExprPtr &e); // no free symbols
bool hasSymbol(const ExprPtr &e, const std::string &name);
std::vector<std::string> freeSymbols(const ExprPtr &e);

// --- Parser and printer ----------------------------------------------------

ExprPtr parse(const std::string &text);
std::string str(const ExprPtr &e);

// --- Transformations -------------------------------------------------------

ExprPtr expand(const ExprPtr &e);
ExprPtr factor(const ExprPtr &e);
ExprPtr simplify(const ExprPtr &e);
ExprPtr cancel(const ExprPtr &e);

ExprPtr diff(const ExprPtr &e, const ExprPtr &sym);
ExprPtr diff(const ExprPtr &e, const ExprPtr &sym, int order);
ExprPtr diff(const ExprPtr &e, const std::string &symbolName);

ExprPtr integrate(const ExprPtr &e, const ExprPtr &sym);

ExprPtr subs(const ExprPtr &e, const ExprPtr &sym, const ExprPtr &replacement);
ExprPtr subs(const ExprPtr &e, const std::string &symbolName,
             const ExprPtr &replacement);
ExprPtr subs(const ExprPtr &e,
             const std::vector<std::pair<ExprPtr, ExprPtr>> &replacements);

std::vector<ExprPtr> solve(const ExprPtr &e, const ExprPtr &sym);
std::vector<ExprPtr> solve(const ExprPtr &e, const std::string &symbolName);

// Numeric evaluation of a constant expression to `digits` significant digits.
std::string evalf(const ExprPtr &e, int digits = 15);

} // namespace sympy4dpp

#endif // SYMPY4DPP_HPP