//===- sympy4dpp_c.cpp - C ABI implementation for Sympy4dpp ----------------===//
//
// Part of the dlangplus project. See LICENSE for details.
//
//===----------------------------------------------------------------------===//

#include "sympy4dpp_c.h"
#include "sympy4dpp.hpp"

#include <cstdlib>
#include <cstring>
#include <exception>
#include <new>
#include <string>
#include <vector>

struct sp4d_expr {
    sympy4dpp::ExprPtr impl;
};

namespace {

thread_local std::string g_lastError;

void clearError() { g_lastError.clear(); }
void setError(const std::string &msg) { g_lastError = msg; }

sp4d_expr *wrap(const sympy4dpp::ExprPtr &e) {
    if (!e)
        return nullptr;
    try {
        return new sp4d_expr{e};
    } catch (const std::exception &ex) {
        setError(ex.what());
        return nullptr;
    }
}

const sympy4dpp::ExprPtr *unwrap(const sp4d_expr *e) {
    if (!e || !e->impl) {
        setError("null expression handle");
        return nullptr;
    }
    return &e->impl;
}

char *copyString(const std::string &s) {
    char *out = static_cast<char *>(std::malloc(s.size() + 1));
    if (!out) {
        setError("out of memory");
        return nullptr;
    }
    std::memcpy(out, s.data(), s.size());
    out[s.size()] = '\0';
    return out;
}

#define SP4D_CATCH_ALL_RETURN(retval)                                          \
    catch (const std::exception &e) {                                          \
        setError(e.what());                                                    \
        return retval;                                                         \
    }                                                                          \
    catch (...) {                                                              \
        setError("unknown Sympy4dpp error");                                   \
        return retval;                                                         \
    }

} // namespace

extern "C" {

sp4d_expr *sp4d_integer(long long value) {
    clearError();
    try {
        return wrap(sympy4dpp::integer(value));
    }
    SP4D_CATCH_ALL_RETURN(nullptr)
}

sp4d_expr *sp4d_integer_str(const char *decimal) {
    clearError();
    if (!decimal) {
        setError("null integer literal");
        return nullptr;
    }
    try {
        return wrap(sympy4dpp::integer(std::string(decimal)));
    }
    SP4D_CATCH_ALL_RETURN(nullptr)
}

sp4d_expr *sp4d_rational_str(const char *numerator, const char *denominator) {
    clearError();
    if (!numerator || !denominator) {
        setError("null rational component");
        return nullptr;
    }
    try {
        return wrap(sympy4dpp::rational(std::string(numerator),
                                        std::string(denominator)));
    }
    SP4D_CATCH_ALL_RETURN(nullptr)
}

sp4d_expr *sp4d_symbol(const char *name) {
    clearError();
    if (!name) {
        setError("null symbol name");
        return nullptr;
    }
    try {
        return wrap(sympy4dpp::symbol(std::string(name)));
    }
    SP4D_CATCH_ALL_RETURN(nullptr)
}

sp4d_expr *sp4d_parse(const char *text) {
    clearError();
    if (!text) {
        setError("null expression text");
        return nullptr;
    }
    try {
        return wrap(sympy4dpp::parse(std::string(text)));
    }
    SP4D_CATCH_ALL_RETURN(nullptr)
}

#define SP4D_BINARY(name, op)                                                  \
    sp4d_expr *name(const sp4d_expr *a, const sp4d_expr *b) {                  \
        clearError();                                                          \
        const auto *pa = unwrap(a);                                            \
        const auto *pb = unwrap(b);                                            \
        if (!pa)                                                               \
            return nullptr;                                                    \
        if (!pb)                                                               \
            return nullptr;                                                    \
        try {                                                                  \
            return wrap(sympy4dpp::op(*pa, *pb));                              \
        }                                                                      \
        SP4D_CATCH_ALL_RETURN(nullptr)                                         \
    }

SP4D_BINARY(sp4d_add, add)
SP4D_BINARY(sp4d_sub, sub)
SP4D_BINARY(sp4d_mul, mul)
SP4D_BINARY(sp4d_div, div)
SP4D_BINARY(sp4d_pow, pow)

#undef SP4D_BINARY

sp4d_expr *sp4d_neg(const sp4d_expr *a) {
    clearError();
    const auto *pa = unwrap(a);
    if (!pa)
        return nullptr;
    try {
        return wrap(sympy4dpp::neg(*pa));
    }
    SP4D_CATCH_ALL_RETURN(nullptr)
}

#define SP4D_UNARY(name, op)                                                   \
    sp4d_expr *name(const sp4d_expr *expr) {                                   \
        clearError();                                                          \
        const auto *p = unwrap(expr);                                          \
        if (!p)                                                                \
            return nullptr;                                                    \
        try {                                                                  \
            return wrap(sympy4dpp::op(*p));                                    \
        }                                                                      \
        SP4D_CATCH_ALL_RETURN(nullptr)                                         \
    }

