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

