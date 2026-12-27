//===- sympy4dpp_c.h - C ABI for the Sympy4dpp symbolic engine ------------===//
//
// Part of the dlangplus project. See LICENSE for details.
//
//===----------------------------------------------------------------------===//

#ifndef SYMPY4DPP_C_H
#define SYMPY4DPP_C_H

#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct sp4d_expr sp4d_expr;

typedef struct sp4d_expr_list {
    sp4d_expr **items;
    size_t count;
} sp4d_expr_list;

/* Constructors. Strings are UTF-8 and copied by the library. */
sp4d_expr *sp4d_integer(long long value);
sp4d_expr *sp4d_integer_str(const char *decimal);
sp4d_expr *sp4d_rational_str(const char *numerator, const char *denominator);
sp4d_expr *sp4d_symbol(const char *name);
sp4d_expr *sp4d_parse(const char *text);

/* Canonical arithmetic. Inputs are borrowed; results must be freed. */
sp4d_expr *sp4d_add(const sp4d_expr *a, const sp4d_expr *b);
sp4d_expr *sp4d_sub(const sp4d_expr *a, const sp4d_expr *b);
sp4d_expr *sp4d_mul(const sp4d_expr *a, const sp4d_expr *b);
sp4d_expr *sp4d_div(const sp4d_expr *a, const sp4d_expr *b);
sp4d_expr *sp4d_pow(const sp4d_expr *base, const sp4d_expr *exponent);
sp4d_expr *sp4d_neg(const sp4d_expr *a);

/* Transformations. */
sp4d_expr *sp4d_expand(const sp4d_expr *expr);
sp4d_expr *sp4d_factor(const sp4d_expr *expr);
sp4d_expr *sp4d_simplify(const sp4d_expr *expr);
sp4d_expr *sp4d_cancel(const sp4d_expr *expr);
sp4d_expr *sp4d_diff(const sp4d_expr *expr, const sp4d_expr *symbol,
                     unsigned order);
sp4d_expr *sp4d_integrate(const sp4d_expr *expr, const sp4d_expr *symbol);
sp4d_expr *sp4d_subs(const sp4d_expr *expr, const sp4d_expr *symbol,
                     const sp4d_expr *value);

/* Solve expr == 0 for symbol. Returns 0 on success, non-zero on error. */
int sp4d_solve(const sp4d_expr *expr, const sp4d_expr *symbol,
               sp4d_expr_list *out);
void sp4d_expr_list_free(sp4d_expr_list *out);

/* Printers / numeric evaluation. Returned strings use sp4d_free_string. */
char *sp4d_str(const sp4d_expr *expr);
char *sp4d_evalf(const sp4d_expr *expr, int digits);

/* Inspection. */
int sp4d_equals(const sp4d_expr *a, const sp4d_expr *b);
int sp4d_has_symbol(const sp4d_expr *expr, const char *name);

/* Memory management. */
void sp4d_free(sp4d_expr *expr);
void sp4d_free_string(char *text);

/* Last error message for the calling thread (empty when no error). */
const char *sp4d_last_error(void);

#ifdef __cplusplus
}
#endif

#endif /* SYMPY4DPP_C_H */