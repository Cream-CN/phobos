/**
 * blas4dpp — a compact, header-only "quasi Level 3" BLAS for D++.
 *
 * Scope:
 *   Real and complex dense Level-3 BLAS:
 *     gemm, symm, hemm, syrk, herk, syr2k, her2k, trmm, trsm
 *   for single/double real and single/double complex.
 *
 *   Deliberately omitted (considered too niche / non-standard for a compact
 *   core): gemm3m, gemmt, packed storage variants, kernel entry points and
 *   half/quadruple precision extensions.
 *
 * ABI compatibility:
 *   Every routine is exported both with the Fortran BLAS symbol names used by
 *   OpenBLAS (sgemm_, dgemm_, cgemm_, ..., ztrsm_) and with the CBLAS symbol
 *   names (cblas_sgemm, ..., cblas_ztrsm).
 *   `blasint` is 32-bit `int` (OpenBLAS LP64 build default).  Complex values
 *   are laid out as pairs of real components (re, im), matching Fortran/C
 *   complex memory representation.
 *
 * Storage conventions follow BLAS exactly:
 *   - Fortran entry points are column-major.
 *   - CBLAS entry points accept CblasRowMajor / CblasColMajor.
 *   - Matrix arguments are always passed without transposition; `trans`,
 *     `side`, `uplo` and `diag` select the operation.
 *
 * Boost Software License - Version 1.0
 */
module std.blas4dpp;

alias blasint = int;

/// C-compatible single precision complex value (Fortran COMPLEX / C99 float _Complex layout).
struct ComplexF
{
    float re;
    float im;
}

/// C-compatible double precision complex value (Fortran COMPLEX*16 / C99 double _Complex layout).
struct ComplexD
{
    double re;
    double im;
}

// CBLAS constants (same numeric values as OpenBLAS / standard cblas.h).
enum : int
{
    CblasRowMajor = 101,
    CblasColMajor = 102,

    CblasNoTrans = 111,
    CblasTrans = 112,
    CblasConjTrans = 113,

    CblasUpper = 121,
    CblasLower = 122,

    CblasNonUnit = 131,
    CblasUnit = 132,

    CblasLeft = 141,
    CblasRight = 142
}

alias CBLAS_ORDER = int;
alias CBLAS_TRANSPOSE = int;
alias CBLAS_UPLO = int;
alias CBLAS_DIAG = int;
alias CBLAS_SIDE = int;

// ---------------------------------------------------------------------------
// Scalar helpers
// ---------------------------------------------------------------------------

