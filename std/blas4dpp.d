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

private template isComplexScalar(T)
{
    enum bool isComplexScalar = is(T == ComplexF) || is(T == ComplexD);
}

private template RealOf(T)
{
    static if (is(T == ComplexF))
        alias RealOf = float;
    else static if (is(T == ComplexD))
        alias RealOf = double;
    else
        alias RealOf = T;
}

private pragma(inline, true) char blasUpper(char c) pure nothrow @nogc @safe
{
    return (c >= 'a' && c <= 'z') ? cast(char)(c - ('a' - 'A')) : c;
}

private bool validTransChar(char c) pure nothrow @nogc @safe
{
    return c == 'N' || c == 'T' || c == 'C';
}

private bool validSideChar(char c) pure nothrow @nogc @safe
{
    return c == 'L' || c == 'R';
}

private bool validUploChar(char c) pure nothrow @nogc @safe
{
    return c == 'U' || c == 'L';
}

private bool validDiagChar(char c) pure nothrow @nogc @safe
{
    return c == 'U' || c == 'N';
}

private bool validLd(bool rowMajor, int ld, int rows, int cols) pure nothrow @nogc @safe
{
    if (ld < 1 || rows < 1 || cols < 1)
        return false;
    const int need = rowMajor ? cols : rows;
    return ld >= need;
}

private pragma(inline, true) size_t matIndex(bool RM, int ld, int r, int c) pure nothrow @nogc @safe
{
    return RM ? cast(size_t)r * cast(size_t)ld + cast(size_t)c
              : cast(size_t)c * cast(size_t)ld + cast(size_t)r;
}

private pragma(inline, true) T zeroT(T)() pure nothrow @nogc @safe
{
    static if (isComplexScalar!T)
        return makeComplex!T(cast(RealOf!T)0, cast(RealOf!T)0);
    else
        return cast(T)0;
}

private pragma(inline, true) T oneT(T)() pure nothrow @nogc @safe
{
    static if (isComplexScalar!T)
        return makeComplex!T(cast(RealOf!T)1, cast(RealOf!T)0);
    else
        return cast(T)1;
}

private pragma(inline, true) T fromRealT(T)(RealOf!T v) pure nothrow @nogc @safe
{
    static if (isComplexScalar!T)
        return makeComplex!T(v, cast(RealOf!T)0);
    else
        return v;
}

private pragma(inline, true) T makeComplex(T)(RealOf!T re, RealOf!T im) pure nothrow @nogc @safe
{
    static if (isComplexScalar!T)
    {
        T r;
        r.re = re;
        r.im = im;
        return r;
    }
    else
    {
        return re;
    }
}

private pragma(inline, true) RealOf!T realPartT(T)(T v) pure nothrow @nogc @safe
{
    static if (isComplexScalar!T)
        return v.re;
    else
        return v;
}

private pragma(inline, true) RealOf!T imagPartT(T)(T v) pure nothrow @nogc @safe
{
    static if (isComplexScalar!T)
        return v.im;
    else
        return cast(RealOf!T)0;
}

private pragma(inline, true) T realOnlyT(T)(T v) pure nothrow @nogc @safe
{
    static if (isComplexScalar!T)
        return makeComplex!T(v.re, cast(RealOf!T)0);
    else
        return v;
}

private pragma(inline, true) T addT(T)(T a, T b) pure nothrow @nogc @safe
{
    static if (isComplexScalar!T)
        return makeComplex!T(a.re + b.re, a.im + b.im);
    else
        return a + b;
}

private pragma(inline, true) T subT(T)(T a, T b) pure nothrow @nogc @safe
{
    static if (isComplexScalar!T)
        return makeComplex!T(a.re - b.re, a.im - b.im);
    else
        return a - b;
}

private pragma(inline, true) T mulT(T)(T a, T b) pure nothrow @nogc @safe
{
    static if (isComplexScalar!T)
        return makeComplex!T(a.re * b.re - a.im * b.im,
                            a.re * b.im + a.im * b.re);
    else
        return a * b;
}

private pragma(inline, true) T divT(T)(T a, T b) pure nothrow @nogc @safe
{
    static if (isComplexScalar!T)
    {
        auto den = b.re * b.re + b.im * b.im;
        return makeComplex!T((a.re * b.re + a.im * b.im) / den,
                             (a.im * b.re - a.re * b.im) / den);
    }
    else
        return a / b;
}

private pragma(inline, true) T negT(T)(T a) pure nothrow @nogc @safe
{
    static if (isComplexScalar!T)
        return makeComplex!T(-a.re, -a.im);
    else
        return -a;
}

private pragma(inline, true) T conjT(T)(T a) pure nothrow @nogc @safe
{
    static if (isComplexScalar!T)
        return makeComplex!T(a.re, -a.im);
    else
        return a;
}

private pragma(inline, true) T scaleRealT(T)(T a, RealOf!T s) pure nothrow @nogc @safe
{
    static if (isComplexScalar!T)
        return makeComplex!T(a.re * s, a.im * s);
    else
        return a * s;
}

private pragma(inline, true) bool isZeroT(T)(T a) pure nothrow @nogc @safe
{
    static if (isComplexScalar!T)
        return a.re == 0 && a.im == 0;
    else
        return a == 0;
}

// ---------------------------------------------------------------------------
// Matrix access helpers
// ---------------------------------------------------------------------------

/// Fetch logical (i,j) of op(M), where op is N, T or C (conj transpose).
private pragma(inline, true) T opGet(T, bool RM)(const(T)* M, int ld, char trans, int i, int j)
{
    if (trans == 'N')
        return M[matIndex(RM, ld, i, j)];
    T v = M[matIndex(RM, ld, j, i)];
    static if (isComplexScalar!T)
    {
        if (trans == 'C')
            v = conjT(v);
    }
    return v;
}

/// Fetch logical (i,j) of symmetric matrix A (no conjugation, as in syrk/symm).
private pragma(inline, true) T symGet(T, bool RM)(const(T)* A, int ld, char uplo, int i, int j)
{
    int r = i, c = j;
    if ((uplo == 'U' && i > j) || (uplo == 'L' && i < j))
    {
        r = j;
        c = i;
    }
    return A[matIndex(RM, ld, r, c)];
}

/// Fetch logical (i,j) of a Hermitian matrix: stored triangle, conjugate mirror,
/// and diagonal imaginary parts are ignored (treated as zero).
private pragma(inline, true) T hermGet(T, bool RM)(const(T)* A, int ld, char uplo, int i, int j)
{
    if (i == j)
        return realOnlyT!T(A[matIndex(RM, ld, i, i)]);
    if ((uplo == 'U' && i < j) || (uplo == 'L' && i > j))
        return A[matIndex(RM, ld, i, j)];
    return conjT!T(A[matIndex(RM, ld, j, i)]);
}

/// Fetch logical (i,j) of triangular op(A), honoring uplo/diag, with implicit zeros
/// outside the stored triangle and implicit unit diagonal.
private pragma(inline, true) T triGet(T, bool RM)(const(T)* A, int ld, char uplo, char trans,
                                                   char diag, int i, int j)
{
    int r, c;
    bool doConj = false;
    if (trans == 'N')
    {
        r = i;
        c = j;
    }
    else
    {
        r = j;
        c = i;
        static if (isComplexScalar!T)
            doConj = (trans == 'C');
    }

    bool inTriangle = (uplo == 'U') ? (r <= c) : (r >= c);
    if (!inTriangle)
        return zeroT!T();
    if (diag == 'U' && r == c)
        return oneT!T();

    T v = A[matIndex(RM, ld, r, c)];
    static if (isComplexScalar!T)
    {
        if (doConj)
            v = conjT(v);
    }
    return v;
}

/// Logical op(A) fetch for the rank-k family.  For Hermitian rank-k updates,
/// non-'N' trans means conjugate transpose (BLAS `cherk`/`zherk`/`her2k`
/// convention); for symmetric rank-k updates, 'C' on complex is treated as an
/// ordinary transpose, matching symmetric (non-conjugate) semantics.
private pragma(inline, true) T rkOpGet(T, bool RM, bool Hermitian)(const(T)* A, int ld,
                                                                   char trans, int i, int j)
{
    if (trans == 'N')
        return A[matIndex(RM, ld, i, j)];
    T v = A[matIndex(RM, ld, j, i)];
    static if (isComplexScalar!T)
    {
        if (Hermitian || trans == 'C')
            v = conjT(v);
    }
    return v;
}

// ---------------------------------------------------------------------------
// Core kernels (layout-generic)
// ---------------------------------------------------------------------------

private template GemmBlock(T)
{
    static if (isComplexScalar!T)
    {
        enum int MB = 24;
        enum int NB = 24;
        enum int KB = 16;
    }
    else
    {
        enum int MB = 48;
        enum int NB = 48;
        enum int KB = 32;
    }
}

private void gemmScaleOnly(T, bool RM)(T beta, T* C, int ldc, int m, int n)
{
    if (isZeroT(beta))
    {
        foreach (j; 0 .. n)
            foreach (i; 0 .. m)
                C[matIndex(RM, ldc, i, j)] = zeroT!T();
    }
    else
    {
        foreach (j; 0 .. n)
            foreach (i; 0 .. m)
            {
                const ci = matIndex(RM, ldc, i, j);
                C[ci] = mulT(beta, C[ci]);
            }
    }
}

/// Cache-blocked GEMM with packed A/B tiles.  The micro-kernel works on
/// contiguous buffers and keeps a C tile resident while walking k, which both
/// reduces cache traffic and lets the backend vectorize the inner loop.
private void gemmCore(T, bool RM)(char transA, char transB, int m, int n, int k,
                                  T alpha, const(T)* A, int lda,
                                  const(T)* B, int ldb,
                                  T beta, T* C, int ldc)
{
    if (m <= 0 || n <= 0)
        return;

    const ta = blasUpper(transA);
    const tb = blasUpper(transB);
    if (!validTransChar(ta) || !validTransChar(tb))
        return;
    if (C is null || !validLd(RM, ldc, m, n))
        return;

    if (isZeroT(alpha) || k <= 0)
    {
        gemmScaleOnly!(T, RM)(beta, C, ldc, m, n);
        return;
    }
    if (A is null || B is null)
        return;
    const int aRows = (ta == 'N') ? m : k;
    const int aCols = (ta == 'N') ? k : m;
    const int bRows = (tb == 'N') ? k : n;
    const int bCols = (tb == 'N') ? n : k;
    if (!validLd(RM, lda, aRows, aCols) || !validLd(RM, ldb, bRows, bCols))
        return;

    enum int MB = GemmBlock!T.MB;
    enum int NB = GemmBlock!T.NB;
    enum int KB = GemmBlock!T.KB;

    T[MB * KB] Ap;
    T[KB * NB] Bp;
    T[MB * NB] Cbuf;

    for (int i0 = 0; i0 < m; i0 += MB)
    {
        const int ml = (m - i0 > MB) ? MB : (m - i0);
        for (int j0 = 0; j0 < n; j0 += NB)
        {
            const int nl = (n - j0 > NB) ? NB : (n - j0);

            foreach (i; 0 .. ml)
                foreach (j; 0 .. nl)
                    Cbuf[i * NB + j] = zeroT!T();

            for (int p0 = 0; p0 < k; p0 += KB)
            {
                const int kl = (k - p0 > KB) ? KB : (k - p0);

                // Pack op(A) tile: row i, column p, into Ap[i*KB + p].
                if (ta == 'N')
                {
                    foreach (i; 0 .. ml)
                        foreach (p; 0 .. kl)
                            Ap[i * KB + p] = A[matIndex(RM, lda, i0 + i, p0 + p)];
                }
                else
                {
                    static if (isComplexScalar!T)
                    {
                        if (ta == 'C')
                        {
                            foreach (i; 0 .. ml)
                                foreach (p; 0 .. kl)
                                    Ap[i * KB + p] = conjT!T(A[matIndex(RM, lda, p0 + p, i0 + i)]);
                        }
                        else
                        {
                            foreach (i; 0 .. ml)
                                foreach (p; 0 .. kl)
                                    Ap[i * KB + p] = A[matIndex(RM, lda, p0 + p, i0 + i)];
                        }
                    }
                    else
                    {
                        foreach (i; 0 .. ml)
                            foreach (p; 0 .. kl)
                                Ap[i * KB + p] = A[matIndex(RM, lda, p0 + p, i0 + i)];
                    }
                }

                // Pack op(B) tile: row p, column j, into Bp[p*NB + j].
                if (tb == 'N')
                {
                    foreach (p; 0 .. kl)
                        foreach (j; 0 .. nl)
                            Bp[p * NB + j] = B[matIndex(RM, ldb, p0 + p, j0 + j)];
                }
                else
                {
                    static if (isComplexScalar!T)
                    {
                        if (tb == 'C')
                        {
                            foreach (p; 0 .. kl)
                                foreach (j; 0 .. nl)
                                    Bp[p * NB + j] = conjT!T(B[matIndex(RM, ldb, j0 + j, p0 + p)]);
                        }
                        else
                        {
                            foreach (p; 0 .. kl)
                                foreach (j; 0 .. nl)
                                    Bp[p * NB + j] = B[matIndex(RM, ldb, j0 + j, p0 + p)];
                        }
                    }
                    else
                    {
                        foreach (p; 0 .. kl)
                            foreach (j; 0 .. nl)
                                Bp[p * NB + j] = B[matIndex(RM, ldb, j0 + j, p0 + p)];
                    }
                }

                // Micro-kernel: Cbuf[i, j] += sum_p Ap[i, p] * Bp[p, j].
                // Specialized scalar loops keep the inner dimension contiguous.
                static if (isComplexScalar!T)
                {
                    alias R = RealOf!T;
                    foreach (i; 0 .. ml)
                    {
                        const size_t cRow = i * NB;
                        const size_t aRow = i * KB;
                        foreach (p; 0 .. kl)
                        {
                            const R ar = Ap[aRow + p].re;
                            const R ai = Ap[aRow + p].im;
                            const size_t bRow = p * NB;
                            foreach (j; 0 .. nl)
                            {
                                const R br = Bp[bRow + j].re;
                                const R bi = Bp[bRow + j].im;
                                Cbuf[cRow + j].re += ar * br - ai * bi;
                                Cbuf[cRow + j].im += ar * bi + ai * br;
                            }
                        }
                    }
                }
                else
                {
                    foreach (i; 0 .. ml)
                    {
                        const size_t cRow = i * NB;
                        const size_t aRow = i * KB;
                        foreach (p; 0 .. kl)
                        {
                            const T av = Ap[aRow + p];
                            const size_t bRow = p * NB;
                            foreach (j; 0 .. nl)
                                Cbuf[cRow + j] += av * Bp[bRow + j];
                        }
                    }
                }
            }

            if (isZeroT(beta))
            {
                foreach (i; 0 .. ml)
                    foreach (j; 0 .. nl)
                    {
                        const ci = matIndex(RM, ldc, i0 + i, j0 + j);
                        C[ci] = mulT(alpha, Cbuf[i * NB + j]);
                    }
            }
            else
            {
                foreach (i; 0 .. ml)
                    foreach (j; 0 .. nl)
                    {
                        const ci = matIndex(RM, ldc, i0 + i, j0 + j);
                        C[ci] = addT(mulT(alpha, Cbuf[i * NB + j]), mulT(beta, C[ci]));
                    }
            }
        }
    }
}

private void materializeTriangle(T, bool RM, bool Hermitian)(T* dst, const(T)* A, int lda,
                                                              char uplo, int dim)
{
    foreach (j; 0 .. dim)
        foreach (i; 0 .. dim)
        {
            static if (Hermitian)
                dst[matIndex(RM, dim, i, j)] = hermGet!(T, RM)(A, lda, uplo, i, j);
            else
                dst[matIndex(RM, dim, i, j)] = symGet!(T, RM)(A, lda, uplo, i, j);
        }
}

/// Symmetric matrix multiply.  The full symmetric/Hermitian operand is
/// materialized once and the operation is forwarded to the blocked GEMM
/// kernel, which is much faster than the naive triple loop for large sizes.
private void symmCore(T, bool RM)(char side, char uplo, int m, int n,
                                  T alpha, const(T)* A, int lda,
                                  const(T)* B, int ldb,
                                  T beta, T* C, int ldc)
{
    if (m <= 0 || n <= 0)
        return;

    const sd = blasUpper(side);
    const ul = blasUpper(uplo);
    if (!validSideChar(sd) || !validUploChar(ul))
        return;
    if (A is null || B is null || C is null)
        return;
    const int dim = (sd == 'L') ? m : n;
    if (!validLd(RM, lda, dim, dim) || !validLd(RM, ldb, m, n) ||
        !validLd(RM, ldc, m, n))
        return;
    const size_t dimSz = cast(size_t) dim;
    T[] full = new T[dimSz * dimSz];
    materializeTriangle!(T, RM, false)(full.ptr, A, lda, ul, dim);

    if (sd == 'L')
        gemmCore!(T, RM)('N', 'N', m, n, m, alpha, full.ptr, dim,
                         B, ldb, beta, C, ldc);
    else
        gemmCore!(T, RM)('N', 'N', m, n, n, alpha, B, ldb,
                         full.ptr, dim, beta, C, ldc);
}

private void hemmCore(T, bool RM)(char side, char uplo, int m, int n,
                                  T alpha, const(T)* A, int lda,
                                  const(T)* B, int ldb,
                                  T beta, T* C, int ldc)
{
    if (m <= 0 || n <= 0)
        return;

    const sd = blasUpper(side);
    const ul = blasUpper(uplo);
    if (!validSideChar(sd) || !validUploChar(ul))
        return;
    if (A is null || B is null || C is null)
        return;
    const int dim = (sd == 'L') ? m : n;
    if (!validLd(RM, lda, dim, dim) || !validLd(RM, ldb, m, n) ||
        !validLd(RM, ldc, m, n))
        return;
    const size_t dimSz = cast(size_t) dim;
    T[] full = new T[dimSz * dimSz];
    materializeTriangle!(T, RM, true)(full.ptr, A, lda, ul, dim);

    if (sd == 'L')
        gemmCore!(T, RM)('N', 'N', m, n, m, alpha, full.ptr, dim,
                         B, ldb, beta, C, ldc);
    else
        gemmCore!(T, RM)('N', 'N', m, n, n, alpha, B, ldb,
                         full.ptr, dim, beta, C, ldc);
}

private void syrkScaleOnly(T, bool RM)(char ul, T* C, int ldc, int n, T beta)
{
    foreach (j; 0 .. n)
    {
        const int iStart = (ul == 'U') ? 0 : j;
        const int iEnd = (ul == 'U') ? j + 1 : n;
        foreach (i; iStart .. iEnd)
        {
            const ci = matIndex(RM, ldc, i, j);
            C[ci] = isZeroT(beta) ? zeroT!T() : mulT(beta, C[ci]);
        }
    }
}

private void herkScaleOnly(T, bool RM)(char ul, T* C, int ldc, int n, RealOf!T beta)
{
    foreach (j; 0 .. n)
    {
        const int iStart = (ul == 'U') ? 0 : j;
        const int iEnd = (ul == 'U') ? j + 1 : n;
        foreach (i; iStart .. iEnd)
        {
            const ci = matIndex(RM, ldc, i, j);
            T v = (beta == 0) ? zeroT!T() : scaleRealT!T(C[ci], beta);
            if (i == j)
                v = realOnlyT!T(v);
            C[ci] = v;
        }
    }
}

private void finishSyrkTri(T, bool RM)(char ul, T* C, int ldc, const(T)* tmp, int n, T beta)
{
    foreach (j; 0 .. n)
    {
        const int iStart = (ul == 'U') ? 0 : j;
        const int iEnd = (ul == 'U') ? j + 1 : n;
        foreach (i; iStart .. iEnd)
        {
            const ci = matIndex(RM, ldc, i, j);
            T v = tmp[matIndex(RM, n, i, j)];
            if (!isZeroT(beta))
                v = addT(v, mulT(beta, C[ci]));
            C[ci] = v;
        }
    }
}

private void finishHerkTri(T, bool RM)(char ul, T* C, int ldc, const(T)* tmp, int n, RealOf!T beta)
{
    foreach (j; 0 .. n)
    {
        const int iStart = (ul == 'U') ? 0 : j;
        const int iEnd = (ul == 'U') ? j + 1 : n;
        foreach (i; iStart .. iEnd)
        {
            const ci = matIndex(RM, ldc, i, j);
            T v = tmp[matIndex(RM, n, i, j)];
            if (beta != 0)
                v = addT(v, scaleRealT!T(C[ci], beta));
            if (i == j)
                v = realOnlyT!T(v);
            C[ci] = v;
        }
    }
}

// Fallback for the non-standard csyrk/zsyrk TRANS='C' interpretation.
private void syrkCoreFallback(T, bool RM)(char ul, char tr, int n, int k,
                                           T alpha, const(T)* A, int lda,
                                           T beta, T* C, int ldc)
{
    foreach (j; 0 .. n)
    {
        const int iStart = (ul == 'U') ? 0 : j;
        const int iEnd = (ul == 'U') ? j + 1 : n;
        foreach (i; iStart .. iEnd)
        {
            T sum = zeroT!T();
            foreach (p; 0 .. k)
            {
                T aip = rkOpGet!(T, RM, false)(A, lda, tr, i, p);
                T ajp = rkOpGet!(T, RM, false)(A, lda, tr, j, p);
                sum = addT(sum, mulT(aip, ajp));
            }
            const ci = matIndex(RM, ldc, i, j);
            T scaled = mulT(alpha, sum);
            if (isZeroT(beta))
                C[ci] = scaled;
            else
                C[ci] = addT(scaled, mulT(beta, C[ci]));
        }
    }
}

private void syr2kCoreFallback(T, bool RM)(char ul, char tr, int n, int k,
                                            T alpha, const(T)* A, int lda,
                                            const(T)* B, int ldb,
                                            T beta, T* C, int ldc)
{
    foreach (j; 0 .. n)
    {
        const int iStart = (ul == 'U') ? 0 : j;
        const int iEnd = (ul == 'U') ? j + 1 : n;
        foreach (i; iStart .. iEnd)
        {
            T sum = zeroT!T();
            foreach (p; 0 .. k)
            {
                T aip = rkOpGet!(T, RM, false)(A, lda, tr, i, p);
                T ajp = rkOpGet!(T, RM, false)(A, lda, tr, j, p);
                T bip = rkOpGet!(T, RM, false)(B, ldb, tr, i, p);
                T bjp = rkOpGet!(T, RM, false)(B, ldb, tr, j, p);
                sum = addT(sum, addT(mulT(aip, bjp), mulT(bip, ajp)));
            }
            const ci = matIndex(RM, ldc, i, j);
            T scaled = mulT(alpha, sum);
            if (isZeroT(beta))
                C[ci] = scaled;
            else
                C[ci] = addT(scaled, mulT(beta, C[ci]));
        }
    }
}

/// Symmetric rank-k update: implemented as a blocked GEMM into a temporary
/// full matrix, followed by a copy into the requested triangle.
private void syrkCore(T, bool RM)(char uplo, char trans, int n, int k,
                                  T alpha, const(T)* A, int lda,
                                  T beta, T* C, int ldc)
{
    if (n <= 0)
        return;
    const ul = blasUpper(uplo);
    const tr = blasUpper(trans);
    if (!validUploChar(ul) || !validTransChar(tr))
        return;
    if (C is null || !validLd(RM, ldc, n, n))
        return;
    if (k <= 0 || isZeroT(alpha))
    {
        syrkScaleOnly!(T, RM)(ul, C, ldc, n, beta);
        return;
    }
    if (A is null)
        return;
    const int aRows = (tr == 'N') ? n : k;
    const int aCols = (tr == 'N') ? k : n;
    if (!validLd(RM, lda, aRows, aCols))
        return;
    if (tr == 'C')
    {
        syrkCoreFallback!(T, RM)(ul, tr, n, k, alpha, A, lda, beta, C, ldc);
        return;
    }

    const char ta = (tr == 'N') ? 'N' : 'T';
    const char tb = (tr == 'N') ? 'T' : 'N';
    T[] tmp = new T[cast(size_t)n * cast(size_t)n];
    gemmCore!(T, RM)(ta, tb, n, n, k, alpha, A, lda, A, lda,
                     zeroT!T(), tmp.ptr, n);
    finishSyrkTri!(T, RM)(ul, C, ldc, tmp.ptr, n, beta);
}

private void herkCore(T, bool RM)(char uplo, char trans, int n, int k,
                                  RealOf!T alpha, const(T)* A, int lda,
                                  RealOf!T beta, T* C, int ldc)
{
    if (n <= 0)
        return;
    const ul = blasUpper(uplo);
    char tr = blasUpper(trans);
    if (!validUploChar(ul) || !validTransChar(tr))
        return;
    if (tr == 'T')
        tr = 'C';
    if (C is null || !validLd(RM, ldc, n, n))
        return;
    if (k <= 0 || alpha == 0)
    {
        herkScaleOnly!(T, RM)(ul, C, ldc, n, beta);
        return;
    }
    if (A is null)
        return;
    const int aRows = (tr == 'N') ? n : k;
    const int aCols = (tr == 'N') ? k : n;
    if (!validLd(RM, lda, aRows, aCols))
        return;

    const char ta = (tr == 'N') ? 'N' : 'C';
    const char tb = (tr == 'N') ? 'C' : 'N';
    T[] tmp = new T[cast(size_t)n * cast(size_t)n];
    gemmCore!(T, RM)(ta, tb, n, n, k, fromRealT!T(alpha), A, lda, A, lda,
                     zeroT!T(), tmp.ptr, n);
    finishHerkTri!(T, RM)(ul, C, ldc, tmp.ptr, n, beta);
}

/// Symmetric rank-2k update via two blocked GEMM passes into a temporary.
private void syr2kCore(T, bool RM)(char uplo, char trans, int n, int k,
                                   T alpha, const(T)* A, int lda,
                                   const(T)* B, int ldb,
                                   T beta, T* C, int ldc)
{
    if (n <= 0)
        return;
    const ul = blasUpper(uplo);
    const tr = blasUpper(trans);
    if (!validUploChar(ul) || !validTransChar(tr))
        return;
    if (C is null || !validLd(RM, ldc, n, n))
        return;
    if (k <= 0 || isZeroT(alpha))
    {
        syrkScaleOnly!(T, RM)(ul, C, ldc, n, beta);
        return;
    }
    if (A is null || B is null)
        return;
    const int aRows = (tr == 'N') ? n : k;
    const int aCols = (tr == 'N') ? k : n;
    if (!validLd(RM, lda, aRows, aCols) || !validLd(RM, ldb, aRows, aCols))
        return;
    if (tr == 'C')
    {
        syr2kCoreFallback!(T, RM)(ul, tr, n, k, alpha, A, lda, B, ldb, beta, C, ldc);
        return;
    }

    const char ta = (tr == 'N') ? 'N' : 'T';
    const char tb = (tr == 'N') ? 'T' : 'N';
    T[] tmp = new T[cast(size_t)n * cast(size_t)n];
    gemmCore!(T, RM)(ta, tb, n, n, k, alpha, A, lda, B, ldb,
                     zeroT!T(), tmp.ptr, n);
    gemmCore!(T, RM)(ta, tb, n, n, k, alpha, B, ldb, A, lda,
                     oneT!T(), tmp.ptr, n);
    finishSyrkTri!(T, RM)(ul, C, ldc, tmp.ptr, n, beta);
}

private void her2kCore(T, bool RM)(char uplo, char trans, int n, int k,
                                   T alpha, const(T)* A, int lda,
                                   const(T)* B, int ldb,
                                   RealOf!T beta, T* C, int ldc)
{
    if (n <= 0)
        return;
    const ul = blasUpper(uplo);
    char tr = blasUpper(trans);
    if (!validUploChar(ul) || !validTransChar(tr))
        return;
    if (tr == 'T')
        tr = 'C';
    if (C is null || !validLd(RM, ldc, n, n))
        return;
    if (k <= 0 || isZeroT(alpha))
    {
        herkScaleOnly!(T, RM)(ul, C, ldc, n, beta);
        return;
    }
    if (A is null || B is null)
        return;
    const int aRows = (tr == 'N') ? n : k;
    const int aCols = (tr == 'N') ? k : n;
    if (!validLd(RM, lda, aRows, aCols) || !validLd(RM, ldb, aRows, aCols))
        return;

    const char ta = (tr == 'N') ? 'N' : 'C';
    const char tb = (tr == 'N') ? 'C' : 'N';
    const T alphaConj = conjT!T(alpha);
    T[] tmp = new T[cast(size_t)n * cast(size_t)n];
    gemmCore!(T, RM)(ta, tb, n, n, k, alpha, A, lda, B, ldb,
                     zeroT!T(), tmp.ptr, n);
    gemmCore!(T, RM)(ta, tb, n, n, k, alphaConj, B, ldb, A, lda,
                     oneT!T(), tmp.ptr, n);
    finishHerkTri!(T, RM)(ul, C, ldc, tmp.ptr, n, beta);
}

private void trmmCore(T, bool RM)(char side, char uplo, char trans, char diag,
                                  int m, int n, T alpha,
                                  const(T)* A, int lda, T* B, int ldb)
{
    const sd = blasUpper(side);
    const ul = blasUpper(uplo);
    const tr = blasUpper(trans);
    const dg = blasUpper(diag);

    if (m <= 0 || n <= 0)
        return;
    if (!validSideChar(sd) || !validUploChar(ul) ||
        !validTransChar(tr) || !validDiagChar(dg))
        return;
    if (B is null || !validLd(RM, ldb, m, n))
        return;
    if (!isZeroT(alpha))
    {
        const int dim = (sd == 'L') ? m : n;
        if (A is null || !validLd(RM, lda, dim, dim))
            return;
    }

    if (isZeroT(alpha))
    {
        foreach (j; 0 .. n)
            foreach (i; 0 .. m)
                B[matIndex(RM, ldb, i, j)] = zeroT!T();
        return;
    }

    const bool lower = (ul == 'L') ^ (tr != 'N');

    if (sd == 'L')
    {
        T[] col = new T[m];
        foreach (j; 0 .. n)
        {
            foreach (i; 0 .. m)
                col[i] = B[matIndex(RM, ldb, i, j)];
            foreach (i; 0 .. m)
            {
                T sum = zeroT!T();
                const int pStart = lower ? 0 : i;
                const int pEnd = lower ? i + 1 : m;
                foreach (p; pStart .. pEnd)
                    sum = addT(sum, mulT(triGet!(T, RM)(A, lda, ul, tr, dg, i, p), col[p]));
                B[matIndex(RM, ldb, i, j)] = mulT(alpha, sum);
            }
        }
    }
    else
    {
        T[] row = new T[n];
        foreach (i; 0 .. m)
        {
            foreach (j; 0 .. n)
                row[j] = B[matIndex(RM, ldb, i, j)];
            foreach (j; 0 .. n)
            {
                T sum = zeroT!T();
                const int pStart = lower ? j : 0;
                const int pEnd = lower ? n : j + 1;
                foreach (p; pStart .. pEnd)
                    sum = addT(sum, mulT(row[p], triGet!(T, RM)(A, lda, ul, tr, dg, p, j)));
                B[matIndex(RM, ldb, i, j)] = mulT(alpha, sum);
            }
        }
    }
}

private void trsmCore(T, bool RM)(char side, char uplo, char trans, char diag,
                                  int m, int n, T alpha,
                                  const(T)* A, int lda, T* B, int ldb)
{
    const sd = blasUpper(side);
    const ul = blasUpper(uplo);
    const tr = blasUpper(trans);
    const dg = blasUpper(diag);

    if (m <= 0 || n <= 0)
        return;
    if (!validSideChar(sd) || !validUploChar(ul) ||
        !validTransChar(tr) || !validDiagChar(dg))
        return;
    if (B is null || !validLd(RM, ldb, m, n))
        return;
    if (!isZeroT(alpha))
    {
        const int dim = (sd == 'L') ? m : n;
        if (A is null || !validLd(RM, lda, dim, dim))
            return;
    }

    const bool lower = (ul == 'L') ^ (tr != 'N');

    if (isZeroT(alpha))
    {
        foreach (j; 0 .. n)
            foreach (i; 0 .. m)
                B[matIndex(RM, ldb, i, j)] = zeroT!T();
        return;
    }

    if (sd == 'L')
    {
        T[] x = new T[m];
        foreach (j; 0 .. n)
        {
            foreach (i; 0 .. m)
                x[i] = mulT(alpha, B[matIndex(RM, ldb, i, j)]);

            if (lower)
            {
                foreach (i; 0 .. m)
                {
                    T sum = x[i];
                    foreach (p; 0 .. i)
                        sum = subT(sum, mulT(triGet!(T, RM)(A, lda, ul, tr, dg, i, p), x[p]));
                    T dv = triGet!(T, RM)(A, lda, ul, tr, dg, i, i);
                    x[i] = divT(sum, dv);
                }
            }
            else
            {
                for (int i = m; i-- > 0;)
                {
                    T sum = x[i];
                    foreach (p; i + 1 .. m)
                        sum = subT(sum, mulT(triGet!(T, RM)(A, lda, ul, tr, dg, i, p), x[p]));
                    T dv = triGet!(T, RM)(A, lda, ul, tr, dg, i, i);
                    x[i] = divT(sum, dv);
                }
            }

            foreach (i; 0 .. m)
                B[matIndex(RM, ldb, i, j)] = x[i];
        }
    }
    else
    {
        T[] x = new T[n];
        foreach (i; 0 .. m)
        {
            foreach (j; 0 .. n)
                x[j] = mulT(alpha, B[matIndex(RM, ldb, i, j)]);

            if (lower)
            {
                // op(A) is lower triangular: solve X*op(A) = rhs from right to left.
                for (int j = n; j-- > 0;)
                {
                    T sum = x[j];
                    foreach (p; j + 1 .. n)
                        sum = subT(sum, mulT(x[p], triGet!(T, RM)(A, lda, ul, tr, dg, p, j)));
                    T dv = triGet!(T, RM)(A, lda, ul, tr, dg, j, j);
                    x[j] = divT(sum, dv);
                }
            }
            else
            {
                // op(A) is upper triangular: solve from left to right.
                foreach (j; 0 .. n)
                {
                    T sum = x[j];
                    foreach (p; 0 .. j)
                        sum = subT(sum, mulT(x[p], triGet!(T, RM)(A, lda, ul, tr, dg, p, j)));
                    T dv = triGet!(T, RM)(A, lda, ul, tr, dg, j, j);
                    x[j] = divT(sum, dv);
                }
            }

            foreach (j; 0 .. n)
                B[matIndex(RM, ldb, i, j)] = x[j];
        }
    }
}

// ---------------------------------------------------------------------------
// D-friendly typed entry points (strongly typed, layout selectable)
// ---------------------------------------------------------------------------

/// D-friendly Level-3 operation selector.
enum BlasLayout : int
{
    colMajor = 0,
    rowMajor = 1
}

private char enumTransToChar(int t) pure nothrow @nogc @safe
{
    switch (t)
    {
        case CblasNoTrans: return 'N';
        case CblasTrans: return 'T';
        case CblasConjTrans: return 'C';
        default: return '?';
    }
}

private char enumSideToChar(int s) pure nothrow @nogc @safe
{
    if (s == CblasLeft) return 'L';
    if (s == CblasRight) return 'R';
    return '?';
}

private char enumUploToChar(int u) pure nothrow @nogc @safe
{
    if (u == CblasUpper) return 'U';
    if (u == CblasLower) return 'L';
    return '?';
}

private char enumDiagToChar(int d) pure nothrow @nogc @safe
{
    if (d == CblasUnit) return 'U';
    if (d == CblasNonUnit) return 'N';
    return '?';
}

// Placeholder marker for generated ABI bindings.

// ---------------------------------------------------------------------------
// D-friendly typed Level-3 entry points
// ---------------------------------------------------------------------------

void gemm(T)(BlasLayout layout, int transA, int transB, int m, int n, int k,
             T alpha, const(T)* A, int lda, const(T)* B, int ldb,
             T beta, T* C, int ldc)
{
    const ta = enumTransToChar(transA);
    const tb = enumTransToChar(transB);
    if (layout == BlasLayout.colMajor)
        gemmCore!(T, false)(ta, tb, m, n, k, alpha, A, lda, B, ldb, beta, C, ldc);
    else
        gemmCore!(T, true)(ta, tb, m, n, k, alpha, A, lda, B, ldb, beta, C, ldc);
}

void symm(T)(BlasLayout layout, int side, int uplo, int m, int n,
             T alpha, const(T)* A, int lda, const(T)* B, int ldb,
             T beta, T* C, int ldc)
{
    const sd = enumSideToChar(side);
    const ul = enumUploToChar(uplo);
    if (layout == BlasLayout.colMajor)
        symmCore!(T, false)(sd, ul, m, n, alpha, A, lda, B, ldb, beta, C, ldc);
    else
        symmCore!(T, true)(sd, ul, m, n, alpha, A, lda, B, ldb, beta, C, ldc);
}

void hemm(T)(BlasLayout layout, int side, int uplo, int m, int n,
             T alpha, const(T)* A, int lda, const(T)* B, int ldb,
             T beta, T* C, int ldc)
{
    const sd = enumSideToChar(side);
    const ul = enumUploToChar(uplo);
    if (layout == BlasLayout.colMajor)
        hemmCore!(T, false)(sd, ul, m, n, alpha, A, lda, B, ldb, beta, C, ldc);
    else
        hemmCore!(T, true)(sd, ul, m, n, alpha, A, lda, B, ldb, beta, C, ldc);
}

void syrk(T)(BlasLayout layout, int uplo, int trans, int n, int k,
             T alpha, const(T)* A, int lda, T beta, T* C, int ldc)
{
    const ul = enumUploToChar(uplo);
    const tr = enumTransToChar(trans);
    if (layout == BlasLayout.colMajor)
        syrkCore!(T, false)(ul, tr, n, k, alpha, A, lda, beta, C, ldc);
    else
        syrkCore!(T, true)(ul, tr, n, k, alpha, A, lda, beta, C, ldc);
}

void herk(T)(BlasLayout layout, int uplo, int trans, int n, int k,
             RealOf!T alpha, const(T)* A, int lda, RealOf!T beta, T* C, int ldc)
{
    const ul = enumUploToChar(uplo);
    const tr = enumTransToChar(trans);
    if (layout == BlasLayout.colMajor)
        herkCore!(T, false)(ul, tr, n, k, alpha, A, lda, beta, C, ldc);
    else
        herkCore!(T, true)(ul, tr, n, k, alpha, A, lda, beta, C, ldc);
}

void syr2k(T)(BlasLayout layout, int uplo, int trans, int n, int k,
              T alpha, const(T)* A, int lda, const(T)* B, int ldb,
              T beta, T* C, int ldc)
{
    const ul = enumUploToChar(uplo);
    const tr = enumTransToChar(trans);
    if (layout == BlasLayout.colMajor)
        syr2kCore!(T, false)(ul, tr, n, k, alpha, A, lda, B, ldb, beta, C, ldc);
    else
        syr2kCore!(T, true)(ul, tr, n, k, alpha, A, lda, B, ldb, beta, C, ldc);
}

void her2k(T)(BlasLayout layout, int uplo, int trans, int n, int k,
              T alpha, const(T)* A, int lda, const(T)* B, int ldb,
              RealOf!T beta, T* C, int ldc)
{
    const ul = enumUploToChar(uplo);
    const tr = enumTransToChar(trans);
    if (layout == BlasLayout.colMajor)
        her2kCore!(T, false)(ul, tr, n, k, alpha, A, lda, B, ldb, beta, C, ldc);
    else
        her2kCore!(T, true)(ul, tr, n, k, alpha, A, lda, B, ldb, beta, C, ldc);
}

void trmm(T)(BlasLayout layout, int side, int uplo, int trans, int diag,
             int m, int n, T alpha, const(T)* A, int lda, T* B, int ldb)
{
    const sd = enumSideToChar(side);
    const ul = enumUploToChar(uplo);
    const tr = enumTransToChar(trans);
    const dg = enumDiagToChar(diag);
    if (layout == BlasLayout.colMajor)
        trmmCore!(T, false)(sd, ul, tr, dg, m, n, alpha, A, lda, B, ldb);
    else
        trmmCore!(T, true)(sd, ul, tr, dg, m, n, alpha, A, lda, B, ldb);
}

void trsm(T)(BlasLayout layout, int side, int uplo, int trans, int diag,
             int m, int n, T alpha, const(T)* A, int lda, T* B, int ldb)
{
    const sd = enumSideToChar(side);
    const ul = enumUploToChar(uplo);
    const tr = enumTransToChar(trans);
    const dg = enumDiagToChar(diag);
    if (layout == BlasLayout.colMajor)
        trsmCore!(T, false)(sd, ul, tr, dg, m, n, alpha, A, lda, B, ldb);
    else
        trsmCore!(T, true)(sd, ul, tr, dg, m, n, alpha, A, lda, B, ldb);
}

// ---------------------------------------------------------------------------
// OpenBLAS-compatible Fortran ABI entry points
// ---------------------------------------------------------------------------
extern (C) void sgemm_(const(char)* transa, const(char)* transb, const(blasint)* m, const(blasint)* n, const(blasint)* k, const(float)* alpha, const(float)* a, const(blasint)* lda, const(float)* b, const(blasint)* ldb, const(float)* beta, float* c, const(blasint)* ldc)
{
    gemmCore!(float, false)(blasUpper(*transa), blasUpper(*transb), *m, *n, *k, *alpha, a, *lda, b, *ldb, *beta, c, *ldc);
}

extern (C) void ssymm_(const(char)* side, const(char)* uplo, const(blasint)* m, const(blasint)* n, const(float)* alpha, const(float)* a, const(blasint)* lda, const(float)* b, const(blasint)* ldb, const(float)* beta, float* c, const(blasint)* ldc)
{
    symmCore!(float, false)(blasUpper(*side), blasUpper(*uplo), *m, *n, *alpha, a, *lda, b, *ldb, *beta, c, *ldc);
}

extern (C) void ssyrk_(const(char)* uplo, const(char)* trans, const(blasint)* n, const(blasint)* k, const(float)* alpha, const(float)* a, const(blasint)* lda, const(float)* beta, float* c, const(blasint)* ldc)
{
    syrkCore!(float, false)(blasUpper(*uplo), blasUpper(*trans), *n, *k, *alpha, a, *lda, *beta, c, *ldc);
}

extern (C) void ssyr2k_(const(char)* uplo, const(char)* trans, const(blasint)* n, const(blasint)* k, const(float)* alpha, const(float)* a, const(blasint)* lda, const(float)* b, const(blasint)* ldb, const(float)* beta, float* c, const(blasint)* ldc)
{
    syr2kCore!(float, false)(blasUpper(*uplo), blasUpper(*trans), *n, *k, *alpha, a, *lda, b, *ldb, *beta, c, *ldc);
}

extern (C) void strmm_(const(char)* side, const(char)* uplo, const(char)* trans, const(char)* diag, const(blasint)* m, const(blasint)* n, const(float)* alpha, const(float)* a, const(blasint)* lda, float* b, const(blasint)* ldb)
{
    trmmCore!(float, false)(blasUpper(*side), blasUpper(*uplo), blasUpper(*trans), blasUpper(*diag), *m, *n, *alpha, a, *lda, b, *ldb);
}

extern (C) void strsm_(const(char)* side, const(char)* uplo, const(char)* trans, const(char)* diag, const(blasint)* m, const(blasint)* n, const(float)* alpha, const(float)* a, const(blasint)* lda, float* b, const(blasint)* ldb)
{
    trsmCore!(float, false)(blasUpper(*side), blasUpper(*uplo), blasUpper(*trans), blasUpper(*diag), *m, *n, *alpha, a, *lda, b, *ldb);
}

extern (C) void dgemm_(const(char)* transa, const(char)* transb, const(blasint)* m, const(blasint)* n, const(blasint)* k, const(double)* alpha, const(double)* a, const(blasint)* lda, const(double)* b, const(blasint)* ldb, const(double)* beta, double* c, const(blasint)* ldc)
{
    gemmCore!(double, false)(blasUpper(*transa), blasUpper(*transb), *m, *n, *k, *alpha, a, *lda, b, *ldb, *beta, c, *ldc);
}

extern (C) void dsymm_(const(char)* side, const(char)* uplo, const(blasint)* m, const(blasint)* n, const(double)* alpha, const(double)* a, const(blasint)* lda, const(double)* b, const(blasint)* ldb, const(double)* beta, double* c, const(blasint)* ldc)
{
    symmCore!(double, false)(blasUpper(*side), blasUpper(*uplo), *m, *n, *alpha, a, *lda, b, *ldb, *beta, c, *ldc);
}

extern (C) void dsyrk_(const(char)* uplo, const(char)* trans, const(blasint)* n, const(blasint)* k, const(double)* alpha, const(double)* a, const(blasint)* lda, const(double)* beta, double* c, const(blasint)* ldc)
{
    syrkCore!(double, false)(blasUpper(*uplo), blasUpper(*trans), *n, *k, *alpha, a, *lda, *beta, c, *ldc);
}

extern (C) void dsyr2k_(const(char)* uplo, const(char)* trans, const(blasint)* n, const(blasint)* k, const(double)* alpha, const(double)* a, const(blasint)* lda, const(double)* b, const(blasint)* ldb, const(double)* beta, double* c, const(blasint)* ldc)
{
    syr2kCore!(double, false)(blasUpper(*uplo), blasUpper(*trans), *n, *k, *alpha, a, *lda, b, *ldb, *beta, c, *ldc);
}

extern (C) void dtrmm_(const(char)* side, const(char)* uplo, const(char)* trans, const(char)* diag, const(blasint)* m, const(blasint)* n, const(double)* alpha, const(double)* a, const(blasint)* lda, double* b, const(blasint)* ldb)
{
    trmmCore!(double, false)(blasUpper(*side), blasUpper(*uplo), blasUpper(*trans), blasUpper(*diag), *m, *n, *alpha, a, *lda, b, *ldb);
}

extern (C) void dtrsm_(const(char)* side, const(char)* uplo, const(char)* trans, const(char)* diag, const(blasint)* m, const(blasint)* n, const(double)* alpha, const(double)* a, const(blasint)* lda, double* b, const(blasint)* ldb)
{
    trsmCore!(double, false)(blasUpper(*side), blasUpper(*uplo), blasUpper(*trans), blasUpper(*diag), *m, *n, *alpha, a, *lda, b, *ldb);
}

extern (C) void cgemm_(const(char)* transa, const(char)* transb, const(blasint)* m, const(blasint)* n, const(blasint)* k, const(ComplexF)* alpha, const(ComplexF)* a, const(blasint)* lda, const(ComplexF)* b, const(blasint)* ldb, const(ComplexF)* beta, ComplexF* c, const(blasint)* ldc)
{
    gemmCore!(ComplexF, false)(blasUpper(*transa), blasUpper(*transb), *m, *n, *k, *alpha, a, *lda, b, *ldb, *beta, c, *ldc);
}

extern (C) void csymm_(const(char)* side, const(char)* uplo, const(blasint)* m, const(blasint)* n, const(ComplexF)* alpha, const(ComplexF)* a, const(blasint)* lda, const(ComplexF)* b, const(blasint)* ldb, const(ComplexF)* beta, ComplexF* c, const(blasint)* ldc)
{
    symmCore!(ComplexF, false)(blasUpper(*side), blasUpper(*uplo), *m, *n, *alpha, a, *lda, b, *ldb, *beta, c, *ldc);
}

extern (C) void chemm_(const(char)* side, const(char)* uplo, const(blasint)* m, const(blasint)* n, const(ComplexF)* alpha, const(ComplexF)* a, const(blasint)* lda, const(ComplexF)* b, const(blasint)* ldb, const(ComplexF)* beta, ComplexF* c, const(blasint)* ldc)
{
    hemmCore!(ComplexF, false)(blasUpper(*side), blasUpper(*uplo), *m, *n, *alpha, a, *lda, b, *ldb, *beta, c, *ldc);
}

extern (C) void csyrk_(const(char)* uplo, const(char)* trans, const(blasint)* n, const(blasint)* k, const(ComplexF)* alpha, const(ComplexF)* a, const(blasint)* lda, const(ComplexF)* beta, ComplexF* c, const(blasint)* ldc)
{
    syrkCore!(ComplexF, false)(blasUpper(*uplo), blasUpper(*trans), *n, *k, *alpha, a, *lda, *beta, c, *ldc);
}

extern (C) void cherk_(const(char)* uplo, const(char)* trans, const(blasint)* n, const(blasint)* k, const(float)* alpha, const(ComplexF)* a, const(blasint)* lda, const(float)* beta, ComplexF* c, const(blasint)* ldc)
{
    herkCore!(ComplexF, false)(blasUpper(*uplo), blasUpper(*trans), *n, *k, *alpha, a, *lda, *beta, c, *ldc);
}

extern (C) void csyr2k_(const(char)* uplo, const(char)* trans, const(blasint)* n, const(blasint)* k, const(ComplexF)* alpha, const(ComplexF)* a, const(blasint)* lda, const(ComplexF)* b, const(blasint)* ldb, const(ComplexF)* beta, ComplexF* c, const(blasint)* ldc)
{
    syr2kCore!(ComplexF, false)(blasUpper(*uplo), blasUpper(*trans), *n, *k, *alpha, a, *lda, b, *ldb, *beta, c, *ldc);
}

extern (C) void cher2k_(const(char)* uplo, const(char)* trans, const(blasint)* n, const(blasint)* k, const(ComplexF)* alpha, const(ComplexF)* a, const(blasint)* lda, const(ComplexF)* b, const(blasint)* ldb, const(float)* beta, ComplexF* c, const(blasint)* ldc)
{
    her2kCore!(ComplexF, false)(blasUpper(*uplo), blasUpper(*trans), *n, *k, *alpha, a, *lda, b, *ldb, *beta, c, *ldc);
}

extern (C) void ctrmm_(const(char)* side, const(char)* uplo, const(char)* trans, const(char)* diag, const(blasint)* m, const(blasint)* n, const(ComplexF)* alpha, const(ComplexF)* a, const(blasint)* lda, ComplexF* b, const(blasint)* ldb)
{
    trmmCore!(ComplexF, false)(blasUpper(*side), blasUpper(*uplo), blasUpper(*trans), blasUpper(*diag), *m, *n, *alpha, a, *lda, b, *ldb);
}

extern (C) void ctrsm_(const(char)* side, const(char)* uplo, const(char)* trans, const(char)* diag, const(blasint)* m, const(blasint)* n, const(ComplexF)* alpha, const(ComplexF)* a, const(blasint)* lda, ComplexF* b, const(blasint)* ldb)
{
    trsmCore!(ComplexF, false)(blasUpper(*side), blasUpper(*uplo), blasUpper(*trans), blasUpper(*diag), *m, *n, *alpha, a, *lda, b, *ldb);
}

extern (C) void zgemm_(const(char)* transa, const(char)* transb, const(blasint)* m, const(blasint)* n, const(blasint)* k, const(ComplexD)* alpha, const(ComplexD)* a, const(blasint)* lda, const(ComplexD)* b, const(blasint)* ldb, const(ComplexD)* beta, ComplexD* c, const(blasint)* ldc)
{
    gemmCore!(ComplexD, false)(blasUpper(*transa), blasUpper(*transb), *m, *n, *k, *alpha, a, *lda, b, *ldb, *beta, c, *ldc);
}

extern (C) void zsymm_(const(char)* side, const(char)* uplo, const(blasint)* m, const(blasint)* n, const(ComplexD)* alpha, const(ComplexD)* a, const(blasint)* lda, const(ComplexD)* b, const(blasint)* ldb, const(ComplexD)* beta, ComplexD* c, const(blasint)* ldc)
{
    symmCore!(ComplexD, false)(blasUpper(*side), blasUpper(*uplo), *m, *n, *alpha, a, *lda, b, *ldb, *beta, c, *ldc);
}

extern (C) void zhemm_(const(char)* side, const(char)* uplo, const(blasint)* m, const(blasint)* n, const(ComplexD)* alpha, const(ComplexD)* a, const(blasint)* lda, const(ComplexD)* b, const(blasint)* ldb, const(ComplexD)* beta, ComplexD* c, const(blasint)* ldc)
{
    hemmCore!(ComplexD, false)(blasUpper(*side), blasUpper(*uplo), *m, *n, *alpha, a, *lda, b, *ldb, *beta, c, *ldc);
}

extern (C) void zsyrk_(const(char)* uplo, const(char)* trans, const(blasint)* n, const(blasint)* k, const(ComplexD)* alpha, const(ComplexD)* a, const(blasint)* lda, const(ComplexD)* beta, ComplexD* c, const(blasint)* ldc)
{
    syrkCore!(ComplexD, false)(blasUpper(*uplo), blasUpper(*trans), *n, *k, *alpha, a, *lda, *beta, c, *ldc);
}

extern (C) void zherk_(const(char)* uplo, const(char)* trans, const(blasint)* n, const(blasint)* k, const(double)* alpha, const(ComplexD)* a, const(blasint)* lda, const(double)* beta, ComplexD* c, const(blasint)* ldc)
{
    herkCore!(ComplexD, false)(blasUpper(*uplo), blasUpper(*trans), *n, *k, *alpha, a, *lda, *beta, c, *ldc);
}

extern (C) void zsyr2k_(const(char)* uplo, const(char)* trans, const(blasint)* n, const(blasint)* k, const(ComplexD)* alpha, const(ComplexD)* a, const(blasint)* lda, const(ComplexD)* b, const(blasint)* ldb, const(ComplexD)* beta, ComplexD* c, const(blasint)* ldc)
{
    syr2kCore!(ComplexD, false)(blasUpper(*uplo), blasUpper(*trans), *n, *k, *alpha, a, *lda, b, *ldb, *beta, c, *ldc);
}

extern (C) void zher2k_(const(char)* uplo, const(char)* trans, const(blasint)* n, const(blasint)* k, const(ComplexD)* alpha, const(ComplexD)* a, const(blasint)* lda, const(ComplexD)* b, const(blasint)* ldb, const(double)* beta, ComplexD* c, const(blasint)* ldc)
{
    her2kCore!(ComplexD, false)(blasUpper(*uplo), blasUpper(*trans), *n, *k, *alpha, a, *lda, b, *ldb, *beta, c, *ldc);
}

extern (C) void ztrmm_(const(char)* side, const(char)* uplo, const(char)* trans, const(char)* diag, const(blasint)* m, const(blasint)* n, const(ComplexD)* alpha, const(ComplexD)* a, const(blasint)* lda, ComplexD* b, const(blasint)* ldb)
{
    trmmCore!(ComplexD, false)(blasUpper(*side), blasUpper(*uplo), blasUpper(*trans), blasUpper(*diag), *m, *n, *alpha, a, *lda, b, *ldb);
}

extern (C) void ztrsm_(const(char)* side, const(char)* uplo, const(char)* trans, const(char)* diag, const(blasint)* m, const(blasint)* n, const(ComplexD)* alpha, const(ComplexD)* a, const(blasint)* lda, ComplexD* b, const(blasint)* ldb)
{
    trsmCore!(ComplexD, false)(blasUpper(*side), blasUpper(*uplo), blasUpper(*trans), blasUpper(*diag), *m, *n, *alpha, a, *lda, b, *ldb);
}


// ---------------------------------------------------------------------------
// OpenBLAS-compatible CBLAS ABI entry points
// ---------------------------------------------------------------------------
extern (C) void cblas_sgemm(int order, int transa, int transb, int m, int n, int k, float alpha, const(float)* a, int lda, const(float)* b, int ldb, float beta, float* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) gemmCore!(float, false)(enumTransToChar(transa), enumTransToChar(transb), m, n, k, alpha, a, lda, b, ldb, beta, c, ldc);
    else gemmCore!(float, true)(enumTransToChar(transa), enumTransToChar(transb), m, n, k, alpha, a, lda, b, ldb, beta, c, ldc);
}

extern (C) void cblas_ssymm(int order, int side, int uplo, int m, int n, float alpha, const(float)* a, int lda, const(float)* b, int ldb, float beta, float* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) symmCore!(float, false)(enumSideToChar(side), enumUploToChar(uplo), m, n, alpha, a, lda, b, ldb, beta, c, ldc);
    else symmCore!(float, true)(enumSideToChar(side), enumUploToChar(uplo), m, n, alpha, a, lda, b, ldb, beta, c, ldc);
}

extern (C) void cblas_ssyrk(int order, int uplo, int trans, int n, int k, float alpha, const(float)* a, int lda, float beta, float* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) syrkCore!(float, false)(enumUploToChar(uplo), enumTransToChar(trans), n, k, alpha, a, lda, beta, c, ldc);
    else syrkCore!(float, true)(enumUploToChar(uplo), enumTransToChar(trans), n, k, alpha, a, lda, beta, c, ldc);
}

extern (C) void cblas_ssyr2k(int order, int uplo, int trans, int n, int k, float alpha, const(float)* a, int lda, const(float)* b, int ldb, float beta, float* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) syr2kCore!(float, false)(enumUploToChar(uplo), enumTransToChar(trans), n, k, alpha, a, lda, b, ldb, beta, c, ldc);
    else syr2kCore!(float, true)(enumUploToChar(uplo), enumTransToChar(trans), n, k, alpha, a, lda, b, ldb, beta, c, ldc);
}

extern (C) void cblas_strmm(int order, int side, int uplo, int trans, int diag, int m, int n, float alpha, const(float)* a, int lda, float* b, int ldb)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) trmmCore!(float, false)(enumSideToChar(side), enumUploToChar(uplo), enumTransToChar(trans), enumDiagToChar(diag), m, n, alpha, a, lda, b, ldb);
    else trmmCore!(float, true)(enumSideToChar(side), enumUploToChar(uplo), enumTransToChar(trans), enumDiagToChar(diag), m, n, alpha, a, lda, b, ldb);
}

extern (C) void cblas_strsm(int order, int side, int uplo, int trans, int diag, int m, int n, float alpha, const(float)* a, int lda, float* b, int ldb)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) trsmCore!(float, false)(enumSideToChar(side), enumUploToChar(uplo), enumTransToChar(trans), enumDiagToChar(diag), m, n, alpha, a, lda, b, ldb);
    else trsmCore!(float, true)(enumSideToChar(side), enumUploToChar(uplo), enumTransToChar(trans), enumDiagToChar(diag), m, n, alpha, a, lda, b, ldb);
}

extern (C) void cblas_dgemm(int order, int transa, int transb, int m, int n, int k, double alpha, const(double)* a, int lda, const(double)* b, int ldb, double beta, double* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) gemmCore!(double, false)(enumTransToChar(transa), enumTransToChar(transb), m, n, k, alpha, a, lda, b, ldb, beta, c, ldc);
    else gemmCore!(double, true)(enumTransToChar(transa), enumTransToChar(transb), m, n, k, alpha, a, lda, b, ldb, beta, c, ldc);
}

extern (C) void cblas_dsymm(int order, int side, int uplo, int m, int n, double alpha, const(double)* a, int lda, const(double)* b, int ldb, double beta, double* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) symmCore!(double, false)(enumSideToChar(side), enumUploToChar(uplo), m, n, alpha, a, lda, b, ldb, beta, c, ldc);
    else symmCore!(double, true)(enumSideToChar(side), enumUploToChar(uplo), m, n, alpha, a, lda, b, ldb, beta, c, ldc);
}

extern (C) void cblas_dsyrk(int order, int uplo, int trans, int n, int k, double alpha, const(double)* a, int lda, double beta, double* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) syrkCore!(double, false)(enumUploToChar(uplo), enumTransToChar(trans), n, k, alpha, a, lda, beta, c, ldc);
    else syrkCore!(double, true)(enumUploToChar(uplo), enumTransToChar(trans), n, k, alpha, a, lda, beta, c, ldc);
}

extern (C) void cblas_dsyr2k(int order, int uplo, int trans, int n, int k, double alpha, const(double)* a, int lda, const(double)* b, int ldb, double beta, double* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) syr2kCore!(double, false)(enumUploToChar(uplo), enumTransToChar(trans), n, k, alpha, a, lda, b, ldb, beta, c, ldc);
    else syr2kCore!(double, true)(enumUploToChar(uplo), enumTransToChar(trans), n, k, alpha, a, lda, b, ldb, beta, c, ldc);
}

extern (C) void cblas_dtrmm(int order, int side, int uplo, int trans, int diag, int m, int n, double alpha, const(double)* a, int lda, double* b, int ldb)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) trmmCore!(double, false)(enumSideToChar(side), enumUploToChar(uplo), enumTransToChar(trans), enumDiagToChar(diag), m, n, alpha, a, lda, b, ldb);
    else trmmCore!(double, true)(enumSideToChar(side), enumUploToChar(uplo), enumTransToChar(trans), enumDiagToChar(diag), m, n, alpha, a, lda, b, ldb);
}

extern (C) void cblas_dtrsm(int order, int side, int uplo, int trans, int diag, int m, int n, double alpha, const(double)* a, int lda, double* b, int ldb)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) trsmCore!(double, false)(enumSideToChar(side), enumUploToChar(uplo), enumTransToChar(trans), enumDiagToChar(diag), m, n, alpha, a, lda, b, ldb);
    else trsmCore!(double, true)(enumSideToChar(side), enumUploToChar(uplo), enumTransToChar(trans), enumDiagToChar(diag), m, n, alpha, a, lda, b, ldb);
}

extern (C) void cblas_cgemm(int order, int transa, int transb, int m, int n, int k, const(void)* alpha, const(void)* a, int lda, const(void)* b, int ldb, const(void)* beta, void* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) gemmCore!(ComplexF, false)(enumTransToChar(transa), enumTransToChar(transb), m, n, k, *cast(const(ComplexF)*)alpha, cast(const(ComplexF)*)a, lda, cast(const(ComplexF)*)b, ldb, *cast(const(ComplexF)*)beta, cast(ComplexF*)c, ldc);
    else gemmCore!(ComplexF, true)(enumTransToChar(transa), enumTransToChar(transb), m, n, k, *cast(const(ComplexF)*)alpha, cast(const(ComplexF)*)a, lda, cast(const(ComplexF)*)b, ldb, *cast(const(ComplexF)*)beta, cast(ComplexF*)c, ldc);
}

extern (C) void cblas_csymm(int order, int side, int uplo, int m, int n, const(void)* alpha, const(void)* a, int lda, const(void)* b, int ldb, const(void)* beta, void* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) symmCore!(ComplexF, false)(enumSideToChar(side), enumUploToChar(uplo), m, n, *cast(const(ComplexF)*)alpha, cast(const(ComplexF)*)a, lda, cast(const(ComplexF)*)b, ldb, *cast(const(ComplexF)*)beta, cast(ComplexF*)c, ldc);
    else symmCore!(ComplexF, true)(enumSideToChar(side), enumUploToChar(uplo), m, n, *cast(const(ComplexF)*)alpha, cast(const(ComplexF)*)a, lda, cast(const(ComplexF)*)b, ldb, *cast(const(ComplexF)*)beta, cast(ComplexF*)c, ldc);
}

extern (C) void cblas_chemm(int order, int side, int uplo, int m, int n, const(void)* alpha, const(void)* a, int lda, const(void)* b, int ldb, const(void)* beta, void* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) hemmCore!(ComplexF, false)(enumSideToChar(side), enumUploToChar(uplo), m, n, *cast(const(ComplexF)*)alpha, cast(const(ComplexF)*)a, lda, cast(const(ComplexF)*)b, ldb, *cast(const(ComplexF)*)beta, cast(ComplexF*)c, ldc);
    else hemmCore!(ComplexF, true)(enumSideToChar(side), enumUploToChar(uplo), m, n, *cast(const(ComplexF)*)alpha, cast(const(ComplexF)*)a, lda, cast(const(ComplexF)*)b, ldb, *cast(const(ComplexF)*)beta, cast(ComplexF*)c, ldc);
}

extern (C) void cblas_csyrk(int order, int uplo, int trans, int n, int k, const(void)* alpha, const(void)* a, int lda, const(void)* beta, void* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) syrkCore!(ComplexF, false)(enumUploToChar(uplo), enumTransToChar(trans), n, k, *cast(const(ComplexF)*)alpha, cast(const(ComplexF)*)a, lda, *cast(const(ComplexF)*)beta, cast(ComplexF*)c, ldc);
    else syrkCore!(ComplexF, true)(enumUploToChar(uplo), enumTransToChar(trans), n, k, *cast(const(ComplexF)*)alpha, cast(const(ComplexF)*)a, lda, *cast(const(ComplexF)*)beta, cast(ComplexF*)c, ldc);
}

extern (C) void cblas_cherk(int order, int uplo, int trans, int n, int k, float alpha, const(void)* a, int lda, float beta, void* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) herkCore!(ComplexF, false)(enumUploToChar(uplo), enumTransToChar(trans), n, k, alpha, cast(const(ComplexF)*)a, lda, beta, cast(ComplexF*)c, ldc);
    else herkCore!(ComplexF, true)(enumUploToChar(uplo), enumTransToChar(trans), n, k, alpha, cast(const(ComplexF)*)a, lda, beta, cast(ComplexF*)c, ldc);
}

extern (C) void cblas_csyr2k(int order, int uplo, int trans, int n, int k, const(void)* alpha, const(void)* a, int lda, const(void)* b, int ldb, const(void)* beta, void* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) syr2kCore!(ComplexF, false)(enumUploToChar(uplo), enumTransToChar(trans), n, k, *cast(const(ComplexF)*)alpha, cast(const(ComplexF)*)a, lda, cast(const(ComplexF)*)b, ldb, *cast(const(ComplexF)*)beta, cast(ComplexF*)c, ldc);
    else syr2kCore!(ComplexF, true)(enumUploToChar(uplo), enumTransToChar(trans), n, k, *cast(const(ComplexF)*)alpha, cast(const(ComplexF)*)a, lda, cast(const(ComplexF)*)b, ldb, *cast(const(ComplexF)*)beta, cast(ComplexF*)c, ldc);
}

extern (C) void cblas_cher2k(int order, int uplo, int trans, int n, int k, const(void)* alpha, const(void)* a, int lda, const(void)* b, int ldb, float beta, void* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) her2kCore!(ComplexF, false)(enumUploToChar(uplo), enumTransToChar(trans), n, k, *cast(const(ComplexF)*)alpha, cast(const(ComplexF)*)a, lda, cast(const(ComplexF)*)b, ldb, beta, cast(ComplexF*)c, ldc);
    else her2kCore!(ComplexF, true)(enumUploToChar(uplo), enumTransToChar(trans), n, k, *cast(const(ComplexF)*)alpha, cast(const(ComplexF)*)a, lda, cast(const(ComplexF)*)b, ldb, beta, cast(ComplexF*)c, ldc);
}

extern (C) void cblas_ctrmm(int order, int side, int uplo, int trans, int diag, int m, int n, const(void)* alpha, const(void)* a, int lda, void* b, int ldb)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) trmmCore!(ComplexF, false)(enumSideToChar(side), enumUploToChar(uplo), enumTransToChar(trans), enumDiagToChar(diag), m, n, *cast(const(ComplexF)*)alpha, cast(const(ComplexF)*)a, lda, cast(ComplexF*)b, ldb);
    else trmmCore!(ComplexF, true)(enumSideToChar(side), enumUploToChar(uplo), enumTransToChar(trans), enumDiagToChar(diag), m, n, *cast(const(ComplexF)*)alpha, cast(const(ComplexF)*)a, lda, cast(ComplexF*)b, ldb);
}

extern (C) void cblas_ctrsm(int order, int side, int uplo, int trans, int diag, int m, int n, const(void)* alpha, const(void)* a, int lda, void* b, int ldb)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) trsmCore!(ComplexF, false)(enumSideToChar(side), enumUploToChar(uplo), enumTransToChar(trans), enumDiagToChar(diag), m, n, *cast(const(ComplexF)*)alpha, cast(const(ComplexF)*)a, lda, cast(ComplexF*)b, ldb);
    else trsmCore!(ComplexF, true)(enumSideToChar(side), enumUploToChar(uplo), enumTransToChar(trans), enumDiagToChar(diag), m, n, *cast(const(ComplexF)*)alpha, cast(const(ComplexF)*)a, lda, cast(ComplexF*)b, ldb);
}

extern (C) void cblas_zgemm(int order, int transa, int transb, int m, int n, int k, const(void)* alpha, const(void)* a, int lda, const(void)* b, int ldb, const(void)* beta, void* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) gemmCore!(ComplexD, false)(enumTransToChar(transa), enumTransToChar(transb), m, n, k, *cast(const(ComplexD)*)alpha, cast(const(ComplexD)*)a, lda, cast(const(ComplexD)*)b, ldb, *cast(const(ComplexD)*)beta, cast(ComplexD*)c, ldc);
    else gemmCore!(ComplexD, true)(enumTransToChar(transa), enumTransToChar(transb), m, n, k, *cast(const(ComplexD)*)alpha, cast(const(ComplexD)*)a, lda, cast(const(ComplexD)*)b, ldb, *cast(const(ComplexD)*)beta, cast(ComplexD*)c, ldc);
}

extern (C) void cblas_zsymm(int order, int side, int uplo, int m, int n, const(void)* alpha, const(void)* a, int lda, const(void)* b, int ldb, const(void)* beta, void* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) symmCore!(ComplexD, false)(enumSideToChar(side), enumUploToChar(uplo), m, n, *cast(const(ComplexD)*)alpha, cast(const(ComplexD)*)a, lda, cast(const(ComplexD)*)b, ldb, *cast(const(ComplexD)*)beta, cast(ComplexD*)c, ldc);
    else symmCore!(ComplexD, true)(enumSideToChar(side), enumUploToChar(uplo), m, n, *cast(const(ComplexD)*)alpha, cast(const(ComplexD)*)a, lda, cast(const(ComplexD)*)b, ldb, *cast(const(ComplexD)*)beta, cast(ComplexD*)c, ldc);
}

extern (C) void cblas_zhemm(int order, int side, int uplo, int m, int n, const(void)* alpha, const(void)* a, int lda, const(void)* b, int ldb, const(void)* beta, void* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) hemmCore!(ComplexD, false)(enumSideToChar(side), enumUploToChar(uplo), m, n, *cast(const(ComplexD)*)alpha, cast(const(ComplexD)*)a, lda, cast(const(ComplexD)*)b, ldb, *cast(const(ComplexD)*)beta, cast(ComplexD*)c, ldc);
    else hemmCore!(ComplexD, true)(enumSideToChar(side), enumUploToChar(uplo), m, n, *cast(const(ComplexD)*)alpha, cast(const(ComplexD)*)a, lda, cast(const(ComplexD)*)b, ldb, *cast(const(ComplexD)*)beta, cast(ComplexD*)c, ldc);
}

extern (C) void cblas_zsyrk(int order, int uplo, int trans, int n, int k, const(void)* alpha, const(void)* a, int lda, const(void)* beta, void* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) syrkCore!(ComplexD, false)(enumUploToChar(uplo), enumTransToChar(trans), n, k, *cast(const(ComplexD)*)alpha, cast(const(ComplexD)*)a, lda, *cast(const(ComplexD)*)beta, cast(ComplexD*)c, ldc);
    else syrkCore!(ComplexD, true)(enumUploToChar(uplo), enumTransToChar(trans), n, k, *cast(const(ComplexD)*)alpha, cast(const(ComplexD)*)a, lda, *cast(const(ComplexD)*)beta, cast(ComplexD*)c, ldc);
}

extern (C) void cblas_zherk(int order, int uplo, int trans, int n, int k, double alpha, const(void)* a, int lda, double beta, void* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) herkCore!(ComplexD, false)(enumUploToChar(uplo), enumTransToChar(trans), n, k, alpha, cast(const(ComplexD)*)a, lda, beta, cast(ComplexD*)c, ldc);
    else herkCore!(ComplexD, true)(enumUploToChar(uplo), enumTransToChar(trans), n, k, alpha, cast(const(ComplexD)*)a, lda, beta, cast(ComplexD*)c, ldc);
}

extern (C) void cblas_zsyr2k(int order, int uplo, int trans, int n, int k, const(void)* alpha, const(void)* a, int lda, const(void)* b, int ldb, const(void)* beta, void* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) syr2kCore!(ComplexD, false)(enumUploToChar(uplo), enumTransToChar(trans), n, k, *cast(const(ComplexD)*)alpha, cast(const(ComplexD)*)a, lda, cast(const(ComplexD)*)b, ldb, *cast(const(ComplexD)*)beta, cast(ComplexD*)c, ldc);
    else syr2kCore!(ComplexD, true)(enumUploToChar(uplo), enumTransToChar(trans), n, k, *cast(const(ComplexD)*)alpha, cast(const(ComplexD)*)a, lda, cast(const(ComplexD)*)b, ldb, *cast(const(ComplexD)*)beta, cast(ComplexD*)c, ldc);
}

extern (C) void cblas_zher2k(int order, int uplo, int trans, int n, int k, const(void)* alpha, const(void)* a, int lda, const(void)* b, int ldb, double beta, void* c, int ldc)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) her2kCore!(ComplexD, false)(enumUploToChar(uplo), enumTransToChar(trans), n, k, *cast(const(ComplexD)*)alpha, cast(const(ComplexD)*)a, lda, cast(const(ComplexD)*)b, ldb, beta, cast(ComplexD*)c, ldc);
    else her2kCore!(ComplexD, true)(enumUploToChar(uplo), enumTransToChar(trans), n, k, *cast(const(ComplexD)*)alpha, cast(const(ComplexD)*)a, lda, cast(const(ComplexD)*)b, ldb, beta, cast(ComplexD*)c, ldc);
}

extern (C) void cblas_ztrmm(int order, int side, int uplo, int trans, int diag, int m, int n, const(void)* alpha, const(void)* a, int lda, void* b, int ldb)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) trmmCore!(ComplexD, false)(enumSideToChar(side), enumUploToChar(uplo), enumTransToChar(trans), enumDiagToChar(diag), m, n, *cast(const(ComplexD)*)alpha, cast(const(ComplexD)*)a, lda, cast(ComplexD*)b, ldb);
    else trmmCore!(ComplexD, true)(enumSideToChar(side), enumUploToChar(uplo), enumTransToChar(trans), enumDiagToChar(diag), m, n, *cast(const(ComplexD)*)alpha, cast(const(ComplexD)*)a, lda, cast(ComplexD*)b, ldb);
}

extern (C) void cblas_ztrsm(int order, int side, int uplo, int trans, int diag, int m, int n, const(void)* alpha, const(void)* a, int lda, void* b, int ldb)
{
    if (order != CblasColMajor && order != CblasRowMajor)
        return;
    if (order == CblasColMajor) trsmCore!(ComplexD, false)(enumSideToChar(side), enumUploToChar(uplo), enumTransToChar(trans), enumDiagToChar(diag), m, n, *cast(const(ComplexD)*)alpha, cast(const(ComplexD)*)a, lda, cast(ComplexD*)b, ldb);
    else trsmCore!(ComplexD, true)(enumSideToChar(side), enumUploToChar(uplo), enumTransToChar(trans), enumDiagToChar(diag), m, n, *cast(const(ComplexD)*)alpha, cast(const(ComplexD)*)a, lda, cast(ComplexD*)b, ldb);
}

