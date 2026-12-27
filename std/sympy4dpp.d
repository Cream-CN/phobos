/**
 * Sympy4dpp --- a D++ SymPy-style computer algebra library.
 *
 * This module is an independent, self-contained symbolic algebra engine
 * written in D++.  It uses `std.bigint4dpp` for arbitrary-precision integers
 * and `std.realinf` for arbitrary-precision decimal evaluation, so no C or
 * C++ runtime library is required.
 *
 * Example:
 * ---
 * import std.sympy4dpp;
 * auto x = symbol("x");
 * auto e = (x + 1) ^^ 2;
 * assert(expand(e).toString() == "x**2 + 2*x + 1");
 * assert(diff(e, x).toString() == "2*x + 2");
 * ---
 */
module std.sympy4dpp;

import std.bigint4dpp;
import std.realinf;

/// Raised when the symbolic engine reports an error.
class SympyException : Exception
{
    this(string msg)
    {
        super("sympy4dpp: " ~ msg);
    }
}

//===----------------------------------------------------------------------===//
