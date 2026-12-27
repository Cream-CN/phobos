/**
 * BigintX -- fixed-width 1..65536 bit integer template.
 *
 * This module re-exports `std.bigint4dpp`, where `BigintX!(Bits, Signed)`,
 * `UintX!Bits` and `IntX!Bits` are implemented on top of the arbitrary
 * precision `Bigint4dpp` core. It is header-only (Boost Software License 1.0).
 */
module std.bigintx;

public import std.bigint4dpp;
