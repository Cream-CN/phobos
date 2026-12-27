/**
 * Result -- a small, exception-free error-handling type for D++, distributed
 * under the Boost Software License 1.0.
 *
 * `Result!(T, E)` holds either a successful `T` value or an error `E`.  It is
 * a plain value type, so it can be used in no-GC code and with
 * `-exceptions=off`.  The API is intentionally close to the corresponding
 * concepts in D++'s language specification (section 11).
 *
 * Example:
 * ---
 * alias IntResult = Result!(int, string);
 * auto value = IntResult.ok(20)
 *     .map((int x) => x + 1)
 *     .andThen((int x) => x == 21 ? IntResult.ok(x * 2)
 *                                 : IntResult.err("bad value"));
 * assert(value.unwrap() == 42);
 * ---
 */
module std.dpp.result;

/**
 * A value-or-error result.
 *
 * Params:
 *   T = type of the successful value
 *   E = type of the error value (defaults to `string`)
 */
struct Result(T, E = string)
{
    private bool _isOk;
    private T _value;
    private E _error;

    /// Create a successful result holding `value`.
    static Result ok(T value)
    {
        Result r;
        r._isOk = true;
        r._value = value;
        return r;
    }

    /// Create a failed result holding `error`.
    static Result err(E error)
    {
        Result r;
        r._isOk = false;
        r._error = error;
        return r;
    }

    /// Alias for `ok`.
    static Result success(T value) { return ok(value); }

    /// Alias for `err`.
    static Result failure(E error) { return err(error); }

    /// True when the result holds a value.
    @property bool isOk() const { return _isOk; }

    /// True when the result holds an error.
    @property bool isErr() const { return !_isOk; }

    /// True when the result holds a value.
    @property bool hasValue() const { return _isOk; }

    /**
     * Return the successful value, or abort via `assert` if this is an error.
     * This never throws, so it is usable with `-exceptions=off`.
     */
    T unwrap() const
    {
        assert(_isOk, "Result.unwrap() called on an error value");
        return _value;
    }

    /// Like `unwrap`, with a custom assertion message (a string literal or
    /// any other error-message value).
    T expect(M)(M message) const
    {
        assert(_isOk, message);
        return _value;
    }

    /// Return the error value, aborting if this is a successful result.
    E unwrapErr() const
    {
        assert(!_isOk, "Result.unwrapErr() called on a successful value");
        return _error;
    }

    /// Return the value if successful, otherwise `fallback`.
    T unwrapOr(T fallback) const
    {
        return _isOk ? _value : fallback;
    }

    /// Return the value if successful, otherwise compute it from the error.
    T unwrapOrElse(F)(F fallback) const
    {
        return _isOk ? _value : fallback(_error);
    }

    /**
     * Transform the successful value with `fun`, leaving an error unchanged.
     */
    auto map(F)(F fun) const
    {
        alias U = typeof(fun(_value));
        alias R = Result!(U, E);
        return _isOk ? R.ok(fun(_value)) : R.err(_error);
    }

    /**
     * Transform the error value with `fun`, leaving a success unchanged.
     */
    auto mapErr(F)(F fun) const
    {
        alias U = typeof(fun(_error));
        alias R = Result!(T, U);
        return _isOk ? R.ok(_value) : R.err(fun(_error));
    }

    /**
     * Chain another result-producing operation.  The callback receives the
     * value only when this result is successful.
     */
    auto andThen(F)(F next) const
    {
        alias R = typeof(next(_value));
        return _isOk ? next(_value) : R.err(_error);
    }

    /**
     * Chain an error-recovery operation.  The callback receives the error
     * only when this result is failed.
     */
    auto orElse(F)(F fallback) const
    {
        alias R = typeof(fallback(_error));
        return _isOk ? R.ok(_value) : fallback(_error);
    }

    /**
     * Fold both cases into a single value.  `onOk` receives `T` and `onErr`
     * receives `E`; both must return the same type.
     */
    auto match(Fok, Ferr)(Fok onOk, Ferr onErr) const
    {
        return _isOk ? onOk(_value) : onErr(_error);
    }

    /// Fold both cases for side effects.
    void matchVoid(Fok, Ferr)(Fok onOk, Ferr onErr) const
    {
        if (_isOk)
            onOk(_value);
        else
            onErr(_error);
    }
}

/// True when `R` is a `Result` instantiation.
template isResult(R)
{
    enum isResult = is(R : Result!(T, E), T, E);
}

unittest
{
    alias R = Result!(int, string);
    auto good = R.ok(20);
    auto bad = R.err("nope");

    assert(good.isOk && !good.isErr && good.hasValue);
    assert(bad.isErr && !bad.isOk);
    assert(good.unwrap() == 20);
    assert(bad.unwrapOr(7) == 7);
    assert(bad.unwrapOrElse((string e) => cast(int) e.length) == 4);
    assert(good.map((int x) => x + 1).unwrap() == 21);
    assert(bad.map((int x) => x + 1).isErr);
    assert(bad.mapErr((string e) => cast(int) e.length).unwrapErr() == 4);
    assert(good.match((int x) => x * 2, (string s) => -1) == 40);
    assert(bad.match((int x) => x * 2, (string s) => -1) == -1);
    assert(isResult!R && !isResult!int);
}
