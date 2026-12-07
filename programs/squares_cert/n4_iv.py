# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Outward-rounded interval arithmetic for the N=4 squares certificate pipeline.

This module is the arithmetic mentioned in notes/n4cert/arithmetic.md (Definition A.1).
It is a small interval type with binary64 endpoints, not a general-purpose library.

Assumptions, stated so a checker can replace this module by any sound arithmetic:

1. IEEE 754 binary64 operations +, -, *, /, sqrt in this Python (CPython, on a
   IEEE-754 platform) are correctly rounded to nearest, ties to even, as required
   by IEEE 754-2008.  After each such rounded operation the result is widened by
   one unit in the last place on each side (math.nextafter).  The exact real
   value then lies in the interval, including in the underflow and overflow
   cases (the interval may become infinite; a test that needs a finite bound
   then fails to prove the kill, which is sound).

2. Elementary functions sin, cos, tan are computed by mpmath.iv (interval
   context) at working precision PREC bits, from exact binary64 endpoints.
   The resulting mpmath interval is assumed to contain the exact range of the
   real function on the input interval (the same trust as programs/squares/n4_bb_iv.py).
   Endpoints are then converted to binary64 by directed rounding (never inward).

3. arctan and arccos are not provided by mpmath.iv in mpmath 1.3.  They are
   used only to enclose constants (R0, 2r, Tammes N=4) at import time: each
   endpoint is evaluated by mpmath.atan / a closed-form reduction of arccos,
   at precision PREC, and then widened by 2^(-60) before binary64 conversion.
   Hypothesis: at precision PREC >= 80, |mpmath.atan(x) - arctan(x)| < 2^(-60)
   for the finitely many x that arise here (a bound of many thousands of
   working-precision ulps).  An independent checker should recompute these
   constants with MPFR (mpfr_atan, downward/upward rounding).

4. A binary64 literal or a recorded certificate word is read as that exact
   dyadic rational.  Conversion of such a value to an interval is a singleton.
   Midpoints (lo+hi)/2 are IEEE binary64 midpoints and are used only as
   proposals (frame centers, split points, Chebyshev candidate points).  Every
   bound that supports a kill is an interval upper or lower bound computed
   from the box ends and the test radius by the operations above.

5. 0.01 and 0.05 appearing as eta are the exact rationals 1/100 and 1/20, not
   the binary64 values float(0.01) and float(0.05), unless the caller passes
   an already-rounded binary64 and asks for a singleton.

This library does not switch the hardware rounding mode.  It never treats a
fixed padding such as 1e-12 as a substitute for an enclosure.
"""
from __future__ import annotations
import math
from mpmath import iv, mpf, mp

PREC = 80            # bits of working precision for mpmath elementary functions
WIDEN_ATAN = mpf(2) ** (-60)  # still 2^20 working-precision ulps at PREC=80   # see assumption 3

# -----------------------------------------------------------------------------
# mpmath interval precision (sin/cos/tan path)
# -----------------------------------------------------------------------------
def _set_prec(prec: int = PREC) -> None:
    iv.prec = prec
    mp.prec = prec

_set_prec()


def _mpf_to_bin64_down(x) -> float:
    """Greatest binary64 f with f <= exact(x), assuming x is an mpf at current prec
    that itself contains no rounding from a previous downward-directed step; we
    also step down if float(x) rounded up."""
    x = mpf(x)
    f = float(x)
    # float() is round-to-nearest; move down if we landed strictly above x.
    while math.isfinite(f) and mpf(f) > x:
        n = math.nextafter(f, -math.inf)
        if n == f:
            break
        f = n
    return f


def _mpf_to_bin64_up(x) -> float:
    x = mpf(x)
    f = float(x)
    while math.isfinite(f) and mpf(f) < x:
        n = math.nextafter(f, math.inf)
        if n == f:
            break
        f = n
    return f


def _widen_add(a: float, b: float, up: bool) -> float:
    s = a + b
    if not math.isfinite(s):
        return s
    return math.nextafter(s, math.inf if up else -math.inf)


def _widen_sub(a: float, b: float, up: bool) -> float:
    s = a - b
    if not math.isfinite(s):
        return s
    return math.nextafter(s, math.inf if up else -math.inf)


def _widen_mul(a: float, b: float, up: bool) -> float:
    s = a * b
    if not math.isfinite(s):
        return s
    return math.nextafter(s, math.inf if up else -math.inf)


def _widen_div(a: float, b: float, up: bool) -> float:
    s = a / b
    if not math.isfinite(s):
        return s
    return math.nextafter(s, math.inf if up else -math.inf)


class IV:
    """Closed interval with binary64 ends.  Empty intervals are not used; a
    failed enclosure is reported as an unbounded interval or by a False kill."""
    __slots__ = ('lo', 'hi')

    def __init__(self, lo: float, hi: float):
        # Keep NaN contagious; swap if the caller passed reversed finite ends.
        if lo > hi:
            lo, hi = hi, lo
        self.lo = float(lo)
        self.hi = float(hi)

    @staticmethod
    def point(x: float) -> 'IV':
        """Singleton of an exact binary64 value."""
        x = float(x)
        return IV(x, x)

    @staticmethod
    def from_mpf_interval(a, b) -> 'IV':
        return IV(_mpf_to_bin64_down(a), _mpf_to_bin64_up(b))

    @staticmethod
    def entire() -> 'IV':
        return IV(float('-inf'), float('inf'))

    def __repr__(self) -> str:
        return f'IV({self.lo!r}, {self.hi!r})'

    def finite(self) -> bool:
        return math.isfinite(self.lo) and math.isfinite(self.hi)

    def width(self) -> float:
        return self.hi - self.lo

    def contains_real(self, x) -> bool:
        return self.lo <= mpf(x) <= self.hi if not isinstance(x, float) else self.lo <= x <= self.hi

    def contains(self, other: 'IV') -> bool:
        return self.lo <= other.lo and other.hi <= self.hi

    def __neg__(self) -> 'IV':
        return IV(-self.hi, -self.lo)

    def __add__(self, other) -> 'IV':
        other = other if isinstance(other, IV) else IV.point(other)
        return IV(_widen_add(self.lo, other.lo, False), _widen_add(self.hi, other.hi, True))

    def __radd__(self, other) -> 'IV':
        return self + other

    def __sub__(self, other) -> 'IV':
        other = other if isinstance(other, IV) else IV.point(other)
        return IV(_widen_sub(self.lo, other.hi, False), _widen_sub(self.hi, other.lo, True))

    def __rsub__(self, other) -> 'IV':
        return IV.point(other) - self

    def __mul__(self, other) -> 'IV':
        other = other if isinstance(other, IV) else IV.point(other)
        a, b, c, d = self.lo, self.hi, other.lo, other.hi
        lo = min(_widen_mul(a, c, False), _widen_mul(a, d, False),
                 _widen_mul(b, c, False), _widen_mul(b, d, False))
        hi = max(_widen_mul(a, c, True), _widen_mul(a, d, True),
                 _widen_mul(b, c, True), _widen_mul(b, d, True))
        return IV(lo, hi)

    def __rmul__(self, other) -> 'IV':
        return self * other

    def __truediv__(self, other) -> 'IV':
        other = other if isinstance(other, IV) else IV.point(other)
        if other.lo <= 0.0 <= other.hi:
            return IV.entire()
        a, b, c, d = self.lo, self.hi, other.lo, other.hi
        lo = min(_widen_div(a, c, False), _widen_div(a, d, False),
                 _widen_div(b, c, False), _widen_div(b, d, False))
        hi = max(_widen_div(a, c, True), _widen_div(a, d, True),
                 _widen_div(b, c, True), _widen_div(b, d, True))
        return IV(lo, hi)

    def sqrt(self) -> 'IV':
        if self.hi < 0.0:
            return IV.entire()
        lo = 0.0 if self.lo <= 0.0 else math.sqrt(self.lo)
        hi = math.sqrt(self.hi)
        if self.lo > 0.0 and math.isfinite(lo):
            lo = math.nextafter(lo, -math.inf)
        if math.isfinite(hi):
            hi = math.nextafter(hi, math.inf)
        return IV(max(lo, 0.0) if self.lo <= 0.0 else lo, hi)

    def _elem(self, fn) -> 'IV':
        """Apply an mpmath.iv function to this interval and round outward to binary64."""
        _set_prec()
        # iv.mpf([lo,hi]) of binary64 ends is exact at PREC >= 53.
        z = fn(iv.mpf([self.lo, self.hi]))
        return IV.from_mpf_interval(z.a, z.b)

    def sin(self) -> 'IV':
        return self._elem(iv.sin)

    def cos(self) -> 'IV':
        return self._elem(iv.cos)

    def tan(self) -> 'IV':
        # tan has poles at odd multiples of pi/2; if the interval might contain
        # one, return the entire line (the caller then fails the kill).
        return self._elem(iv.tan)

    def arctan(self) -> 'IV':
        """Enclosure of arctan on this interval (constants path; see assumption 3)."""
        _set_prec()
        lo = mp.atan(mpf(self.lo)) - WIDEN_ATAN
        hi = mp.atan(mpf(self.hi)) + WIDEN_ATAN
        return IV(_mpf_to_bin64_down(lo), _mpf_to_bin64_up(hi))


def iv_pi() -> IV:
    _set_prec()
    p = iv.pi
    return IV.from_mpf_interval(p.a, p.b)


def iv_from_rational(numer: int, denom: int) -> IV:
    """Enclosure of the exact rational numer/denom."""
    if denom == 0:
        return IV.entire()
    # Use interval division of singletons of the integers (exact binary64
    # for |numer|, |denom| < 2^53, which covers 1/100 and 1/20).
    if abs(numer) < 2**53 and abs(denom) < 2**53:
        return IV.point(float(numer)) / IV.point(float(denom))
    _set_prec()
    q = iv.mpf(numer) / iv.mpf(denom)
    return IV.from_mpf_interval(q.a, q.b)


def halfwidth_up(lo: float, hi: float, c: float) -> float:
    """Rigorous upper bound of max(c-lo, hi-c) for exact binary64 lo, hi, c."""
    left = IV.point(c) - IV.point(lo)
    right = IV.point(hi) - IV.point(c)
    return max(left.hi, right.hi)


def mid_proposal(lo: float, hi: float) -> float:
    """IEEE binary64 midpoint, used only as a proposal (frame center / split)."""
    return (lo + hi) * 0.5


def sin_max_upper(theta_lo: IV, theta_hi: IV, pi: IV, pi2: IV) -> float:
    """Upper bound of max sin(t) for t in the real interval
    ([theta_lo, theta_hi] as a range of possible values) intersected with [0, pi].

    theta_lo and theta_hi may themselves be intervals (e.g. box_lo - RT).
    We take the widest possible range [theta_lo.lo, theta_hi.hi].
    """
    a = max(theta_lo.lo, 0.0)
    b = min(theta_hi.hi, pi.hi)     # pi.hi >= pi, so this may extend slightly past pi
    if b < 0.0 or a > pi.hi or a > b:
        return 0.0
    # If the range might contain pi/2, sin may reach 1.
    # a <= pi/2 is possible when a <= pi2.hi; pi/2 <= b is possible when pi2.lo <= b.
    if a <= pi2.hi and b >= pi2.lo:
        return 1.0
    # Otherwise the range (even widened) lies on one side of pi/2; the maximum
    # is at an endpoint.  Evaluate sin in interval arithmetic at the ends.
    s1 = IV.point(a).sin().hi
    s2 = IV.point(b).sin().hi
    return max(s1, s2, 0.0)


def bits(x: float) -> int:
    """IEEE 754 binary64 bit pattern as an unsigned 64-bit integer."""
    import struct
    return struct.unpack('<Q', struct.pack('<d', float(x)))[0]


def from_bits(u: int) -> float:
    import struct
    return struct.unpack('<d', struct.pack('<Q', int(u) & ((1 << 64) - 1)))[0]
