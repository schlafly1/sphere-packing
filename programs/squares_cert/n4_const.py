# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Rigorous constants and the gauge-fixed root domain for four squares.

R0 = arctan(sqrt(1+sqrt(5))).  For a positive exact rational eta (the default
eta is 1/100), the test circumradius RT is the greatest binary64 number that
is still a lower bound of the exact real R0+eta.  The search proves there is
no packing of four squares of circumradius RT, hence R_opt < RT <= R0+eta.

All domain endpoints are outward enclosures of the true real domain at this
RT (lower ends rounded down, upper ends rounded up).  There is no 1e-12
padding.  Midpoints are not used here.
"""
from __future__ import annotations
from fractions import Fraction
from dataclasses import dataclass
import math
import numpy as np
from n4_iv import IV, iv_pi, iv_from_rational, _set_prec, PREC


@dataclass(frozen=True)
class Spec:
    """Everything the replay needs, besides the certificate tree."""
    eta: Fraction                 # exact rational, e.g. 1/100
    R0_lo: float                  # binary64 enclosure of R0
    R0_hi: float
    RT_true_lo: float             # enclosure of exact R0+eta
    RT_true_hi: float
    RT: float                     # exact binary64 test circumradius, RT <= R0+eta
    pi_lo: float
    pi_hi: float
    pi2_lo: float
    pi2_hi: float
    twopi_lo: float
    twopi_hi: float
    two_r_lo: float               # enclosure of 2*arctan(tan(RT)/sqrt(2))
    two_r_hi: float
    tammes_lo: float              # enclosure of arccos(-1/3)
    tammes_hi: float
    domain: np.ndarray            # (9,2) binary64, contains the true domain
    pdepth: int = 4
    minw: float = 1e-6            # float threshold, survivors only (non-kill)

    @property
    def pi(self) -> IV:
        return IV(self.pi_lo, self.pi_hi)

    @property
    def pi2(self) -> IV:
        return IV(self.pi2_lo, self.pi2_hi)

    @property
    def RT_iv(self) -> IV:
        # The test radius is an exact binary64 number.
        return IV.point(self.RT)


def _r0_enclosure() -> IV:
    """Enclosure of arctan(sqrt(1+sqrt(5)))."""
    _set_prec()
    five = IV.point(5.0)
    inner = (IV.point(1.0) + five.sqrt()).sqrt()
    return inner.arctan()


def _tammes_enclosure(pi: IV) -> IV:
    """arccos(-1/3) = pi - arctan(sqrt(8)), since arccos(-x) = pi - arccos(x)
    and arccos(1/3) = arctan(sqrt(1-(1/3)^2)/(1/3)) = arctan(sqrt(8))."""
    eight = IV.point(8.0)
    return pi - eight.sqrt().arctan()


def _two_r_enclosure(RT: float) -> IV:
    """2 * arctan(tan(RT)/sqrt(2)), with RT an exact binary64."""
    # RT is in (0, pi/2) for our etas (R0 ~ 1.06, eta <= 0.05).
    t = IV.point(RT).tan()
    den = IV.point(2.0).sqrt()
    return (t / den).arctan() * 2.0


def make_spec(eta: Fraction | str | float = Fraction(1, 100), pdepth: int = 4) -> Spec:
    if isinstance(eta, float):
        # A float argument is treated as that exact binary64 eta (legacy).
        # Prefer a Fraction or a decimal string.
        et = Fraction(eta).limit_denominator(10**12)
        # If the caller passed a float that is intended as 0.01 or 0.05, keep
        # the exact decimal only when they used a Fraction or string.  Here we
        # keep the binary64 singleton as an exact eta, and warn via the type.
        eta_iv = IV.point(float(eta))
        eta_frac = Fraction(float(eta))
    elif isinstance(eta, str):
        eta_frac = Fraction(eta)
        eta_iv = iv_from_rational(eta_frac.numerator, eta_frac.denominator)
    else:
        eta_frac = Fraction(eta)
        eta_iv = iv_from_rational(eta_frac.numerator, eta_frac.denominator)

    pi = iv_pi()
    pi2 = pi * 0.5
    twopi = pi * 2.0
    R0 = _r0_enclosure()
    RT_true = R0 + eta_iv
    # Test radius: greatest binary64 <= exact R0+eta, i.e. the lower end of
    # the enclosure (already rounded down).  Then RT <= R0+eta.
    RT = RT_true.lo
    if not (0.0 < RT < pi2.lo):
        raise RuntimeError(f'Test radius RT={RT} is not in (0, pi/2)')

    two_r = _two_r_enclosure(RT)
    tammes = _tammes_enclosure(pi)

    # Domain, outward: lower ends use downward endpoints, upper ends upward.
    # Variables: (theta1, psi0, psi1, theta2, phi2, psi2, theta3, phi3, psi3)
    # True domain:
    #   [2r, Tammes] x [0, pi/2]^2 x ([2r, pi] x [0, pi] x [0, pi/2])
    #                  x ([2r, pi] x [0, 2pi] x [0, pi/2])
    z = 0.0
    domain = np.array([
        [two_r.lo, tammes.hi],
        [z,        pi2.hi],
        [z,        pi2.hi],
        [two_r.lo, pi.hi],
        [z,        pi.hi],
        [z,        pi2.hi],
        [two_r.lo, pi.hi],
        [z,        twopi.hi],
        [z,        pi2.hi],
    ], dtype=np.float64)

    spec = Spec(
        eta=eta_frac,
        R0_lo=R0.lo, R0_hi=R0.hi,
        RT_true_lo=RT_true.lo, RT_true_hi=RT_true.hi,
        RT=RT,
        pi_lo=pi.lo, pi_hi=pi.hi,
        pi2_lo=pi2.lo, pi2_hi=pi2.hi,
        twopi_lo=twopi.lo, twopi_hi=twopi.hi,
        two_r_lo=two_r.lo, two_r_hi=two_r.hi,
        tammes_lo=tammes.lo, tammes_hi=tammes.hi,
        domain=domain,
        pdepth=pdepth,
    )
    return spec


def parse_eta(s: str) -> Fraction:
    """Parse a command-line eta as an exact rational.  Decimal tokens such as
    '0.01' and '0.05' are 1/100 and 1/20, not the binary64 rounding of those
    decimals.  Fractions '1/100' are accepted."""
    s = s.strip()
    return Fraction(s)


def old_float_RT(eta: float) -> float:
    """The test radius used by programs/squares/n4_bb_iv.py: fl(R*)+float(eta)."""
    RS = float(np.arctan(np.sqrt(1.0 + np.sqrt(5.0))))
    return RS + float(eta)


def domain_contains_true(spec: Spec) -> list[str]:
    """Return a list of failure messages (empty iff the float domain contains
    the true real domain, as far as our enclosures can tell)."""
    fails = []
    # lower ends must be <= the true lower ends; we have two_r.lo <= 2r <= two_r.hi
    # so it is enough that domain[i,0] <= two_r.lo for the 2r coordinates,
    # and 0 for the others.  Upper ends: domain[i,1] >= the upper enclosure.
    d = spec.domain
    checks = [
        (0, 'theta1 lo', d[0, 0], spec.two_r_lo, 'le'),
        (0, 'theta1 hi', d[0, 1], spec.tammes_hi, 'ge'),
        (1, 'psi0 hi',   d[1, 1], spec.pi2_hi, 'ge'),
        (2, 'psi1 hi',   d[2, 1], spec.pi2_hi, 'ge'),
        (3, 'theta2 lo', d[3, 0], spec.two_r_lo, 'le'),
        (3, 'theta2 hi', d[3, 1], spec.pi_hi, 'ge'),
        (4, 'phi2 hi',   d[4, 1], spec.pi_hi, 'ge'),
        (5, 'psi2 hi',   d[5, 1], spec.pi2_hi, 'ge'),
        (6, 'theta3 lo', d[6, 0], spec.two_r_lo, 'le'),
        (6, 'theta3 hi', d[6, 1], spec.pi_hi, 'ge'),
        (7, 'phi3 hi',   d[7, 1], spec.twopi_hi, 'ge'),
        (8, 'psi3 hi',   d[8, 1], spec.pi2_hi, 'ge'),
    ]
    for _, name, have, need, op in checks:
        if op == 'le' and not (have <= need):
            fails.append(f'{name}: domain {have} should be <= {need}')
        if op == 'ge' and not (have >= need):
            fails.append(f'{name}: domain {have} should be >= {need}')
    if not (spec.RT <= spec.RT_true_lo or math.nextafter(spec.RT, math.inf) >= spec.RT_true_lo):
        # RT is defined as RT_true.lo, so equality must hold.
        if spec.RT != spec.RT_true_lo:
            fails.append(f'RT {spec.RT} is not the lower end {spec.RT_true_lo} of R0+eta')
    if spec.RT > spec.RT_true_hi:
        fails.append('RT exceeds the upper enclosure of R0+eta (unsound for R_opt < R0+eta)')
    # RT <= every point of the enclosure's lower bound means RT <= R0+eta.
    if spec.R0_lo > spec.R0_hi or spec.RT_true_lo > spec.RT_true_hi:
        fails.append('empty enclosure')
    if not (0.0 < spec.two_r_lo <= spec.two_r_hi < spec.pi_lo):
        fails.append(f'2r enclosure implausible: {spec.two_r_lo}, {spec.two_r_hi}')
    if spec.two_r_lo > spec.tammes_hi:
        # Not a failure of the enclosure: the gauge-fixed domain is empty
        # because 2r > Tammes N=4, so no packing exists at this RT.
        fails.append(f'EMPTY_DOMAIN: 2r_lo={spec.two_r_lo} > Tammes_hi={spec.tammes_hi} '
                     f'(inscribed-cap + Tammes already refute this RT)')
    elif spec.domain[0, 0] > spec.domain[0, 1]:
        fails.append('theta1 interval is inverted')
    return fails


if __name__ == '__main__':
    import json
    for s in ('0.01', '0.05', '1/100'):
        spec = make_spec(parse_eta(s))
        fails = domain_contains_true(spec)
        old = old_float_RT(float(spec.eta))
        print(f'eta={spec.eta}')
        print(f'  R0 in [{spec.R0_lo}, {spec.R0_hi}]  width={spec.R0_hi-spec.R0_lo}')
        print(f'  R0+eta in [{spec.RT_true_lo}, {spec.RT_true_hi}]')
        print(f'  RT (test, exact bin64) = {spec.RT!r}  hex={float.hex(spec.RT)}')
        print(f'  old fl(R*)+fl(eta)     = {old!r}  hex={float.hex(old)}')
        print(f'  old - RT               = {old - spec.RT!r}')
        print(f'  old <= R0+eta? (old <= RT_true_hi) {old <= spec.RT_true_hi}; '
              f'old >= RT_true_lo {old >= spec.RT_true_lo}')
        print(f'  2r in [{spec.two_r_lo}, {spec.two_r_hi}]  Tammes in [{spec.tammes_lo}, {spec.tammes_hi}]')
        print(f'  pi in [{spec.pi_lo}, {spec.pi_hi}]')
        print(f'  domain checks: {"OK" if not fails else fails}')
        print(f'  domain lo/hi = {spec.domain.tolist()}')
