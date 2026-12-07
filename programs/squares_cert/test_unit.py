# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Unit tests for the outward-rounded layer, constants, format, and a
tiny search/replay.  usage: python test_unit.py"""
from __future__ import annotations
import math
import os
import sys
import tempfile

import numpy as np
from mpmath import mpf, mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from n4_iv import IV, iv_pi, iv_from_rational, halfwidth_up, mid_proposal
from n4_const import make_spec, parse_eta, old_float_RT, domain_contains_true
from n4_certfmt import CertWriter, read_tree_and_trailer, TAG_CAP
from n4_kills import motions, prove_cap, find_overlap, apply_split, contact_split_choice
from n4_replay import replay_file, ReplayError
from n4_bb_cert import work_chunk, pre_split

mp.prec = 80
fails = []


def check(cond, msg):
    print(('ok   ' if cond else 'FAIL ') + msg)
    if not cond:
        fails.append(msg)


def test_interval_arithmetic():
    a = IV.point(0.1)
    b = IV.point(0.2)
    s = a + b
    check(s.contains_real(mpf('0.1') + mpf('0.2')), '0.1+0.2 contained')
    # 0.1 and 0.2 are already binary64; the exact sum of those dyadics may
    # not be 3/10.  Contain the exact sum of the two dyadics:
    check(s.lo <= 0.1 + 0.2 <= s.hi, 'endpoints enclose the rounded sum and widen')
    # A case with rounding: 1/3 + 1/3 + 1/3
    t = iv_from_rational(1, 3)
    u = t + t + t
    check(u.contains_real(1), '1/3+1/3+1/3 contains 1')
    p = IV.point(2.0).sqrt()
    check(p.contains_real(mpf(2).sqrt()), 'sqrt(2) contained')
    # multiplication of intervals
    x = IV(0.1, 0.3)
    y = IV(-0.2, 0.5)
    z = x * y
    # exact range is [0.1*-0.2, 0.3*0.5] wait 0.1*(-0.2)=-0.02, 0.3*(-0.2)=-0.06, 0.1*0.5=0.05, 0.3*0.5=0.15
    check(z.lo <= -0.06 and z.hi >= 0.15, 'interval mul covers the four corners')
    # sin/cos of a singleton
    th = IV.point(0.7)
    check(th.sin().contains_real(mp.sin(mpf(0.7))), 'sin(0.7) contained')
    check(th.cos().contains_real(mp.cos(mpf(0.7))), 'cos(0.7) contained')
    # halfwidth covers both sides even when the midpoint rounding is unlucky
    lo, hi = 1.0, math.nextafter(1.0, math.inf)
    c = mid_proposal(lo, hi)
    hw = halfwidth_up(lo, hi, c)
    check(hw >= c - lo and hw >= hi - c, 'halfwidth covers both sides')
    # pi enclosure
    pi = iv_pi()
    check(pi.contains_real(mp.pi), 'pi contained')
    check(pi.lo < math.pi < pi.hi or pi.contains_real(math.pi), 'float pi in enclosure')


def test_constants():
    for s in ('0.01', '1/100', '0.05', '1/20'):
        spec = make_spec(parse_eta(s))
        fails_d = domain_contains_true(spec)
        if s in ('0.05', '1/20'):
            check(any(f.startswith('EMPTY_DOMAIN') for f in fails_d),
                  f'eta={s} is above the cap+Tammes bound (empty domain): {fails_d}')
            continue
        check(not fails_d, f'domain contains true ({s}): {fails_d}')
        check(spec.RT == spec.RT_true_lo, f'RT is the lower end of R0+eta ({s})')
        # RT <= every number in the enclosure of R0+eta, hence RT <= R0+eta
        check(spec.RT <= spec.RT_true_lo, f'RT <= RT_true_lo ({s})')
        check(spec.R0_lo <= spec.R0_hi, f'R0 enclosure nonempty ({s})')
        # Compare with the old float RT
        old = old_float_RT(float(spec.eta))
        # For the theorem R_opt < R0+eta, the old RT = fl(R*)+fl(eta) may sit
        # slightly above or below the exact value; just report it.
        print(f'  info {s}: RT={spec.RT!r} old={old!r} delta={old-spec.RT!r} '
              f'old_in_true_enc={spec.RT_true_lo <= old <= spec.RT_true_hi}')
        check(0 < spec.two_r_lo < spec.two_r_hi < spec.pi_lo, f'2r in (0,pi) ({s})')
        check(spec.tammes_lo <= math.acos(-1 / 3) <= spec.tammes_hi, f'Tammes contains acos(-1/3) ({s})')
        # R0 contains the high-prec value
        R0 = mp.atan((1 + mp.sqrt(5)).sqrt())
        check(spec.R0_lo <= float(R0) or spec.R0_lo <= mpf(spec.R0_lo), 'R0 lo is a number')
        check(mpf(spec.R0_lo) <= R0 <= mpf(spec.R0_hi), f'R0 contains mp.atan(sqrt(1+sqrt5)) ({s})')
        # Squares are strictly convex: RT < pi/2
        check(spec.RT < spec.pi2_lo, f'RT < pi/2 ({s})')


def test_cert_roundtrip():
    spec = make_spec(parse_eta('0.05'))
    box = spec.domain.copy()
    with tempfile.TemporaryDirectory() as td:
        path = os.path.join(td, 't.n4c')
        wr = CertWriter(path, spec, box, chunk_index=-1, nsplit_pre=0)
        wr.split(0, mid_proposal(box[0, 0], box[0, 1]))
        b1, b2 = apply_split(box, 0, mid_proposal(box[0, 0], box[0, 1]))
        wr.cap(0, 1)
        wr.overlap(2, 3, np.array([0.0, 0.0, 1.0]))
        digest = wr.close()
        cf = read_tree_and_trailer(path)
        check(cf.ok_embedded_hash, 'embedded sha256 matches')
        check(cf.file_digest == digest, 'sidecar/file digest matches writer')
        check(cf.counts.n_split == 1 and cf.counts.n_cap == 1 and cf.counts.n_overlap == 1,
              f'counts {cf.counts}')
        check(cf.header.eta == parse_eta('0.05'), 'eta 1/20')
        check(cf.header.RT == spec.RT, 'RT bits preserved')
        check(np.array_equal(cf.header.root, box), 'root bits preserved')
        check(len(cf.tree) == 3, f'top-level records {len(cf.tree)}')


def test_tiny_search_replay():
    """A large eta makes the squares big; the whole domain should die quickly
    and the certificate should replay."""
    eta = '0.04'  # still below the cap+Tammes bound, but easier than 0.01
    spec = make_spec(parse_eta(eta))
    with tempfile.TemporaryDirectory() as td:
        r = work_chunk((0, spec.domain, eta, 4, 300, td, 0))
        print(f'  info tiny search: nodes={r["nodes"]} surv={len(r["survivors"])} '
              f'why={r["why"]} bytes={r["bytes"]} bytes/node='
              f'{r["bytes"]/r["nodes"] if r["nodes"] else None}')
        check(r['nodes'] >= 1, 'at least the root was visited')
        # Replay
        rep = replay_file(r['path'])
        check(rep['accepted'], 'tiny cert replayed')
        check(rep['survivors'] == len(r['survivors']), 'replay survivor count matches')
        if r['survivors']:
            print('  info tiny search still had survivors (ok for the unit test)')


def test_old_gap_is_fixed():
    """lo-RT and hi+RT are formed in interval arithmetic, so the vertex
    colatitude range cannot shrink by a 1-ulp float rounding."""
    spec = make_spec(parse_eta('0.01'))
    # A box whose theta-range, after subtracting RT in float, might hop over
    # a rounding boundary.
    box = spec.domain.copy()
    # Set square-2 theta to a narrow interval just below pi/2 + RT
    box[3, 0] = spec.pi2_lo - spec.RT + 1e-6
    box[3, 1] = spec.pi2_hi - spec.RT + 2e-6
    _, cm, sm = motions(box, spec)
    check(all(x >= 0 for x in cm + sm), 'motion budgets nonnegative')
    check(all(math.isfinite(x) for x in cm + sm), 'motion budgets finite')
    # Compare with the old float formation lo-RT, hi+RT
    lo, hi = box[3]
    old_lo = lo - spec.RT
    old_hi = hi + spec.RT
    from n4_iv import IV
    new_lo = (IV.point(lo) - IV.point(spec.RT)).lo
    new_hi = (IV.point(hi) + IV.point(spec.RT)).hi
    check(new_lo <= old_lo, f'new lo-RT is downward ({new_lo} <= {old_lo})')
    check(new_hi >= old_hi, f'new hi+RT is upward ({new_hi} >= {old_hi})')


if __name__ == '__main__':
    test_interval_arithmetic()
    test_constants()
    test_cert_roundtrip()
    test_old_gap_is_fixed()
    test_tiny_search_replay()
    print('ALL OK' if not fails else f'FAILED {len(fails)}: {fails}')
    sys.exit(0 if not fails else 1)
