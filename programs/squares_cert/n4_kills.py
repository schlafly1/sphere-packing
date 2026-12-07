# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Interval kill tests for four squares (the specification used by the search
and by the replay).  Midpoints and Chebyshev candidate points are proposals
only.  A kill is accepted only if the outward-rounded interval tests succeed.

Kill kinds
---------
cap      : some pair of centers has angular distance < 2r throughout the box,
           proved by comparing cosines (no interval arccos).
minpair  : some pair other than (0,1) has angular distance < theta1_lo
           throughout the box, contradicting the closest-pair gauge.
overlap  : a recorded (or proposed) point p satisfies (p · N_e)/|p| >
           sin(min(s, pi/2)) on all eight edge normals of squares i and j,
           with frames at the float midpoint and motion budgets s that are
           rigorous upper bounds over the box.
pairref  : a recorded sub-tree partitions the box in the variables of a single
           pair, and every sub-leaf is a cap or overlap.

The motion lemma itself (rotating by delta about an axis moves a point at
angle a from the axis by at most |delta| sin a, and per-axis budgets add) is
a paper lemma, as in the existing n4_bb.py / N4_THEOREM.md.
"""
from __future__ import annotations
import itertools
from typing import Optional

import numpy as np

from n4_iv import IV, halfwidth_up, mid_proposal, sin_max_upper
from n4_const import Spec

# Combinations used by the float Chebyshev proposer (same as n4_far.py).
_PR = np.array(list(itertools.combinations(range(8), 2)))
_TR = np.array(list(itertools.combinations(range(8), 3)))

# Variables of each square in the 9-D gauge.
VARS = {0: [1], 1: [0, 2], 2: [3, 4, 5], 3: [6, 7, 8]}


# ---------------------------------------------------------------------------
# Frames (interval), at a proposed float center
# ---------------------------------------------------------------------------
def _iv(x) -> IV:
    return x if isinstance(x, IV) else IV.point(float(x))


def Rz(a) -> list:
    a = _iv(a)
    c, s = a.cos(), a.sin()
    z, o = IV.point(0.0), IV.point(1.0)
    return [[c, -s, z], [s, c, z], [z, z, o]]


def Ry(a) -> list:
    a = _iv(a)
    c, s = a.cos(), a.sin()
    z, o = IV.point(0.0), IV.point(1.0)
    return [[c, z, s], [z, o, z], [-s, z, c]]


def mm(A, B) -> list:
    z = IV.point(0.0)
    return [[sum((A[i][k] * B[k][j] for k in range(3)), z) for j in range(3)]
            for i in range(3)]


def ivframe(k: int, c) -> list:
    """Interval frame of square k at the proposed coordinates c (length 9)."""
    c = [float(x) for x in c]
    if k == 0:
        return Rz(c[1])
    if k == 1:
        return mm(Ry(c[0]), Rz(c[2]))
    t, p, s = c[3 * k - 3], c[3 * k - 2], c[3 * k - 1]
    return mm(mm(Rz(p), Ry(t)), Rz(s))


def col(M, j: int):
    return [M[i][j] for i in range(3)]


def dot(a, b) -> IV:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


# ---------------------------------------------------------------------------
# Motion budgets
# ---------------------------------------------------------------------------
def motions(box: np.ndarray, spec: Spec):
    """Rigorous per-square upper bounds (as binary64, rounded up):
    cm[k] = center displacement, sm[k] = vertex displacement, over the box.
    The float midpoint c is only the point from which the half-widths are
    measured; hw covers both sides with outward rounding.
    """
    box = np.asarray(box, dtype=np.float64)
    c = np.array([mid_proposal(box[i, 0], box[i, 1]) for i in range(9)])
    hw = [halfwidth_up(box[i, 0], box[i, 1], c[i]) for i in range(9)]
    RT = spec.RT
    sR = IV.point(RT).sin()          # singleton RT, interval sin, take .hi below
    pi, pi2 = spec.pi, spec.pi2
    # Square 0: only spin psi0 about the pole; center is fixed.
    # Square 1: Ry(theta1) then spin; center moves with theta1 only.
    cm = [0.0, hw[0]]
    sm = [(IV.point(hw[1]) * sR).hi,
          (IV.point(hw[0]) + IV.point(hw[2]) * sR).hi]
    for k in (2, 3):
        t, p, q = 3 * k - 3, 3 * k - 2, 3 * k - 1
        # max sin on the center-colatitude range [box_t lo, box_t hi]
        smax_c = sin_max_upper(IV.point(box[t, 0]), IV.point(box[t, 1]), pi, pi2)
        # vertex colatitude range [theta - RT, theta + RT], with outward RT
        lo_v = IV.point(box[t, 0]) - IV.point(RT)
        hi_v = IV.point(box[t, 1]) + IV.point(RT)
        smax_v = sin_max_upper(lo_v, hi_v, pi, pi2)
        cm.append((IV.point(hw[t]) + IV.point(hw[p]) * IV.point(smax_c)).hi)
        sm.append((IV.point(hw[t]) + IV.point(hw[p]) * IV.point(smax_v)
                   + IV.point(hw[q]) * sR).hi)
    return c, cm, sm


# ---------------------------------------------------------------------------
# Cap / minpair (cosine tests)
# ---------------------------------------------------------------------------
def _r2_cos_sin(spec: Spec):
    """Enclosure of (cos(2r), sin(2r)) at the test radius, using the exact
    identities cos(2r) = (1-t2)/(1+t2), sin(2r) = 2*sqrt(t2)/(1+t2) with
    t2 = tan^2(RT)/2, and also an interval lower bound on 2r itself."""
    RT = IV.point(spec.RT)
    t2 = (RT.tan() * RT.tan()) / 2.0
    den = IV.point(1.0) + t2
    cX = (IV.point(1.0) - t2) / den
    sX = (IV.point(2.0) * t2.sqrt()) / den
    # 2r lower bound from the precomputed enclosure, intersected with a fresh one.
    two_r_lo = spec.two_r_lo
    return cX, sX, two_r_lo


def iv_close(box, i, j, spec: Spec, cX: IV, sX: IV, Xlo: float, cm) -> bool:
    """Prove that the angular distance between centers i and j is < X
    throughout the box, where X is a positive angle with cos X in cX, sin X
    in sX, and X >= Xlo.  Uses arccos(u) < X  <=>  u > cos X, after
    subtracting the motion: need Ci·Cj > cos(X - (cm_i+cm_j)), valid when
    0 <= cm_i+cm_j < Xlo."""
    c = [mid_proposal(box[k, 0], box[k, 1]) for k in range(9)]
    Fi, Fj = ivframe(i, c), ivframe(j, c)
    Ci, Cj = col(Fi, 2), col(Fj, 2)
    u = IV.point(cm[i]) + IV.point(cm[j])
    if not (u.hi < Xlo):
        return False
    # cos(X - u) = cos X cos u + sin X sin u
    cY = cX * u.cos() + sX * u.sin()
    return dot(Ci, Cj).lo > cY.hi


def prove_cap(box, i, j, spec: Spec, cm=None) -> bool:
    if cm is None:
        _, cm, _ = motions(box, spec)
    cX, sX, Xlo = _r2_cos_sin(spec)
    return iv_close(box, i, j, spec, cX, sX, Xlo, cm)


def prove_minpair(box, i, j, spec: Spec, cm=None) -> bool:
    """d_ij < theta1_lo throughout the box.  theta1_lo is the exact binary64
    lower end of the box, which is a lower bound of every theta1 in the box
    (the box is closed).  We take X = theta1_lo (singleton), so Xlo = theta1_lo
    and (cX, sX) = (cos, sin) of that exact float."""
    if (i, j) == (0, 1) or (j, i) == (0, 1):
        return False
    if cm is None:
        _, cm, _ = motions(box, spec)
    X = float(box[0, 0])
    if X <= 0.0:
        return False
    XIV = IV.point(X)
    return iv_close(box, i, j, spec, XIV.cos(), XIV.sin(), X, cm)


# ---------------------------------------------------------------------------
# Overlap (Chebyshev witness)
# ---------------------------------------------------------------------------
_NL_CACHE = {}


def _iv_local_normals(spec: Spec):
    """Inward edge normals of the model square of circumradius RT, in the
    local frame (center e_z, vertices at azimuth k*pi/2)."""
    key = bits_key(spec.RT)
    if key in _NL_CACHE:
        return _NL_CACHE[key]
    RT = IV.point(spec.RT)
    sR, cR = RT.sin(), RT.cos()
    # k*pi/2 for k=0,1,2,3: use the enclosed pi/2, times k.
    # For k=0 the angle is exact 0; for k=2 it is exactly pi (use enclosed pi).
    angles = [IV.point(0.0), spec.pi2, spec.pi, spec.pi + spec.pi2]
    V = []
    for a in angles:
        V.append([sR * a.cos(), sR * a.sin(), cR])

    def cross(a, b):
        return [a[1] * b[2] - a[2] * b[1],
                a[2] * b[0] - a[0] * b[2],
                a[0] * b[1] - a[1] * b[0]]

    out = []
    for k in range(4):
        n = cross(V[k], V[(k + 1) % 4])
        nn = dot(n, n).sqrt()
        # If the norm interval contains 0 we cannot normalize; the test will fail.
        out.append([n[r] / nn for r in range(3)])
    _NL_CACHE[key] = out
    return out


def bits_key(x: float) -> int:
    from n4_iv import bits
    return bits(float(x))


def prove_overlap(box, i, j, p, spec: Spec, sm=None) -> bool:
    """Accept the proposed unit-ish point p if it is certified interior to
    both squares with margin strictly above the motion budgets."""
    if sm is None:
        _, _, sm = motions(box, spec)
    c = [mid_proposal(box[k, 0], box[k, 1]) for k in range(9)]
    Fi, Fj = ivframe(i, c), ivframe(j, c)
    nl = _iv_local_normals(spec)
    # World normals: N = n_local · (frame rows) = n_local mapped by F^T,
    # i.e. components N_r = sum_e nl_e F_{r e}?  Local normal is a row in
    # the local frame; world = F @ n_local, so component r is dot(row_r of
    # F, n)?  The original uses N = Nl @ F.T, i.e. world = F @ n_local,
    # component r = sum_s F[r,s] * nl[s] = dot(row r of F, nl).
    def world_normals(F):
        out = []
        for e in range(4):
            # n_world = F @ n_local; F rows are the coordinate rows.
            # F[r][s] is interval; n_world[r] = sum_s F[r][s] * nl[s]
            out.append([F[r][0] * nl[e][0] + F[r][1] * nl[e][1] + F[r][2] * nl[e][2]
                        for r in range(3)])
        return out

    NI, NJ = world_normals(Fi), world_normals(Fj)
    # Threshold: sin(min(s, pi/2)).  s is already an upper bound (float).
    # min(s, pi/2): we need an *upper* bound of sin(min(s_true, pi/2)).
    # s_true <= sm[k], so min(s_true, pi/2) <= min(sm[k], pi/2).
    # If sm[k] might be >= pi/2, min <= pi/2 and sin <= 1; use 1 as the threshold
    # only if we cannot prove sm[k] < pi/2.  If sm[k] < pi2.lo, sin is increasing
    # and we take sin(sm[k]).hi.
    def thr(s):
        if s >= spec.pi2_lo:
            return 1.0
        return IV.point(s).sin().hi

    thi, thj = thr(sm[i]), thr(sm[j])
    pv = [IV.point(float(x)) for x in np.asarray(p, dtype=np.float64).reshape(3)]
    pn = dot(pv, pv).sqrt()
    if not pn.finite() or pn.lo <= 0.0:
        return False
    # (p · n)/|p| > threshold, i.e. (p·n)/pn .lo > threshold
    if not all((dot(pv, n) / pn).lo > thi for n in NI):
        return False
    if not all((dot(pv, n) / pn).lo > thj for n in NJ):
        return False
    return True


# ---------------------------------------------------------------------------
# Float proposer for overlap (search only; replay does not use this)
# ---------------------------------------------------------------------------
def _float_Rz(a):
    c, s = np.cos(a), np.sin(a)
    return np.array([[c, -s, 0], [s, c, 0], [0, 0, 1.0]])


def _float_Ry(a):
    c, s = np.cos(a), np.sin(a)
    return np.array([[c, 0, s], [0, 1.0, 0], [-s, 0, c]])


def float_frame(k, c):
    c = np.asarray(c, dtype=np.float64)
    if k == 0:
        return _float_Rz(c[1])
    if k == 1:
        return _float_Ry(c[0]) @ _float_Rz(c[2])
    t, p, s = c[3 * k - 3], c[3 * k - 2], c[3 * k - 1]
    return _float_Rz(p) @ _float_Ry(t) @ _float_Rz(s)


def propose_overlap_points(box, i, j, spec: Spec, sm=None, nkeep: int = 5):
    """Float search for Chebyshev candidates.  Returns a list of proposed
    points (not a proof)."""
    box = np.asarray(box, dtype=np.float64)
    c = np.array([mid_proposal(box[k, 0], box[k, 1]) for k in range(9)])
    if sm is None:
        _, _, sm = motions(box, spec)
    R = spec.RT
    Fi, Fj = float_frame(i, c), float_frame(j, c)
    V = np.array([[np.sin(R) * np.cos(k * np.pi / 2),
                   np.sin(R) * np.sin(k * np.pi / 2),
                   np.cos(R)] for k in range(4)])
    Nl = np.cross(V, np.roll(V, -1, 0))
    nn = np.linalg.norm(Nl, axis=1)
    if not np.all(nn > 0):
        return []
    Nl = Nl / nn[:, None]
    N = np.vstack([Nl @ Fi.T, Nl @ Fj.T])
    a, b, cc = N[_TR[:, 0]], N[_TR[:, 1]], N[_TR[:, 2]]
    p = np.cross(a - b, a - cc)
    pn = np.linalg.norm(p, axis=1)
    p = p[pn > 1e-12] / pn[pn > 1e-12, None]
    q = N[_PR[:, 0]] + N[_PR[:, 1]]
    qn = np.linalg.norm(q, axis=1)
    q = q[qn > 1e-12] / qn[qn > 1e-12, None]
    p = np.vstack([p, -p, q, N, Fi[:, 2], Fj[:, 2]])
    m = p @ N.T
    si, sj = sm[i], sm[j]
    thi = np.sin(min(si, np.pi / 2))
    thj = np.sin(min(sj, np.pi / 2))
    # Loose float prefilter (1e-12 is a proposal filter, not a proof).
    ok = (m[:, :4] > thi + 1e-12).all(1) & (m[:, 4:] > thj + 1e-12).all(1)
    cand = np.where(ok)[0]
    if len(cand) == 0:
        return []
    score = np.minimum(m[cand, :4].min(1) - thi, m[cand, 4:].min(1) - thj)
    best = cand[np.argsort(-score)][:nkeep]
    return [p[idx] for idx in best]


def find_overlap(box, i, j, spec: Spec, sm=None):
    """Return a certified witness point, or None."""
    if sm is None:
        _, _, sm = motions(box, spec)
    for p in propose_overlap_points(box, i, j, spec, sm=sm):
        if prove_overlap(box, i, j, p, spec, sm=sm):
            return np.asarray(p, dtype=np.float64)
    return None


# ---------------------------------------------------------------------------
# Pair-local refinement (search records a sub-tree; replay re-verifies it)
# ---------------------------------------------------------------------------
def pair_split_choice(box, i, j, spec: Spec):
    """Deterministic split used inside pair_refine (and recorded).  Heuristic
    only: largest weighted width among the variables of squares i and j."""
    sR = float(np.sin(spec.RT))  # proposal weight, not a bound
    w = (box[:, 1] - box[:, 0]) * np.array([1, sR, sR, 1, 1, sR, 1, 1, sR])
    idx = sorted(set(VARS[i]) | set(VARS[j]))
    dd = idx[int(np.argmax(w[idx]))]
    m = mid_proposal(box[dd, 0], box[dd, 1])
    return dd, m


def apply_split(box, var, mid):
    b1, b2 = box.copy(), box.copy()
    # Both halves closed, sharing the exact binary64 midpoint.
    b1[var, 1] = mid
    b2[var, 0] = mid
    return b1, b2


def split_is_valid(box, var, mid) -> bool:
    return 0 <= var < 9 and box[var, 0] <= mid <= box[var, 1]


def contact_split_choice(box, spec: Spec, amb):
    """Main-tree split, optionally restricted to the contact graph.  Recorded."""
    sR = float(np.sin(spec.RT))
    w = (box[:, 1] - box[:, 0]) * np.array([1, sR, sR, 1, 1, sR, 1, 1, sR])
    if amb:
        sel = sorted({v for p in amb for k in p for v in VARS[k]})
        mask = np.zeros(9)
        mask[sel] = 1
        w = w * mask
    d = int(np.argmax(w))
    m = mid_proposal(box[d, 0], box[d, 1])
    return d, m
