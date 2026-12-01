"""
n5_bnb.py - branch-and-bound: certify that 5 congruent equilateral spherical
triangles with vertex angle theta0 cannot be packed (interiors disjoint).

Monotonicity.  Equilateral triangles with the same centre c and the same
vertex directions are nested: for theta1 < theta0 the theta1-triangle is the
geodesic convex hull of points on the radii [c, v_k(theta0)], hence contained
in the theta0-triangle.  So a packing at theta > theta0 shrinks (concentrically)
to a packing at theta0; infeasible at theta0  =>  infeasible for all theta >= theta0.

Normalisation (rigid motions + relabelling).
  T0: centre at the north pole, orientation phi0 = 0 (vertex 0 at azimuth 0).
  Ti (i=1..4): pose  M = Rz(psi) Ry(t) Rz(phi), centre colatitude t,
  azimuth psi, spin phi in [0, 120 deg) (3-fold symmetry of the triangle).
  Since the incircles (radius r) are disjoint, t >= 2r.
  Relabel so that t1 <= t2 <= t3 <= t4.
  The rotations by 120 deg about the pole and the reflection in the
  plane psi = 0 preserve T0 (and all colatitudes), so psi1 in [0, 60 deg].

Box tests (box = product of intervals in the 12 parameters).  The pose at the
box midpoint is evaluated in float64; the motion of any point p of Ti over the
box is bounded (in geodesic distance) by
    D_i(p) = dpsi/2 * S + dt/2 + dphi/2 * sin(rho)
where S = max sin(colatitude of p) over the box and rho = dist(p, centre)
(each Euler rotation moves p by at most angle * distance-to-axis).
A box is discarded if for some pair (i, j) at the midpoint
  (a) d(c_i, c_j) < 2r - Dc_i - Dc_j - eps          (incircles overlap), or
  (b) a sample point p of the boundary of Tj (vertices, edge points) satisfies
      min_k asin(n_k . p) > D_i + D_j(p) + eps       (p strictly inside Ti),
      with n_k the inward edge normals of Ti, D_i = dpsi_i/2 + dt_i/2 + dphi_i/2.
In both cases every configuration in the box has two overlapping triangles.
eps = 1e-9 absorbs floating-point error (float64; no directed rounding --
this is a "rigorous up to a 1e-9 safety margin" certificate, to be redone in
interval arithmetic for a formal proof).

Usage
  python n5_bnb.py run --theta 98.5 --out results/n5_bnb_985_s0.json --shard 0 --nshards 8 [--minsize 1e-4] [--hours 10]
  (resumes automatically from <out>.ckpt.npz; the theta is proven infeasible iff every
   shard finishes with done=true and zero survivors)
"""
import argparse, json, math, os, time
import numpy as np

EPS = 1e-9
NT = 4                     # free triangles
NP = 3 * NT                # parameters per box: (t, psi, phi) x 4


def geom(theta):
    R = math.acos(1 / math.sqrt(3) / math.tan(theta / 2))
    r = math.acos(math.cos(theta / 2) / math.sin(math.pi / 3))
    az = np.array([0, 2 * math.pi / 3, 4 * math.pi / 3])
    V = np.stack([np.sin(R) * np.cos(az), np.sin(R) * np.sin(az), np.full(3, np.cos(R))], 1)
    pts = []
    for k in range(3):
        a, b = V[k], V[(k + 1) % 3]
        for s in (0.0, 0.125, 0.25, 0.375, 0.5, 0.625, 0.75, 0.875):
            p = (1 - s) * a + s * b
            pts.append(p / np.linalg.norm(p))
    pts = np.array(pts)                                  # boundary samples
    rho = np.arccos(np.clip(pts[:, 2], -1, 1))           # distance to centre
    Nrm = np.cross(V, np.roll(V, -1, 0))
    Nrm /= np.linalg.norm(Nrm, axis=1, keepdims=True)    # inward (centre side)
    Nrm *= np.sign(Nrm[:, 2:3])
    return R, r, pts, rho, Nrm


def rot(t, psi, phi):
    """Rz(psi) Ry(t) Rz(phi), vectorised; returns (..., 3, 3)."""
    ct, st_ = np.cos(t), np.sin(t)
    cp, sp = np.cos(psi), np.sin(psi)
    cf, sf = np.cos(phi), np.sin(phi)
    Z = np.zeros_like(t); O = np.ones_like(t)
    Rz1 = np.stack([np.stack([cp, -sp, Z], -1), np.stack([sp, cp, Z], -1), np.stack([Z, Z, O], -1)], -2)
    Ry = np.stack([np.stack([ct, Z, st_], -1), np.stack([Z, O, Z], -1), np.stack([-st_, Z, ct], -1)], -2)
    Rz2 = np.stack([np.stack([cf, -sf, Z], -1), np.stack([sf, cf, Z], -1), np.stack([Z, Z, O], -1)], -2)
    return Rz1 @ Ry @ Rz2


def max_sin(lo, hi):
    """max of sin over [lo, hi] (subset of [0, pi + something]), clipped."""
    lo = np.clip(lo, 0, math.pi); hi = np.clip(hi, 0, math.pi)
    m = np.maximum(np.sin(lo), np.sin(hi))
    return np.where((lo <= math.pi / 2) & (hi >= math.pi / 2), 1.0, m)


class BnB:
    def __init__(self, theta):
        self.theta = theta
        self.R, self.r, self.pts, self.rho, self.N0 = geom(theta)
        self.sinrho = np.sin(self.rho)
        self.pairs = [(i, j) for i in range(5) for j in range(i + 1, 5)]

    def initial(self):
        lo = np.zeros(NP); hi = np.zeros(NP)
        for i in range(NT):
            lo[3*i:3*i+3] = (2 * self.r, 0.0, 0.0)
            hi[3*i:3*i+3] = (math.pi, 2 * math.pi, 2 * math.pi / 3)
        hi[1] = math.pi / 3                               # psi_1 in [0, 60 deg]
        return lo[None], hi[None]

    def test(self, lo, hi):
        """Return boolean mask: True = box may contain a packing (survives)."""
        n = len(lo)
        mid = (lo + hi) / 2; w = (hi - lo) / 2
        t, psi, phi = mid[:, 0::3], mid[:, 1::3], mid[:, 2::3]
        wt, wpsi, wphi = w[:, 0::3], w[:, 1::3], w[:, 2::3]
        alive = np.ones(n, bool)
        # ordering t1 <= t2 <= t3 <= t4
        for i in range(NT - 1):
            alive &= lo[:, 3*i] <= hi[:, 3*(i+1)]
        M = np.concatenate([np.broadcast_to(np.eye(3), (n, 1, 3, 3)), rot(t, psi, phi)], 1)  # (n,5,3,3)
        C = M[..., :, 2]                                             # centres (n,5,3)
        S_c = np.concatenate([np.zeros((n, 1)), max_sin(lo[:, 0::3], hi[:, 0::3])], 1)
        WT = np.concatenate([np.zeros((n, 1)), wt], 1)
        WP = np.concatenate([np.zeros((n, 1)), wpsi], 1)
        WF = np.concatenate([np.zeros((n, 1)), wphi], 1)
        Dc = WP * S_c + WT                                           # centre motion
        Dfull = WP + WT + WF                                         # any point (bound 1)
        # S for sample points: colatitude within [t_lo - R, t_hi + R]
        S_p = np.concatenate([np.zeros((n, 1)), max_sin(lo[:, 0::3] - self.R, hi[:, 0::3] + self.R)], 1)
        P = np.einsum('nimk,pk->nipm', M, self.pts)                  # (n,5,np,3)
        Dp = WP[..., None] * S_p[..., None] + WT[..., None] + WF[..., None] * self.sinrho  # (n,5,np)
        Nn = np.einsum('nimk,ek->niem', M, self.N0)                  # (n,5,3,3)
        for i, j in self.pairs:
            d = np.arccos(np.clip((C[:, i] * C[:, j]).sum(-1), -1, 1))
            alive &= ~(d < 2 * self.r - Dc[:, i] - Dc[:, j] - EPS)
            for a, b in ((i, j), (j, i)):
                h = np.arcsin(np.clip(np.einsum('nem,npm->npe', Nn[:, a], P[:, b]), -1, 1)).min(-1)
                inside = h > Dfull[:, a:a+1] + Dp[:, b] + EPS
                alive &= ~inside.any(-1)
        return alive

    def split(self, lo, hi):
        w = hi - lo
        S = max_sin(lo[:, 0::3], hi[:, 0::3])
        score = np.empty_like(w)
        score[:, 0::3] = w[:, 0::3]
        score[:, 1::3] = w[:, 1::3] * S
        score[:, 2::3] = w[:, 2::3] * math.sin(self.R)
        k = score.argmax(1)
        idx = np.arange(len(lo))
        m = (lo[idx, k] + hi[idx, k]) / 2
        lo2, hi2 = lo.copy(), hi.copy()
        hi[idx, k] = m; lo2[idx, k] = m
        return np.concatenate([lo, lo2]), np.concatenate([hi, hi2]), score.max(1)


def run(a):
    B = BnB(math.radians(a.theta))
    ck = a.out + ".ckpt.npz"
    if os.path.exists(ck):
        z = np.load(ck); stack_lo, stack_hi = list(z["lo"]), list(z["hi"])
        st = json.load(open(a.out))
        processed, discarded, surv = st["processed"], st["discarded"], st["survivors"]
        t_prev = st["seconds"]
    else:
        lo, hi = B.initial()
        # pre-split breadth-first, then keep this shard's share
        while len(lo) < 64 * a.nshards:
            ok = B.test(lo, hi); lo, hi = lo[ok], hi[ok]
            lo, hi, _ = B.split(lo, hi)
        lo, hi = lo[a.shard::a.nshards], hi[a.shard::a.nshards]
        stack_lo, stack_hi = [lo], [hi]
        processed = discarded = 0; surv = []; t_prev = 0.0; vol = 0.0
    if os.path.exists(ck):
        vol = st.get("volume_fraction_discarded", 0.0)
    lo0, hi0 = B.initial(); W0 = (hi0 - lo0)[0]
    # volume fraction is relative to the whole (unsharded) initial box
    t0 = time.time(); last = t0; depth_hist = {}
    def save(done):
        json.dump(dict(theta_deg=a.theta, minsize=a.minsize, processed=processed,
                       discarded=discarded, volume_fraction_discarded=vol, survivors=surv[:1000], n_survivors=len(surv),
                       stack_boxes=int(sum(len(x) for x in stack_lo)),
                       seconds=t_prev + time.time() - t0, done=done,
                       proven_infeasible=bool(done and not surv)), open(a.out, "w"), indent=1)
        if stack_lo:
            np.savez(ck, lo=np.concatenate(stack_lo), hi=np.concatenate(stack_hi))
        elif os.path.exists(ck):
            os.remove(ck)
    while stack_lo:
        lo, hi = stack_lo.pop(), stack_hi.pop()
        if len(lo) > a.batch:
            stack_lo.append(lo[a.batch:]); stack_hi.append(hi[a.batch:])
            lo, hi = lo[:a.batch], hi[:a.batch]
        ok = B.test(lo, hi)
        processed += len(lo); discarded += int((~ok).sum())
        vol += float(np.prod((hi[~ok] - lo[~ok]) / W0, axis=1).sum())
        lo, hi = lo[ok], hi[ok]
        if len(lo):
            lo2, hi2, size = B.split(lo, hi)
            small = size < a.minsize
            for q in np.nonzero(small)[0]:
                surv.append(dict(lo=lo[q].tolist(), hi=hi[q].tolist()))
            keep = ~np.concatenate([small, small])
            # note: split() already halved lo/hi in place; survivors recorded at their halves
            if keep.any():
                stack_lo.append(lo2[keep]); stack_hi.append(hi2[keep])
        if len(surv) >= a.maxsurv:
            break
        if time.time() - last > 60:
            last = time.time(); save(False)
            print("%.0fs processed %d discarded %d vol %.6f stack %d surv %d" % (
                t_prev + last - t0, processed, discarded, vol,
                sum(len(x) for x in stack_lo), len(surv)), flush=True)
        if time.time() - t0 > a.hours * 3600:
            break
    save(not stack_lo)
    print("DONE" if not stack_lo else "STOPPED", "processed", processed, "survivors", len(surv), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("run")
    s.add_argument("--theta", type=float, default=98.5)
    s.add_argument("--out", default="results/n5_bnb_985.json")
    s.add_argument("--minsize", type=float, default=1e-4)
    s.add_argument("--batch", type=int, default=20000)
    s.add_argument("--maxsurv", type=int, default=200)
    s.add_argument("--hours", type=float, default=10)
    s.add_argument("--shard", type=int, default=0)
    s.add_argument("--nshards", type=int, default=1)
    a = ap.parse_args()
    run(a)
