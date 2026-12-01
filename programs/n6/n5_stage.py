"""
n5_stage.py - staged branch-and-bound for N = 5 (see docs/n5.md).

Stage 1 ("centers"): only the 5 centres.  Pin c0 at the north pole; ci =
(t_i, psi_i), i = 1..4, with t1 <= t2 <= t3 <= t4 (relabelling) and
psi1 in [0, 60 deg] (rotations by 120 deg / reflection fixing T0 -- valid
because T0's orientation is not constrained in stage 1 beyond what stage 2
uses; we use exactly the same normalisation as stage 2).  Disjoint incircles
=> d(ci, cj) >= 2r(theta) for all pairs.  A box is discarded iff for some
pair  d(mid_i, mid_j) < 2r - Dc_i - Dc_j - eps, where Dc = dpsi/2 * max
sin(t) + dt/2 bounds the geodesic motion of a centre over the box.

Boxes on which every centre constraint holds with margin are accepted as
survivors without further splitting; the others are split to --minsize.
Survivors are written to <out>.surv.npz (lo, hi arrays).

Stage 2 ("full"): 12 parameters (t, psi, phi) x 4, starting from the stage-1
survivors x full spin range.  Complete overlap test: for each ordered pair
(i, j)
    H_ij = max_{p in boundary(Tj)}  min_k asin(n_k^(i) . p)
(the deepest penetration of the boundary of Tj into Ti; n_k^(i) inward
edge normals of Ti), computed exactly at the box midpoint by maximising a
min of three sinusoids along each edge arc (candidates: endpoints,
stationary points, pairwise crossings).  For two congruent triangles,
interiors overlap  <=>  H_ij > 0 or H_ji > 0  (or they coincide, which the
incircle test catches).  H_ij is 1-Lipschitz under motions of either
triangle, so the box is discarded if
    H_ij(mid) > D_i + D_j + eps,  D = dpsi/2 * S + dt/2 + dphi/2 * sin R,
with S = max sin(colatitude) over [t_lo - R, t_hi + R] (bounds the motion
of any point of the triangle over the box).  This test is complete: every
infeasible point lies in a box that is eventually discarded.

Rounding: float64 throughout; all discarded-box decisions require a margin
eps = 1e-9 rad.  Each tested quantity is a short composition of
trigonometric functions and 3-vectors of norm 1 (forward error < 1e-13;
asin/acos are only applied away from +-1 where it matters: a penetration
asin(x) with x near 1 would be ~90 deg, far above any margin), so eps
dominates the float error by > 1e3.  This is a float certificate with a
justified margin, not formal directed rounding.

Monotonicity: infeasible at theta0 => infeasible for all theta >= theta0
(concentric nesting; docs/n5.md).

Usage
  python n5_stage.py centers --theta 98.5 --minsize 0.25 --out results/n5_c985.json
  python n5_stage.py full    --theta 100 --centers <stage1 out>.surv.npz --out X.json --shard k --nshards K
"""
import argparse, json, math, os, time
import numpy as np
from n5_bnb import geom, rot, max_sin

EPS = 1e-9


class Common:
    def __init__(self, theta):
        self.theta = theta
        self.R, self.r, _, _, self.N0 = geom(theta)
        self.L = math.acos(math.cos(theta) / (1 - math.cos(theta)))     # edge length
        az = np.array([0, 2 * math.pi / 3, 4 * math.pi / 3])
        R = self.R
        self.V0 = np.stack([np.sin(R) * np.cos(az), np.sin(R) * np.sin(az), np.full(3, np.cos(R))], 1)
        self.pairs = [(i, j) for i in range(5) for j in range(i + 1, 5)]


def centers_from(t, psi):
    return np.stack([np.sin(t) * np.cos(psi), np.sin(t) * np.sin(psi), np.cos(t)], -1)


class Centers(Common):
    """8 parameters: (t_i, psi_i), i = 1..4."""
    def initial(self):
        lo = np.array([2 * self.r, 0.0] * 4); hi = np.array([math.pi, 2 * math.pi] * 4)
        hi[1] = math.pi / 3
        return lo[None], hi[None]

    def test(self, lo, hi):
        n = len(lo)
        mid, w = (lo + hi) / 2, (hi - lo) / 2
        alive = np.ones(n, bool)
        for i in range(3):
            alive &= lo[:, 2*i] <= hi[:, 2*(i+1)]
        C = np.concatenate([np.tile([0, 0, 1.0], (n, 1, 1)), centers_from(mid[:, 0::2], mid[:, 1::2])], 1)
        Dc = np.concatenate([np.zeros((n, 1)), w[:, 1::2] * max_sin(lo[:, 0::2], hi[:, 0::2]) + w[:, 0::2]], 1)
        certain = np.ones(n, bool)
        for i, j in self.pairs:
            d = np.arccos(np.clip((C[:, i] * C[:, j]).sum(-1), -1, 1))
            alive &= ~(d < 2 * self.r - Dc[:, i] - Dc[:, j] - EPS)
            certain &= d > 2 * self.r + Dc[:, i] + Dc[:, j] + EPS
        self.certain = certain & alive      # whole box satisfies all centre constraints
        return alive

    def size(self, lo, hi):
        w = hi - lo
        sc = np.empty_like(w)
        sc[:, 0::2] = w[:, 0::2]; sc[:, 1::2] = w[:, 1::2] * max_sin(lo[:, 0::2], hi[:, 0::2])
        return sc


class Full(Common):
    """12 parameters: (t_i, psi_i, phi_i), i = 1..4; T0 fixed at the pole."""
    def test(self, lo, hi, return_margin=False):
        n = len(lo)
        mid, w = (lo + hi) / 2, (hi - lo) / 2
        t, psi, phi = mid[:, 0::3], mid[:, 1::3], mid[:, 2::3]
        alive = np.ones(n, bool)
        for i in range(3):
            alive &= lo[:, 3*i] <= hi[:, 3*(i+1)]
        M = np.concatenate([np.broadcast_to(np.eye(3), (n, 1, 3, 3)), rot(t, psi, phi)], 1)
        C = M[..., :, 2]
        Sc = max_sin(lo[:, 0::3], hi[:, 0::3])
        Sp = max_sin(lo[:, 0::3] - self.R, hi[:, 0::3] + self.R)
        z = np.zeros((n, 1))
        Dc = np.concatenate([z, w[:, 1::3] * Sc + w[:, 0::3]], 1)
        D = np.concatenate([z, w[:, 1::3] * Sp + w[:, 0::3] + w[:, 2::3] * math.sin(self.R)], 1)
        V = np.einsum('nimk,vk->nivm', M, self.V0)          # (n,5,3,3) vertices
        Nn = np.einsum('nimk,ek->niem', M, self.N0)         # (n,5,3,3) inward normals
        # edge frames of every triangle: start a, unit tangent u
        A = V; B = np.roll(V, -1, axis=2)
        U = B - (A * B).sum(-1, keepdims=True) * A
        U /= np.linalg.norm(U, axis=-1, keepdims=True)
        worst = np.full(n, -np.inf)
        for i, j in self.pairs:
            d = np.arccos(np.clip((C[:, i] * C[:, j]).sum(-1), -1, 1))
            alive &= ~(d < 2 * self.r - Dc[:, i] - Dc[:, j] - EPS)
            for a, b in ((i, j), (j, i)):
                al = np.einsum('nkm,nem->nek', Nn[:, a], A[:, b])   # (n,3 edges,3 k)
                be = np.einsum('nkm,nem->nek', Nn[:, a], U[:, b])
                H = self._maxmin(al, be)                            # (n,)
                pen = np.arcsin(np.clip(H, -1, 1)) - D[:, a] - D[:, b]
                worst = np.maximum(worst, pen)
                alive &= ~(pen > EPS)
        return (alive, worst) if return_margin else alive

    def _maxmin(self, al, be):
        """max over s in [0, L] of min_k (al_k cos s + be_k sin s), per edge;
        then max over the 3 edges.  al, be: (n, 3, 3)."""
        L = self.L
        cands = [np.zeros(al.shape[:2]), np.full(al.shape[:2], L)]
        for k in range(3):
            cands.append(np.arctan2(be[..., k], al[..., k]))
        for k, l in ((0, 1), (0, 2), (1, 2)):
            s0 = np.arctan2(-(al[..., k] - al[..., l]), be[..., k] - be[..., l])
            cands += [s0, s0 + math.pi]
        S = np.stack(cands, -1)                                     # (n,3,11)
        S = np.mod(S, 2 * math.pi)
        S = np.clip(S, 0, L)
        g = al[..., None, :] * np.cos(S)[..., None] + be[..., None, :] * np.sin(S)[..., None]  # (n,3,11,3)
        return g.min(-1).max(-1).max(-1)

    def size(self, lo, hi):
        w = hi - lo
        sc = np.empty_like(w)
        sc[:, 0::3] = w[:, 0::3]
        sc[:, 1::3] = w[:, 1::3] * max_sin(lo[:, 0::3], hi[:, 0::3])
        sc[:, 2::3] = w[:, 2::3] * math.sin(self.R)
        return sc


def bnb(P, lo, hi, a, tag):
    ck = a.out + ".ckpt.npz"
    W0 = None
    if os.path.exists(ck) and os.path.exists(a.out):
        z = np.load(ck); stack = [(z["lo"], z["hi"])]
        st = json.load(open(a.out))
        processed, discarded, vol, t_prev = st["processed"], st["discarded"], st["volume_discarded"], st["seconds"]
        zs = np.load(a.out + ".surv.npz"); surv_lo, surv_hi = [zs["lo"]], [zs["hi"]]
    else:
        stack = [(lo, hi)]; processed = discarded = 0; vol = 0.0; t_prev = 0.0
        surv_lo, surv_hi = [], []
    vol0 = float(np.prod(hi - lo, axis=1).sum()) if not os.path.exists(ck) else st["volume_initial"]
    t0 = time.time(); last = t0
    def save(done):
        sl = np.concatenate(surv_lo) if surv_lo else np.zeros((0, lo.shape[1]))
        sh = np.concatenate(surv_hi) if surv_hi else np.zeros((0, lo.shape[1]))
        json.dump(dict(stage=tag, theta_deg=a.theta, minsize=a.minsize, processed=processed,
                       discarded=discarded, volume_initial=vol0, volume_discarded=vol,
                       n_survivors=len(sl), volume_survivors=float(np.prod(sh - sl, axis=1).sum()),
                       pending=int(sum(len(x[0]) for x in stack)),
                       seconds=t_prev + time.time() - t0, done=done,
                       proven_infeasible=bool(done and len(sl) == 0)), open(a.out, "w"))
        np.savez(a.out + ".surv.npz", lo=sl, hi=sh)
        if stack:
            np.savez(ck, lo=np.concatenate([x[0] for x in stack]), hi=np.concatenate([x[1] for x in stack]))
        elif os.path.exists(ck):
            os.remove(ck)
    while stack:
        lo, hi = stack.pop()
        if len(lo) > a.batch:
            stack.append((lo[a.batch:], hi[a.batch:])); lo, hi = lo[:a.batch], hi[:a.batch]
        ok = P.test(lo, hi)
        processed += len(lo); discarded += int((~ok).sum())
        vol += float(np.prod(hi[~ok] - lo[~ok], axis=1).sum())
        lo, hi = lo[ok], hi[ok]
        if len(lo):
            sc = P.size(lo, hi); big = sc.max(1)
            small = big < a.minsize
            if getattr(P, "certain", None) is not None:
                small |= P.certain[ok]
            surv_lo.append(lo[small]); surv_hi.append(hi[small])
            lo, hi, sc = lo[~small], hi[~small], sc[~small]
            if len(lo):
                k = sc.argmax(1); idx = np.arange(len(lo)); m = (lo[idx, k] + hi[idx, k]) / 2
                lo2, hi2 = lo.copy(), hi.copy(); hi[idx, k] = m; lo2[idx, k] = m
                stack.append((np.concatenate([lo, lo2]), np.concatenate([hi, hi2])))
        if sum(len(x) for x in surv_lo) > a.maxsurv:
            break
        if time.time() - last > 60:
            last = time.time(); save(False)
            print("%.0fs processed %d vol %.6f/%.6f pending %d surv %d" % (
                t_prev + last - t0, processed, vol, vol0, sum(len(x[0]) for x in stack),
                sum(len(x) for x in surv_lo)), flush=True)
        if time.time() - t0 > a.hours * 3600:
            break
    save(not stack)
    print("DONE" if not stack else "STOPPED", processed, flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["centers", "full"])
    ap.add_argument("--theta", type=float, default=98.5)
    ap.add_argument("--out", required=True)
    ap.add_argument("--centers", help="stage-1 result json (for full)")
    ap.add_argument("--minsize", type=float, default=None)
    ap.add_argument("--batch", type=int, default=20000)
    ap.add_argument("--maxsurv", type=int, default=10**7)
    ap.add_argument("--hours", type=float, default=10)
    ap.add_argument("--shard", type=int, default=0)
    ap.add_argument("--nshards", type=int, default=1)
    a = ap.parse_args()
    th = math.radians(a.theta)
    if a.cmd == "centers":
        a.minsize = a.minsize or math.radians(0.5)
        P = Centers(th); lo, hi = P.initial()
        bnb(P, lo, hi, a, "centers")
    else:
        a.minsize = a.minsize or 1e-5
        P = Full(th)
        if a.centers:
            c = np.load(a.centers)            # stage-1 <out>.surv.npz
            cl, ch = c["lo"], c["hi"]
        else:                                 # whole normalised domain
            cl, ch = Centers(th).initial()
        n = len(cl)
        lo = np.zeros((n, 12)); hi = np.zeros((n, 12))
        for i in range(4):
            lo[:, 3*i:3*i+2] = cl[:, 2*i:2*i+2]; hi[:, 3*i:3*i+2] = ch[:, 2*i:2*i+2]
            hi[:, 3*i+2] = 2 * math.pi / 3
        while len(lo) < 64 * a.nshards:          # breadth-first pre-split for sharding
            ok = P.test(lo, hi); lo, hi = lo[ok], hi[ok]
            sc = P.size(lo, hi); k = sc.argmax(1); idx = np.arange(len(lo))
            m = (lo[idx, k] + hi[idx, k]) / 2
            lo2, hi2 = lo.copy(), hi.copy(); hi[idx, k] = m; lo2[idx, k] = m
            lo, hi = np.concatenate([lo, lo2]), np.concatenate([hi, hi2])
        lo, hi = lo[a.shard::a.nshards], hi[a.shard::a.nshards]
        bnb(P, lo, hi, a, "full")


if __name__ == "__main__":
    main()
