"""
n5_pair.py - pair table + table-pruned 12-D branch-and-bound for N = 5.

Relative pose.  For triangles A, B with poses M_A, M_B (rotations taking the
canonical triangle -- centre at the north pole, vertex 0 at azimuth 0 -- to
the triangle), G = M_A^T M_B = Rz(beta) Ry(d) Rz(sigma) (ZYZ Euler angles):
d = centre distance, beta = bearing of B's centre in A's frame, sigma = B's
spin.  Overlap depends only on G, and is invariant under beta -> beta + 120
deg (A's 3-fold symmetry) and sigma -> sigma + 120 deg (B's).  For d < 2r the
incircles overlap (forbidden); for d > 2R the circumcircles are disjoint.

Table.  Uniform grid on d in [2r, 2R], beta, sigma in [0, 120 deg), step h.
A cell is FORBIDDEN if every pose in it overlaps: certified by the exact
penetration depth P(G) = max(H_AB, H_BA) at the cell centre exceeding the
motion bound of B over the cell (A fixed):  D = hb/2 * S + hd/2 + hs/2 * sin R
(S = max sin of point colatitudes over the cell), plus eps = 1e-9.  Cells
that fail are refined (2x2x2, `--levels` times); a cell is forbidden if all
its sub-cells are.  A 3-D prefix sum of the non-forbidden indicator answers
"is this (d, beta, sigma) box entirely forbidden?" in O(1).

B&B.  Same 12-parameter normalisation as n5_stage.py.  For a box, each
triangle's rotation varies by at most omega_i = w_psi + w_t + w_phi (half
widths; triangle inequality in SO(3)).  So G_ij varies by a rotation of angle
<= omega = omega_i + omega_j, giving
   d in [d_m - omega, d_m + omega],
   beta, sigma in [x_m - 2 omega / s, x_m + 2 omega / s],  s = min sin d on the d-range
(ZYZ rates: |beta'|, |sigma'| <= |w| (1 + |cos d|) / sin d <= 2 |w| / sin d).
The box is discarded if for some pair the enclosure is entirely forbidden
(or d_hi < 2r), or if n5_stage.Full.test discards it.

Rounding: float64, eps = 1e-9 rad margins (see n5_stage.py) -- a float
certificate, not directed rounding.

Usage
  python n5_pair.py table --theta 104 --h 0.25 --levels 2 --out C:/sd/grok/pt104.npz
  python n5_pair.py bnb   --theta 104 --table C:/sd/grok/pt104.npz --out X.json --shard 0 --nshards 8
"""
import argparse, json, math, os, time
import numpy as np
from n5_bnb import rot, max_sin
from n5_stage import Full, Centers, EPS

T120 = 2 * math.pi / 3


def penetration(F, d, beta, sigma):
    """max(H_AB, H_BA) for A canonical, B = Rz(beta)Ry(d)Rz(sigma). Vectorised."""
    n = len(d)
    MB = rot(d, beta, sigma)
    MA = np.broadcast_to(np.eye(3), (n, 3, 3))
    out = np.full(n, -np.inf)
    V = [np.einsum('nmk,vk->nvm', M, F.V0) for M in (MA, MB)]
    N = [np.einsum('nmk,ek->nem', M, F.N0) for M in (MA, MB)]
    for a, b in ((0, 1), (1, 0)):
        A = V[b]; B = np.roll(A, -1, axis=1)
        U = B - (A * B).sum(-1, keepdims=True) * A
        U /= np.linalg.norm(U, axis=-1, keepdims=True)
        al = np.einsum('nkm,nem->nek', N[a], A); be = np.einsum('nkm,nem->nek', N[a], U)
        out = np.maximum(out, np.arcsin(np.clip(F._maxmin(al, be), -1, 1)))
    return out


def cell_forbidden(F, d, b, s, hd, hb, hs, levels):
    """Certify cells (centres d, b, s; full widths hd, hb, hs) forbidden."""
    S = max_sin(d - hd / 2 - F.R, d + hd / 2 + F.R)
    D = hb / 2 * S + hd / 2 + hs / 2 * math.sin(F.R)
    pen = penetration(F, d, b, s)
    forb = pen > D + EPS
    if levels > 0:
        cand = np.nonzero(~forb & (pen > -D))[0]        # mixed: refine
        if len(cand):
            sub = np.ones(len(cand), bool)
            for od in (-0.25, 0.25):
                for ob in (-0.25, 0.25):
                    for os_ in (-0.25, 0.25):
                        sub &= cell_forbidden(F, d[cand] + od * hd, b[cand] + ob * hb, s[cand] + os_ * hs,
                                              hd / 2, hb / 2, hs / 2, levels - 1)
            forb[cand] = sub
    return forb


def build_table(theta, h, levels, out):
    F = Full(theta)
    dmin, dmax = 2 * F.r, 2 * F.R
    nd = int(math.ceil((dmax - dmin) / h)); nb = int(round(T120 / h))
    hb = T120 / nb
    t0 = time.time()
    forb = np.zeros((nd, nb, nb), bool)
    bb, ss = np.meshgrid((np.arange(nb) + 0.5) * hb, (np.arange(nb) + 0.5) * hb, indexing='ij')
    bb, ss = bb.ravel(), ss.ravel()
    for i in range(nd):
        d = np.full(len(bb), dmin + (i + 0.5) * h)
        f = np.zeros(len(bb), bool)
        for c in range(0, len(bb), 50000):
            f[c:c+50000] = cell_forbidden(F, d[c:c+50000], bb[c:c+50000], ss[c:c+50000], h, hb, hb, levels)
        forb[i] = f.reshape(nb, nb)
    nf = (~forb).astype(np.int32)
    P = np.zeros((nd + 1, nb + 1, nb + 1), np.int32)
    P[1:, 1:, 1:] = nf.cumsum(0).cumsum(1).cumsum(2)
    np.savez_compressed(out, P=P, dmin=dmin, h=h, hb=hb, nd=nd, nb=nb, theta=theta)
    # classify a sample for the mixed fraction (cells neither certified forbidden nor free)
    stats = dict(theta_deg=math.degrees(theta), h_deg=math.degrees(h), levels=levels,
                 shape=[nd, nb, nb], cells=int(forb.size), forbidden_fraction=float(forb.mean()),
                 seconds=time.time() - t0)
    json.dump(stats, open(out + ".json", "w"), indent=1)
    print(stats, flush=True)
    return stats


class Table:
    def __init__(self, path):
        z = np.load(path)
        self.P = z["P"]; self.dmin = float(z["dmin"]); self.h = float(z["h"]); self.hb = float(z["hb"])
        self.nd = int(z["nd"]); self.nb = int(z["nb"])

    def _count(self, i0, i1, j0, j1, k0, k1):
        P = self.P
        return (P[i1, j1, k1] - P[i0, j1, k1] - P[i1, j0, k1] - P[i1, j1, k0]
                + P[i0, j0, k1] + P[i0, j1, k0] + P[i1, j0, k0] - P[i0, j0, k0])

    def forbidden(self, dlo, dhi, blo, bhi, slo, shi):
        """True where the whole box is certainly forbidden. Vectorised."""
        n = len(dlo)
        res = np.zeros(n, bool)
        ok = (dhi < self.dmin)                     # entirely below 2r: incircles overlap
        res |= ok
        dmax = self.dmin + self.nd * self.h
        cand = ~res & (dhi < dmax) & (bhi - blo < T120) & (shi - slo < T120)
        i0 = np.clip(np.floor((dlo - self.dmin) / self.h), 0, self.nd).astype(int)
        i1 = np.clip(np.floor((dhi - self.dmin) / self.h) + 1, 0, self.nd).astype(int)
        good = cand.copy()
        def ranges(lo, hi):
            lo2 = np.mod(lo, T120); hi2 = lo2 + (hi - lo)
            j0 = np.floor(lo2 / self.hb).astype(int); j1 = np.floor(hi2 / self.hb).astype(int) + 1
            # split wrap-around into [j0, min(j1, nb)) and [0, j1 - nb)
            j0 = np.clip(j0, 0, self.nb); j1 = np.clip(j1, 0, 2 * self.nb)
            return [(j0, np.minimum(j1, self.nb)), (np.zeros_like(j0), np.clip(j1 - self.nb, 0, self.nb))]
        RB, RS = ranges(blo, bhi), ranges(slo, shi)
        for (jb0, jb1) in RB:
            for (ks0, ks1) in RS:
                c = self._count(i0, i1, np.minimum(jb0, jb1), jb1, np.minimum(ks0, ks1), ks1)
                good &= (c == 0)
        return res | good


class PairBnB(Full):
    def __init__(self, theta, table):
        super().__init__(theta); self.T = table

    def test(self, lo, hi, return_margin=False):
        alive = super().test(lo, hi)
        n = len(lo)
        mid, w = (lo + hi) / 2, (hi - lo) / 2
        M = np.concatenate([np.broadcast_to(np.eye(3), (n, 1, 3, 3)),
                            rot(mid[:, 0::3], mid[:, 1::3], mid[:, 2::3])], 1)
        om = np.concatenate([np.zeros((n, 1)), w[:, 0::3] + w[:, 1::3] + w[:, 2::3]], 1)
        for i, j in self.pairs:
            idx = np.nonzero(alive)[0]
            if not len(idx): break
            G = np.einsum('nki,nkj->nij', M[idx, i], M[idx, j])
            d = np.arccos(np.clip(G[:, 2, 2], -1, 1))
            b = np.arctan2(G[:, 1, 2], G[:, 0, 2])
            s = np.arctan2(G[:, 2, 1], -G[:, 2, 0])
            o = om[idx, i] + om[idx, j]
            dlo, dhi = d - o, d + o
            smin = np.minimum(np.sin(np.clip(dlo, 0, math.pi)), np.sin(np.clip(dhi, 0, math.pi)))
            smin = np.where((dlo > 0) & (dhi < math.pi), smin, 0)
            e = np.where(smin > 1e-6, 2 * o / np.maximum(smin, 1e-6), 10.0) + EPS
            forb = self.T.forbidden(dlo - EPS, dhi + EPS, b - e, b + e, s - e, s + e)
            alive[idx[forb]] = False
        return alive

    def size(self, lo, hi):
        return hi - lo          # omega is a plain sum of half-widths


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["table", "bnb"])
    ap.add_argument("--theta", type=float, default=104)
    ap.add_argument("--h", type=float, default=0.25, help="table step (deg)")
    ap.add_argument("--levels", type=int, default=2)
    ap.add_argument("--table")
    ap.add_argument("--out", required=True)
    ap.add_argument("--minsize", type=float, default=1e-5)
    ap.add_argument("--batch", type=int, default=20000)
    ap.add_argument("--maxsurv", type=int, default=200)
    ap.add_argument("--hours", type=float, default=10)
    ap.add_argument("--shard", type=int, default=0)
    ap.add_argument("--nshards", type=int, default=1)
    a = ap.parse_args()
    th = math.radians(a.theta)
    if a.cmd == "table":
        build_table(th, math.radians(a.h), a.levels, a.out)
        return
    from n5_stage import bnb
    P = PairBnB(th, Table(a.table))
    cl, ch = Centers(th).initial()
    lo = np.zeros((1, 12)); hi = np.zeros((1, 12))
    for i in range(4):
        lo[:, 3*i:3*i+2] = cl[:, 2*i:2*i+2]; hi[:, 3*i:3*i+2] = ch[:, 2*i:2*i+2]; hi[:, 3*i+2] = T120
    while len(lo) < 64 * a.nshards:
        ok = P.test(lo, hi); lo, hi = lo[ok], hi[ok]
        if not len(lo): break
        sc = P.size(lo, hi); k = sc.argmax(1); idx = np.arange(len(lo))
        m = (lo[idx, k] + hi[idx, k]) / 2
        lo2, hi2 = lo.copy(), hi.copy(); hi[idx, k] = m; lo2[idx, k] = m
        lo, hi = np.concatenate([lo, lo2]), np.concatenate([hi, hi2])
    lo, hi = lo[a.shard::a.nshards], hi[a.shard::a.nshards]
    bnb(P, lo, hi, a, "pair")


if __name__ == "__main__":
    main()
