# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Exact branch certificates mirroring N19Opt/SOS.lean.  Writes cert3_data.json.
import sys, itertools, json, time
import numpy as np, mpmath as mp
from fractions import Fraction as F
import polys as P, tm
RD = tm.RD; NN = RD * RD; NVAR = 54; DIM = 55
TAU = F(9, 10)
TMs = [tm.consTM(*c) for c in P.CONS]
def part(d, p): return {m: c for m, c in p.items() if len(m) == d}
def asum(p): return sum(abs(c) for c in p.values())
def cdv(a, k): return tm.cdv(a, k)
ve = list(range(45))
sh = [(list(range(45 + 4 * k, 47 + 4 * k)), list(range(47 + 4 * k, 49 + 4 * k))) for k in range(3)]
vv = [([57 + 2 * k], [58 + 2 * k]) for k in range(3)]
def branch_ks(bits):
    ks = list(ve)
    for t in range(3): ks += sh[t][bits[t]]
    for t in range(3): ks += vv[t][bits[3 + t]]
    return ks
def zi(m):
    if len(m) == 0: return (54, 54)
    if len(m) == 1: return (m[0], 54)
    return (min(m), max(m))
SC = 10 ** 920
mp.mp.dps = 160
def make(bits):
    ks = branch_ks(bits)
    # float analysis for the multiplier direction
    nu = []; Gs = []; h0s = []
    for k in ks:
        p = TMs[k][0]; D0 = max(abs(c) for m, c in p.items() if len(m) == 1); nu.append(D0)
        g = np.zeros(NVAR)
        for m, c in p.items():
            if len(m) == 1: g[m[0]] += float(F(c, D0))
        Gs.append(g)
    G = np.array(Gs)
    U, S, Vt = np.linalg.svd(G.T); lamf = Vt[-1]; lamf = lamf / lamf.sum()
    assert lamf.min() > 0
    # refine the null vector in high precision
    Gm = mp.matrix([[mp.mpf(F(c, 1).numerator) / nu[n] if False else 0 for c in range(NVAR)] for n in range(len(ks))])
    for n, k in enumerate(ks):
        for m, c in TMs[k][0].items():
            if len(m) == 1: Gm[n, m[0]] += mp.mpf(c) / nu[n]
    # solve G^T lam = 0 with lam fixed in one coordinate: least squares on 53 of the equations
    lam = mp.matrix([mp.mpf(v) for v in lamf])
    for it in range(3):
        r = Gm.T * lam
        # Newton-like correction via SVD pseudo-inverse in float on the residual
        corr = np.linalg.lstsq(np.array(G.T, dtype=float), np.array([float(v) for v in r]), rcond=None)[0]
        lam = lam - mp.matrix([mp.mpf(v) for v in corr])
        lam = lam / sum(lam)
    lamI = []; hI = []
    for n, k in enumerate(ks):
        p, b = TMs[k]
        n1 = asum(part(1, p))
        lk = int(mp.floor(lam[n] * SC / nu[n]))
        # sigma condition 2 h n1 <= RD lam  with h = tau*lam*RD/(2 n1)
        hk = int(F(lk) * TAU * RD / (2 * n1))
        assert 2 * hk * n1 <= RD * lk and lk >= 0 and hk >= 0
        lamI.append(lk); hI.append(hk)
    # assemble M exactly
    M = {}
    def add(i, j, c): M[(i, j)] = M.get((i, j), 0) + c
    NEtot = 0
    for n, k in enumerate(ks):
        p, b = TMs[k]; lk, hk = lamI[n], hI[n]
        l1 = part(1, p); h0 = sum(part(0, p).values())
        for m, c in p.items(): add(*zi(m), NN * lk * c)
        for m, c in l1.items(): add(*zi(m), NN * 2 * hk * h0 * c)
        for m1, c1 in l1.items():
            for m2, c2 in l1.items(): add(*zi(tuple(sorted(m1 + m2))), NN * hk * c1 * c2)
        Cc = asum(part(2, p)) + cdv(b, 1)
        NEtot += RD * lk * b + hk * Cc * Cc
    for j in range(NVAR): add(j, j, -NEtot)
    # symmetric A (with A_ij = M_ij/2 off the diagonal), LDL^T in mp, constant index 54 last
    A = mp.matrix(DIM, DIM)
    for (i, j), c in M.items():
        if i == j: A[i, i] = mp.mpf(c)
        else: A[i, j] = mp.mpf(c) / 2; A[j, i] = mp.mpf(c) / 2
    L = mp.matrix(DIM, DIM); D = [mp.mpf(0)] * DIM
    for j in range(DIM):
        s = A[j, j] - sum(L[j, k] ** 2 * D[k] for k in range(j))
        D[j] = s
        if j < NVAR: assert s > 0, ('pivot', j, s)
        L[j, j] = 1
        for i in range(j + 1, DIM):
            L[i, j] = (A[i, j] - sum(L[i, k] * L[j, k] * D[k] for k in range(j))) / D[j]
    SL = 10 ** 70
    Lr = [[int(mp.nint(L[i, k] * SL)) for k in range(min(i + 1, NVAR))] for i in range(DIM)]
    Dz = [int(mp.floor(D[k] / SL ** 2)) for k in range(NVAR)]
    assert all(d >= 0 for d in Dz)
    def dot3(a, b, d): return sum(x * y * z for x, y, z in zip(a, b, d))
    worst = 0; d55 = None
    for i in range(DIM):
        for j in range(i, DIM):
            dl = M.get((i, j), 0) - (1 if i == j else 2) * dot3(Lr[i], Lr[j], Dz)
            if (i, j) == (54, 54): d55 = dl
            else: worst += abs(dl)
    ok = d55 > worst
    return dict(bits=bits, ks=ks, lam=lamI, h=hI, Lr=Lr, D=Dz, ok=ok, margin=float(F(d55 - worst, abs(d55))), schur=float(D[54] / A[0, 0]))
if __name__ == '__main__':
    out = []
    t = time.time()
    which = list(itertools.product([0, 1], repeat=6))
    if len(sys.argv) > 1: which = which[:int(sys.argv[1])]
    for bits in which:
        r = make(bits); out.append(r)
        print(bits, r['ok'], r['margin'], r['schur'], round(time.time() - t, 1), flush=True)
    json.dump(dict(cons=P.CONS, TMs=[[[[list(m), c] for m, c in sorted(T[0].items())], T[1]] for T in TMs], branches=out), open('cert3_data.json', 'w'))
