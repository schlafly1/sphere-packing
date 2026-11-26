# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Shell (localization) certificates at u = uStar = U1Z/1e24 (polys.py), mirroring N19Opt/SOS.lean.
# Each branch gets the 63-constraint entries (as in cert3) plus one shell entry
#   F_s = A_SH - K_SH * sum_j x_j^2 <= 0   (i.e. |x|^2 >= rho^2 = A_SH/K_SH).
# usage: gen_cert5.py explore   -> prints the minimal rho^2 per branch
#        gen_cert5.py A K       -> writes cert5_data.json for rho^2 = A/K
import sys, itertools, json, time
import numpy as np, mpmath as mp
from fractions import Fraction as F
import polys as P, tm
RD = tm.RD; NN = RD * RD; NVAR = 54; DIM = 55
TAU = F(9, 10); TAUS = F(4, 5)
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
def shellTM(A, K): return ({(): A, **{(j, j): -K for j in range(NVAR)}}, 0)
SC = 10 ** 920
mp.mp.dps = 160
def multipliers(ks):
    nu = []; Gs = []
    for k in ks:
        p = TMs[k][0]; D0 = max(abs(c) for m, c in p.items() if len(m) == 1); nu.append(D0)
        g = np.zeros(NVAR)
        for m, c in p.items():
            if len(m) == 1: g[m[0]] += float(F(c, D0))
        Gs.append(g)
    G = np.array(Gs)
    U, S, Vt = np.linalg.svd(G.T); lamf = Vt[-1]; lamf = lamf / lamf.sum()
    assert lamf.min() > 0
    Gm = mp.matrix(len(ks), NVAR)
    for n, k in enumerate(ks):
        for m, c in TMs[k][0].items():
            if len(m) == 1: Gm[n, m[0]] += mp.mpf(c) / nu[n]
    lam = mp.matrix([mp.mpf(v) for v in lamf])
    for it in range(3):
        r = Gm.T * lam
        corr = np.linalg.lstsq(np.array(G.T, dtype=float), np.array([float(v) for v in r]), rcond=None)[0]
        lam = lam - mp.matrix([mp.mpf(v) for v in corr])
        lam = lam / sum(lam)
    lamI = []; hI = []
    for n, k in enumerate(ks):
        p, b = TMs[k]
        n1 = asum(part(1, p))
        lk = int(mp.floor(lam[n] * SC / nu[n]))
        hk = int(F(lk) * TAU * RD / (2 * n1))
        assert 2 * hk * n1 <= RD * lk and lk >= 0 and hk >= 0
        lamI.append(lk); hI.append(hk)
    return lamI, hI
def assemble(ents):
    M = {}
    def add(i, j, c): M[(i, j)] = M.get((i, j), 0) + c
    NEtot = 0
    for (p, b), lk, hk in ents:
        l1 = part(1, p); h0 = sum(part(0, p).values())
        for m, c in p.items(): add(*zi(m), NN * lk * c)
        for m, c in l1.items(): add(*zi(m), NN * 2 * hk * h0 * c)
        for m1, c1 in l1.items():
            for m2, c2 in l1.items(): add(*zi(tuple(sorted(m1 + m2))), NN * hk * c1 * c2)
        Cc = asum(part(2, p)) + cdv(b, 1)
        NEtot += RD * lk * b + hk * Cc * Cc
    for j in range(NVAR): add(j, j, -NEtot)
    return M
def symA(M):
    A = mp.matrix(DIM, DIM)
    for (i, j), c in M.items():
        if i == j: A[i, i] = mp.mpf(c)
        else: A[i, j] = mp.mpf(c) / 2; A[j, i] = mp.mpf(c) / 2
    return A
def ldl(A):
    L = mp.matrix(DIM, DIM); D = [mp.mpf(0)] * DIM
    for j in range(DIM):
        s = A[j, j] - sum(L[j, k] ** 2 * D[k] for k in range(j))
        D[j] = s
        if j < NVAR: assert s > 0, ('pivot', j, s)
        L[j, j] = 1
        for i in range(j + 1, DIM):
            L[i, j] = (A[i, j] - sum(L[i, k] * L[j, k] * D[k] for k in range(j))) / D[j]
    return L, D
def shell_lambda(M):
    A = symA(M)
    Q = np.array([[float(A[i, j] / A[0, 0]) for j in range(NVAR)] for i in range(NVAR)])
    mu0 = np.linalg.eigvalsh(Q).min()
    assert mu0 > 0
    return int(mp.floor(mp.mpf(float(TAUS) * mu0) * A[0, 0] / NN)), mu0
def make(bits, AK=None):
    ks = branch_ks(bits)
    lamI, hI = multipliers(ks)
    base = [(TMs[k], l, h) for k, l, h in zip(ks, lamI, hI)]
    M0 = assemble(base)
    lsK, mu0 = shell_lambda(M0)       # lambda_s * K
    if AK is None:
        # Schur complement of the constant with the shell diagonal shift but A = 0
        K = 10 ** 30; ls = lsK // K
        M = assemble(base + [(shellTM(0, K), ls, 0)])
        L, D = ldl(symA(M))
        return dict(bits=bits, mu0=mu0, rho2_min=float(-D[54] / (NN * ls * K)), schur0=float(D[54] / symA(M)[0, 0]))
    A_, K = AK; ls = lsK // K
    assert ls > 0
    ents = base + [(shellTM(A_, K), ls, 0)]
    M = assemble(ents)
    L, D = ldl(symA(M))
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
    return dict(bits=bits, ks=ks, lam=lamI, h=hI, ls=ls, Lr=Lr, D=Dz, ok=ok, margin=float(F(d55 - worst, abs(d55))) if d55 else 0.0,
                schur=float(D[54] / symA(M)[0, 0]))
if __name__ == '__main__':
    which = list(itertools.product([0, 1], repeat=6))
    t = time.time()
    if sys.argv[1] == 'explore':
        if len(sys.argv) > 2: which = which[:int(sys.argv[2])]
        worst = 0
        for bits in which:
            r = make(bits); worst = max(worst, r['rho2_min'])
            print(bits, 'mu0 %.4g rho2_min %.6g schur0 %.4g' % (r['mu0'], r['rho2_min'], r['schur0']), round(time.time() - t, 1), flush=True)
        print('max rho2_min', worst)
    else:
        A_, K = int(sys.argv[1]), int(sys.argv[2])
        out = []
        for bits in which:
            r = make(bits, (A_, K)); out.append(r)
            print(bits, r['ok'], r['margin'], r['schur'], r['ls'], round(time.time() - t, 1), flush=True)
            assert r['ok']
        json.dump(dict(U1Z=P.U1Z, A=A_, K=K, cons=P.CONS, TMs=[[[[list(m), c] for m, c in sorted(T[0].items())], T[1]] for T in TMs],
                       branches=out), open('cert5_data.json', 'w'))
        print('wrote cert5_data.json')
