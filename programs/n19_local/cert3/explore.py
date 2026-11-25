# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import polys as P, numpy as np, itertools, sys, json
R = float(sys.argv[1]) if len(sys.argv) > 1 else 1.5e-4
NVAR = 54
FPs = [P.FP(*c) for c in P.CONS]
def parts(f):
    from fractions import Fraction as F
    D0 = max(abs(c) for m, c in f.items() if len(m) == 1)
    f = {m: float(F(c, D0)) for m, c in f.items()}
    h0 = f.get((), 0); G = np.zeros(NVAR); H = np.zeros((NVAR, NVAR))
    for m, c in f.items():
        if len(m) == 1: G[m[0]] += c
    nu = np.linalg.norm(G)
    for m, c in f.items():
        if len(m) == 2:
            i, j = m
            if i == j: H[i, i] += c / nu
            else: H[i, j] += c / 2 / nu; H[j, i] += c / 2 / nu
    Cb = sum(abs(c) * R ** (len(m) - 2) for m, c in f.items() if len(m) >= 2) / nu
    Kb = sum(abs(c) * R ** (len(m) - 3) for m, c in f.items() if len(m) >= 3) / nu
    return h0 / nu, G / nu, H, Cb, Kb, nu
PT = [parts(f) for f in FPs]
# constraint index sets
idx = {c: n for n, c in enumerate(P.CONS)}
ve = list(range(45))
# sh k: alpha = 2 constraints, beta = 2; vv k: 2 alternatives, from order of appearance
sh = [(list(range(45 + 4 * k, 47 + 4 * k)), list(range(47 + 4 * k, 49 + 4 * k))) for k in range(3)]
vv = [([57 + 2 * k], [58 + 2 * k]) for k in range(3)]
def branches():
    for bits in itertools.product([0, 1], repeat=6):
        ks = list(ve)
        for t in range(3): ks += sh[t][bits[t]]
        for t in range(3): ks += vv[t][bits[3 + t]]
        yield bits, ks
res = []
rho = float(sys.argv[2]) if len(sys.argv) > 2 else 1.0
for bits, ks in branches():
    G = np.array([PT[k][1] for k in ks]); h0 = np.array([PT[k][0] for k in ks])
    U, S, Vt = np.linalg.svd(G.T); lam = Vt[-1]; lam = lam / lam.sum()
    C0 = lam @ h0
    eps = float(sys.argv[3]) if len(sys.argv) > 3 else 0.5
    rk = np.array([rho * lam[n] / (np.abs(PT[k][1]).sum() * R) for n, k in enumerate(ks)])
    E = sum(lam[n] * PT[k][4] * R + rk[n] / (4 * eps) * PT[k][3] ** 2 * R * R for n, k in enumerate(ks))
    M = sum(lam[n] * PT[k][2] for n, k in enumerate(ks)) + (1 - eps) * G.T @ np.diag(rk) @ G - E * np.eye(NVAR)
    av = lam @ G + (rk * h0) @ G
    ev = np.linalg.eigvalsh(M)
    sig = min(lam[n] - rk[n] * np.abs(PT[k][1]).sum() * R for n, k in enumerate(ks))
    gap = C0 - 0.25 * av @ np.linalg.solve(M, av) if ev[0] > 0 else float('nan')
    res.append((bits, lam.min(), C0, ev[0], E, sig, gap, S[-1], S[-2]))
for r in res[:4]: print(r)
print('min lam', min(r[1] for r in res), 'min eig', min(r[3] for r in res), 'max E', max(r[4] for r in res), 'min sig', min(r[5] for r in res), 'min gap', min(r[6] for r in res), 'C0 range', min(r[2] for r in res), max(r[2] for r in res))
