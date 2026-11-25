# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import sys, itertools, numpy as np
from fractions import Fraction as F
import polys as P, tm
RD = int(sys.argv[1]); tau = float(sys.argv[2]); tm.RD = RD
R = 1.0 / RD
NV = 54
TMs = [tm.consTM(*c) for c in P.CONS]
def parts(T):
    p, b = T
    D0 = max(abs(c) for m, c in p.items() if len(m) == 1)
    g = lambda c: float(F(c, D0))
    h0 = sum(g(c) for m, c in p.items() if len(m) == 0); G = np.zeros(NV); H = np.zeros((NV, NV))
    for m, c in p.items():
        if len(m) == 1: G[m[0]] += g(c)
        if len(m) == 2:
            i, j = m; H[i, j] += g(c) / 2; H[j, i] += g(c) / 2
    n2 = sum(abs(g(c)) for m, c in p.items() if len(m) == 2)
    bb = float(F(b, D0)); Cc = n2 + bb * R
    return h0, G, H, bb, Cc
PT = [parts(T) for T in TMs]
ve = list(range(45))
sh = [(list(range(45 + 4 * k, 47 + 4 * k)), list(range(47 + 4 * k, 49 + 4 * k))) for k in range(3)]
vv = [([57 + 2 * k], [58 + 2 * k]) for k in range(3)]
worst = []
for bits in itertools.product([0, 1], repeat=6):
    ks = list(ve)
    for t in range(3): ks += sh[t][bits[t]]
    for t in range(3): ks += vv[t][bits[3 + t]]
    G = np.array([PT[k][1] for k in ks]); h0 = np.array([PT[k][0] for k in ks])
    U, S, Vt = np.linalg.svd(G.T); lam = Vt[-1]; lam = lam / lam.sum()
    rho = np.array([tau * lam[n] / (np.abs(PT[k][1]).sum() * R) for n, k in enumerate(ks)]); h = rho / 2
    E = sum(lam[n] * PT[k][3] * R + h[n] * PT[k][4] ** 2 * R * R for n, k in enumerate(ks))
    E1 = sum(lam[n] * PT[k][3] * R for n, k in enumerate(ks))
    M = sum(lam[n] * PT[k][2] for n, k in enumerate(ks)) + G.T @ np.diag(h) @ G - E * np.eye(NV)
    ev = np.linalg.eigvalsh(M)
    worst.append((ev[0], E, E1, lam.min()))
print(RD, tau, 'min eig', min(w[0] for w in worst), 'max E', max(w[1] for w in worst), 'E1', max(w[2] for w in worst))
