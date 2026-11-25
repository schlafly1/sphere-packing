# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Float preparation: contact lists (from exact2.Hybrid), exact rational base rotations, starting point."""
import sys, json, numpy as np
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'analysis'))
from scipy.spatial.transform import Rotation
from geom import load
from pack import T0, quat2mat
from exact2 import Hybrid
th, qs = load(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'analysis', 'user_polished.json'))
H = Hybrid(th, qs)
c = np.cos(th); ce = c / (1 - c)
# 3u^2+2u+1 = 1/(1-ce)
A = 3; Bq = 2; Cq = 1 - 1 / (1 - ce); u0 = (-Bq + np.sqrt(Bq * Bq - 4 * A * Cq)) / (2 * A)
V = np.eye(3) + u0 * np.ones((3, 3)); V /= np.linalg.norm(V, axis=0)   # columns e_k+u(1,1,1), normalized
S = V @ np.linalg.inv(T0(th)); print('S orthogonality err', np.abs(S @ S.T - np.eye(3)).max(), 'det', np.linalg.det(S))
quats = []
for q in qs:
    Rb = quat2mat(q) @ S.T
    x, y, z, w = Rotation.from_matrix(Rb).as_quat(); qq = np.array([w, x, y, z])
    quats.append([int(round(v * 10**15)) for v in qq])
sh = []
for (i, ai, j, bj, n0, u1, u2) in H.shared:
    sh.append(dict(i=int(i), ai=[int(a) for a in ai], j=int(j), bj=[int(b) for b in bj], n0=n0.tolist(), u1=u1.tolist(), u2=u2.tolist()))
ve = [[int(i), int(a), int(j), int(e), int(sg)] for (i, a, j, e, sg) in H.ve]
disj = [[[int(i), int(a), int(j), int(e), int(sg)] for (i, a, j, e, sg) in o] for o in H.disj]
# non-active pairs and their strict separating normals (LP max margin)
from scipy.optimize import linprog
Ts = H.M.Ts; act = set(tuple(sorted((c[1], c[3]))) for c in H.M.C); nonact = []
for i in range(19):
    for j in range(i + 1, 19):
        if (i, j) in act: continue
        Aub = np.vstack([np.c_[-Ts[i].T, np.ones(3)], np.c_[Ts[j].T, np.ones(3)]])
        r = linprog([0, 0, 0, -1], A_ub=Aub, b_ub=np.zeros(6), bounds=[(-1, 1)] * 3 + [(None, 1)], method='highs')
        nonact.append(dict(i=i, j=j, n=r.x[:3].tolist(), margin=float(r.x[3])))
print('non-active pairs', len(nonact), 'min LP margin', min(p['margin'] for p in nonact))
json.dump(dict(u0=float(u0), theta0=float(th), quats=quats, shared=sh, ve=ve, disj=disj, nonactive=nonact,
               active_pairs=sorted([list(p) for p in act])), open('data.json', 'w'), indent=0)
print('ve', len(ve), 'shared', len(sh), 'disj', len(disj), 'u0', u0)
