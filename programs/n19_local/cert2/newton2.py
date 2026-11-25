# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""High-precision Newton on the branch-(0,0,0) KKT system; writes xtilde.json (decimal strings)."""
import json, time, numpy as np
from model2 import *
ctx.prec = 450
D = json.load(open('data2.json')); C = Cert(D); cons = C.cons(((0, 0, 0), (0, 0, 0))); nc = len(cons)
x = [ZERO] * NV; x[0] = fq(D['u0'])
lam = [ZERO] * nc
F, Js, J = C.kkt(cons, x, lam)
Jf = np.array([[float(J[NV + k, g].mid()) for g in range(NV)] for k in range(nc)])
g0 = np.zeros(NV); g0[0] = 1
l0 = np.linalg.lstsq(Jf.T, g0, rcond=None)[0]; print('float lam min', l0.min(), 'resid', np.linalg.norm(Jf.T @ l0 - g0))
lam = [fq(v) for v in l0]
t0 = time.time()
for it in range(12):
    F, Js, J = C.kkt(cons, x, lam)
    res = max(abs(f.mid()) for f in F); print(it, 'max|F| =', arb(res).str(5), '%.1fs' % (time.time() - t0), flush=True)
    if res < arb('1e-120'): break
    Jm = arb_mat([[J[r, c].mid() for c in range(J.ncols())] for r in range(J.nrows())])
    dz = Jm.solve(arb_mat([[-f.mid()] for f in F]))
    x = [(x[k] + dz[k, 0]).mid() for k in range(NV)]; lam = [(lam[k] + dz[NV + k, 0]).mid() for k in range(nc)]
json.dump(dict(x=[v.str(130, radius=False) for v in x], lam=[v.str(130, radius=False) for v in lam]), open('xtilde.json', 'w'))
ce = (3 * x[0] ** 2 + 2 * x[0]) / (3 * x[0] ** 2 + 2 * x[0] + 1); th = (ce / (1 + ce)).acos() * 180 / arb.pi()
print('theta (approx, from Newton point) =', th.str(70))
print('lambda min', min(l.mid() for l in lam).str(10))
