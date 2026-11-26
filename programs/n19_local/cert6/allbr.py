# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Check numerically that the branch-(0..0) KKT point ztilde (130 digits) is a KKT point of every branch.
import sys, json, itertools
sys.path.insert(0, '../cert2')
from model2 import *
import mpmath as mp
ctx.prec = 450; mp.mp.dps = 130
D = json.load(open('../cert2/data2.json')); C = Cert(D)
X = json.load(open('../cert2/xtilde.json'))
x = [arb(s) for s in X['x']]
def toM(a): return mp.mpf(a.mid().str(130, radius=False))
allc = [('ve',) + tuple(c) for c in D['ve']] + [('ve',) + tuple(c) for k in range(3) for b in range(2) for c in D['sharedcons'][k][b]] + [('ve',) + tuple(D['disj'][k][b]) for k in range(3) for b in range(2)]
J = C.jets(allc, x)
print('n constraints', len(allc), 'max |h| =', mp.nstr(max(abs(toM(h.v)) for gl, h in J), 5))
grads = []
for gl, h in J:
    g = [mp.mpf(0)] * NV
    for a, ga in enumerate(gl): g[ga] = toM(h.g[a])
    grads.append(g)
idx = {c: n for n, c in enumerate(allc)}
worst = 0; lmin = 1
for vb in itertools.product([0, 1], repeat=3):
    for sb in itertools.product([0, 1], repeat=3):
        cs = C.cons((vb, sb)); ks = [idx[c] for c in cs]
        A = mp.matrix([[grads[k][r] for k in ks] for r in range(NV)])   # 55 x 54
        e = mp.matrix([1] + [0] * (NV - 1))
        lam = mp.lu_solve(A.T * A, A.T * e)
        res = mp.norm(A * lam - e)
        worst = max(worst, res); lmin = min(lmin, min(lam))
        print(vb, sb, 'resid', mp.nstr(res, 3), 'lam min', mp.nstr(min(lam), 4), flush=True)
print('WORST resid', mp.nstr(worst, 3), 'min lam', mp.nstr(lmin, 4))
