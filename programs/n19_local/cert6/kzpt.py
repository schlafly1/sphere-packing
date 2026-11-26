# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import json, itertools, sys, pickle
import flint; from flint import arb, ctx
import mpmath as mp
import kz
ctx.prec = 480; mp.mp.dps = 135
X = json.load(open('../cert2/xtilde.json'))
z = [mp.mpf(s) for s in X['x']]
def locx(c, P):
    return [P[g] if g is not None else mp.mpf(0) for g in kz.locmap(c)]
vals = []; grads = []; hess = []
for c in kz.CONS:
    e = kz.consEx(*c)
    v, g, H = kz.fjet(7, locx(c, z), e, mp.mpf(1), mp.mpf(0))
    vals.append(v); G = [mp.mpf(0)]*55
    for t, gi in enumerate(kz.locmap(c)):
        if gi is not None: G[gi] += g[t]
    grads.append(G); hess.append(H)
print('max |g|', mp.nstr(max(abs(v) for v in vals), 5))
def branches():
    for bits in itertools.product([0, 1], repeat=6):
        ks = list(kz.VE)
        for (name, pair), b in zip(kz.DISJ, bits): ks += pair[b]
        yield bits, ks
out = {}
worst = 0; lmin = 1
for bits, ks in branches():
    A = mp.matrix([[grads[k][r] for k in ks] for r in range(55)])
    e = mp.matrix([-1] + [0]*54)
    lam = mp.lu_solve(A.T*A, A.T*e)
    res = mp.norm(A*lam - e); worst = max(worst, res); lmin = min(lmin, min(lam))
    out[bits] = (ks, [lam[i] for i in range(len(ks))])
print('worst resid', mp.nstr(worst, 3), 'lam min', mp.nstr(lmin, 4))
pickle.dump({'z': z, 'vals': vals, 'grads': grads, 'hess': hess, 'br': out}, open('kzpt.pkl', 'wb'))
