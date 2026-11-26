# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Step 4 structure check at ztilde: local gradient identities between the two alternatives of each disjunction.
import sys, json, itertools
sys.path.insert(0, '../cert2')
from model2 import *
import mpmath as mp
ctx.prec = 450; mp.mp.dps = 130
D = json.load(open('../cert2/data2.json')); C = Cert(D)
X = json.load(open('../cert2/xtilde.json')); x = [arb(s) for s in X['x']]
def toM(a): return mp.mpf(a.mid().str(130, radius=False))
def grad(c):
    gl, h = C.con_jet(('ve',) + tuple(c), x); g = mp.matrix(NV, 1)
    for a, ga in enumerate(gl): g[ga] = toM(h.g[a])
    return g
def span_res(target, basis):
    A = mp.matrix(NV, len(basis))
    for j, b in enumerate(basis):
        for r in range(NV): A[r, j] = b[r]
    co = mp.lu_solve(A.T * A, A.T * target); return co, mp.norm(A * co - target)
ve = [tuple(c) for c in D['ve']]
print('vv disjunctions')
for k, (a, b) in enumerate(D['disj']):
    # vertex a = (i,ai,j,e): vertex i_ai on edge e of j. Find ve constraints containing vertex 8_2-type and 7_1-type on a common edge
    va = (a[0], a[1]); vb = (b[0], b[1])
    common = [(c, c2) for c in ve for c2 in ve if (c[0], c[1]) == va and (c2[0], c2[1]) == vb and (c[2], c[3]) == (c2[2], c2[3])]
    print(k, a, b, 'common-edge ve pairs:', common)
    for c, c2 in common:
        co, res = span_res(grad(b), [grad(a), grad(c), grad(c2)])
        print('   B in span(A, C, D): coeffs', [mp.nstr(v, 6) for v in co], 'resid', mp.nstr(res, 3))
print('sh disjunctions')
for k, (alt0, alt1) in enumerate(D['sharedcons']):
    for c in alt1:
        co, res = span_res(grad(c), [grad(alt0[0]), grad(alt0[1])])
        print(k, c, 'in span(alt0): coeffs', [mp.nstr(v, 6) for v in co], 'resid', mp.nstr(res, 3))
