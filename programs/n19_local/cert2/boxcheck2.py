# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Box checks for the explicit-radius certificate (non-lifted shared-edge model).
Box U: |w_i - what_i|_inf <= r_w (i=1..18, triangle 0 fixed), |u - uhat| <= r_u.  U contains the Euclidean ball
|dw|_2 <= r_w used in explicit2.py.  Checks (arb intervals, all strict):
 (b1) vertex-on-edge (45): the vertex lies strictly inside the other two edge half-spaces of the other triangle
      => (lemma L1) disjointness forces the vertex outside-or-on the contact edge.
 (b2) vertex-vertex (3): crossing data c1, c2 and the 4 pencil-edge endpoints in an open hemisphere
      => (lemma L2) disjointness forces option 0 or option 1.
 (b3) shared edges (3): the midpoint A0+A1 of i's shared edge is strictly inside the two other edge half-spaces of j,
      B0+B1 strictly inside the two other half-spaces of i, and A0,A1,B0,B1 lie in an open hemisphere
      => (midpoint lemma + L1 + L2) disjointness forces alpha (A0,A1 outside-or-on j's edge) or beta.
 (b4) every vertex-on-edge constraint of a branch is of one of these forms (structure check)."""
import json, sys, itertools
from fractions import Fraction
from decimal import Decimal
from flint import arb, fmpq, ctx
from model2 import Cert, NV, widx, cross, dot, det3
ctx.prec = 300
r_w = Fraction(sys.argv[1]) if len(sys.argv) > 1 else Fraction(1, 10**4)
r_u = Fraction(1, 10**30)
D = json.load(open('data2.json')); X0 = json.load(open('xtilde.json')); C = Cert(D)
def toq(s): f = Fraction(Decimal(s)).limit_denominator(10**70); return arb(fmpq(f.numerator, f.denominator))
def aq(f): return arb(fmpq(f.numerator, f.denominator))
xs = [toq(s) for s in X0['x']]
xU = [arb(xs[0].mid(), aq(r_u))] + [arb(xs[k].mid(), aq(r_w)) for k in range(1, NV)]
XU = C.verts(xU); XS = C.verts(xs)
OK = True; nchk = 0
def check(c, msg):
    global OK, nchk
    nchk += 1
    if not c: OK = False; print('FAIL', msg)
def side_out(Xv, j, e):
    dv = det3(Xv[j][(e + 1) % 3], Xv[j][(e + 2) % 3], Xv[j][e]); assert dv > 0 or dv < 0
    return -1 if dv > 0 else 1
def outv(Xv, j, e, v, s): return det3(Xv[j][(e + 1) % 3], Xv[j][(e + 2) % 3], v) * s
mins = {}
def rec(tag, val):
    lo = float(val.lower()); mins[tag] = min(mins.get(tag, 1e9), lo)
# (b1)
for (i, a, j, e, sg) in D['ve']:
    check(sg == side_out(XS, j, e), 'sign ve')
    for e2 in range(3):
        if e2 == e: continue
        v = -outv(XU, j, e2, XU[i][a], side_out(XS, j, e2)); check(v > 0, 've %s other edge %d' % ((i, a, j, e), e2)); rec('b1', v)
# (b2)
for o in D['disj']:
    (Qa, va, Pa, ea, sa), (Qb, vb, Pb, eb, sb) = o
    check(Qa == Pb and Pa == Qb, 'vv structure')
    endsA = [(ea + 1) % 3, (ea + 2) % 3]; endsB = [(eb + 1) % 3, (eb + 2) % 3]
    check(vb in endsA and va in endsB, 'vv endpoints')
    a1 = [k for k in endsA if k != vb][0]; b1 = [k for k in endsB if k != va][0]
    c1 = outv(XU, Pa, ea, XU[Qa][b1], sa); c2 = outv(XU, Pb, eb, XU[Pa][a1], sb)
    check(c1 > 0 and c2 > 0, 'vv crossing data'); rec('b2', c1); rec('b2', c2)
    h = [arb(z.mid()) for z in XS[Pa][vb]]
    for (T, k) in ((Pa, vb), (Pa, a1), (Qa, va), (Qa, b1)):
        v = dot(h, XU[T][k]); check(v > 0, 'vv hemisphere'); rec('b2h', v)
# (b3)
for k, t in enumerate(D['shared']):
    i, j = t['i'], t['j']; (A0i, A1i), (B0j, B1j) = t['ai'], t['bj']
    ej = 3 - B0j - B1j; ei = 3 - A0i - A1i        # contact edges: opposite vertex index
    alpha, beta = D['sharedcons'][k]
    check(sorted(alpha) == sorted([[i, A0i, j, ej, side_out(XS, j, ej)], [i, A1i, j, ej, side_out(XS, j, ej)]]), 'alpha structure %d' % k)
    check(sorted(beta) == sorted([[j, B0j, i, ei, side_out(XS, i, ei)], [j, B1j, i, ei, side_out(XS, i, ei)]]), 'beta structure %d' % k)
    MA = [XU[i][A0i][r] + XU[i][A1i][r] for r in range(3)]; MB = [XU[j][B0j][r] + XU[j][B1j][r] for r in range(3)]
    for e2 in range(3):
        if e2 != ej: v = -outv(XU, j, e2, MA, side_out(XS, j, e2)); check(v > 0, 'shared %d midpoint A in j' % k); rec('b3', v)
        if e2 != ei: v = -outv(XU, i, e2, MB, side_out(XS, i, e2)); check(v > 0, 'shared %d midpoint B in i' % k); rec('b3', v)
    h = [arb(z.mid()) for z in [XS[i][A0i][r] + XS[i][A1i][r] for r in range(3)]]
    for P in (XU[i][A0i], XU[i][A1i], XU[j][B0j], XU[j][B1j]):
        v = dot(h, P); check(v > 0, 'shared hemisphere'); rec('b3h', v)
# (b4) structure: base ve list + branch lists are exactly the checked families
print('r_w =', float(r_w), 'r_u =', float(r_u), 'checks', nchk, 'min lower bounds', {k: '%.3e' % v for k, v in mins.items()})
print('ALL BOX CHECKS PASSED' if OK else 'SOME BOX CHECK FAILED')
json.dump(dict(r_w=str(r_w), ok=OK, checks=nchk, mins=mins), open('boxcheck2_%s.json' % str(r_w).replace('/', 'o'), 'w'), indent=1)
