# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Exact rational near-optimal N=19 packing: shrink the certified optimum x* by du about the centers,
rational reference triangle (a,b,b) with a=(s^2-2p^2)/(s^2+2p^2), b=2ps/(s^2+2p^2), integer quaternions (scale 1e30),
integer separating normals for all 171 pairs (exact checks in Python integers)."""
import json, itertools, sys
from fractions import Fraction as Fr
import mpmath as mp
mp.mp.dps = 120
D = json.load(open('../cert2/data2.json')); X = json.load(open('../cert2/xtilde.json'))
u = mp.mpf(X['x'][0]); W = [None] + [[mp.mpf(X['x'][1 + 3 * (i - 1) + c]) for c in range(3)] for i in range(1, 19)]
def ce(u): return (3 * u * u + 2 * u) / (3 * u * u + 2 * u + 1)
cstar = ce(u)
TARGET = mp.mpf(sys.argv[1]) if len(sys.argv) > 1 else mp.mpf('5e-21')   # c_feas - c* target
# rational t with c(t) in (c*, c* + 2*TARGET): c = 2ab + b^2 with b/a = u/(1+u) <=> b/a = 2t/(1-2t^2)
def c_of_t(t): a = (1 - 2 * t * t) / (1 + 2 * t * t); b = 2 * t / (1 + 2 * t * t); return 2 * a * b + b * b
uf = u + TARGET / mp.diff(ce, u)
r = uf / (1 + uf); tf = (-1 + mp.sqrt(1 + 2 * r * r)) / (2 * r)     # 2r t^2 + t... solve r(1-2t^2) = 2t
assert abs(r * (1 - 2 * tf * tf) - 2 * tf) < mp.mpf('1e-100')
for K in range(10, 40):
    s = 10 ** K; p = int(mp.nint(tf * s)); g = __import__('math').gcd(p, s); p //= g; s2 = s // g
    tq = Fr(p, s2); cq = (lambda t: 2 * ((1 - 2 * t * t) / (1 + 2 * t * t)) * (2 * t / (1 + 2 * t * t)) + (2 * t / (1 + 2 * t * t)) ** 2)(tq)
    dc = mp.mpf(cq.numerator) / cq.denominator - cstar
    if 0 < dc < 2 * TARGET: break
print('t =', tq, ' c_feas - c* =', mp.nstr(dc, 5))
p, s = tq.numerator, tq.denominator
ref = [s * s - 2 * p * p, 2 * p * s, 2 * p * s]; refden = s * s + 2 * p * p
# exact total rotations: quaternion (1,w) * q_i  (Cnum(w) = M(1,w)), rounded to integers at 1e30
def qmul(a, b):
    a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
    return [a0*b0 - a1*b1 - a2*b2 - a3*b3, a0*b1 + a1*b0 + a2*b3 - a3*b2, a0*b2 - a1*b3 + a2*b0 + a3*b1, a0*b3 + a1*b2 - a2*b1 + a3*b0]
def qmat(q):
    a, b, c, d = q
    return [[a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)], [2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)], [2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d]]
QI = []
for i in range(19):
    qi = [mp.mpf(x) for x in D['quats'][i]]
    qt = qi if i == 0 else qmul([mp.mpf(1)] + W[i], qi)
    n = mp.sqrt(sum(x * x for x in qt)); QI.append([int(mp.nint(x / n * mp.mpf(10) ** 30)) for x in qt])
dens, nums = [], []
for i in range(19):
    M = qmat(QI[i]); n2 = sum(x * x for x in QI[i]); den = n2 * refden
    vs = []
    for k in range(3):
        rv = [ref[(m - k) % 3] for m in range(3)]   # vertex k: a at position k
        vs.append(tuple(sum(M[rr][m] * rv[m] for m in range(3)) for rr in range(3)))
    g = 0
    for v in vs:
        for x in v: g = __import__('math').gcd(g, x)
    g = __import__('math').gcd(g, den)
    dens.append(den // g); nums.append([tuple(x // g for x in v) for v in vs])
dotI = lambda a, b: a[0]*b[0] + a[1]*b[1] + a[2]*b[2]
crossI = lambda a, b: (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0])
cn, cd = cq.numerator, cq.denominator
for i in range(19):
    for k in range(3): assert dotI(nums[i][k], nums[i][k]) == dens[i] ** 2
    for k in range(3): assert cd * dotI(nums[i][k], nums[i][(k + 1) % 3]) == cn * dens[i] ** 2
    assert dotI(crossI(nums[i][0], nums[i][1]), nums[i][2]) > 0
def sep(n, i, j): return all(dotI(n, nums[i][k]) > 0 for k in range(3)) and all(dotI(n, nums[j][k]) < 0 for k in range(3))
NA = {(q['i'], q['j']): q['n'] for q in D['nonactive']}
normals = {}; kinds = {}
for i, j in itertools.combinations(range(19), 2):
    found = None
    if (i, j) in NA or (j, i) in NA:
        nf = NA[(i, j)] if (i, j) in NA else [-x for x in NA[(j, i)]]
        n = tuple(int(round(x * 10 ** 6)) for x in nf)
        if sep(n, i, j): found = n; kinds[(i, j)] = 'nonactive'
    if found is None:
        for A, B in ((i, j), (j, i)):
            for e in range(3):
                P, Q, R = nums[A][(e + 1) % 3], nums[A][(e + 2) % 3], nums[A][e]
                n0 = crossI(P, Q)
                if dotI(n0, R) > 0: n0 = tuple(-x for x in n0)    # outward: A's third vertex negative
                if not all(dotI(n0, nums[B][k]) > 0 for k in range(3)): continue
                # perturb: n = n0*S - (P+Q)*eta_num ; choose eta small
                nn = [mp.mpf(x) for x in n0]; norm0 = mp.sqrt(sum(x * x for x in nn))
                PQ = [mp.mpf(P[t]) / dens[A] + mp.mpf(Q[t]) / dens[A] for t in range(3)]
                minB = min(mp.mpf(dotI(n0, nums[B][k])) / dens[B] / norm0 for k in range(3))
                for frac in (mp.mpf('0.1'), mp.mpf('0.01'), mp.mpf('0.001')):
                    eta = minB * frac
                    nv = [nn[t] / norm0 - eta * PQ[t] for t in range(3)]
                    sc = mp.mpf(10) ** (int(-mp.log10(eta)) + 12)
                    n = tuple(int(mp.nint(x * sc)) for x in nv)
                    nB = n if B == i else tuple(-x for x in n)    # positive on i
                    if sep(nB, i, j): found = nB; kinds[(i, j)] = 'edge %d.%d' % (A, e); break
                if found: break
            if found: break
    assert found is not None, (i, j)
    normals[(i, j)] = found
print('kinds:', {k: sum(1 for v in kinds.values() if v.startswith(k)) for k in ('nonactive', 'edge')})
print('max digits num', max(len(str(abs(x))) for r in nums for v in r for x in v), 'den', max(len(str(d)) for d in dens), 'normal', max(len(str(abs(x))) for n in normals.values() for x in n))
json.dump(dict(t=[p, s], c=[cn, cd], dens=[str(d) for d in dens], nums=[[[str(x) for x in v] for v in r] for r in nums],
               normals={'%d,%d' % k: [str(x) for x in v] for k, v in normals.items()}, quats=[[str(x) for x in q] for q in QI],
               c_minus_cstar=mp.nstr(dc, 10), cstar=mp.nstr(cstar, 60), kinds={'%d,%d' % k: v for k, v in kinds.items()}), open('feasible.json', 'w'), indent=0)
