# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Exact integer polynomial model of the Lean constraints at fixed u1 (mirrors N19Opt/Poly*.lean).
import json, re
from fractions import Fraction
SD = json.load(open('../leanfeas/statement_data.json'))
Q = [[int(x) for x in re.findall(r'-?\d+', line)] for line in SD['quats'].split('\n') if line.strip().startswith('![')]
assert len(Q) == 19 and all(len(q) == 4 for q in Q)
WZ = SD['whatZ']; WS = 10**45
ULOWZ = SD['uLowZ']  # scale 1e60
US = 10**24
U1Z = 282855496711863651363865   # uStar = U1Z/1e24 = ceil(uFeas, 24 digits)
def padd(p, q):
    r = dict(p)
    for m, c in q.items():
        r[m] = r.get(m, 0) + c
        if r[m] == 0: del r[m]
    return r
def pneg(p): return {m: -c for m, c in p.items()}
def psub(p, q): return padd(p, pneg(q))
def pmul(p, q):
    r = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(sorted(m1 + m2)); r[m] = r.get(m, 0) + c1 * c2
    return {m: c for m, c in r.items() if c}
def const(c): return {(): c} if c else {}
def qapplyP(a, b, c, d, x):
    two = const(2)
    M = lambda *ps: pmul_all(ps)
    e0 = padd(padd(pmul(psub(psub(padd(pmul(a,a),pmul(b,b)),pmul(c,c)),pmul(d,d)), x[0]), pmul(pmul(two, psub(pmul(b,c),pmul(a,d))), x[1])), pmul(pmul(two, padd(pmul(b,d),pmul(a,c))), x[2]))
    e1 = padd(padd(pmul(pmul(two, padd(pmul(b,c),pmul(a,d))), x[0]), pmul(psub(psub(padd(pmul(a,a),pmul(c,c)),pmul(b,b)),pmul(d,d)), x[1])), pmul(pmul(two, psub(pmul(c,d),pmul(a,b))), x[2]))
    e2 = padd(padd(pmul(pmul(two, psub(pmul(b,d),pmul(a,c))), x[0]), pmul(pmul(two, padd(pmul(c,d),pmul(a,b))), x[1])), pmul(psub(psub(padd(pmul(a,a),pmul(d,d)),pmul(b,b)),pmul(c,c)), x[2]))
    return [e0, e1, e2]
def qapplyZ(a, b, c, d, x):
    return [(a*a+b*b-c*c-d*d)*x[0] + 2*(b*c-a*d)*x[1] + 2*(b*d+a*c)*x[2],
            2*(b*c+a*d)*x[0] + (a*a-b*b+c*c-d*d)*x[1] + 2*(c*d-a*b)*x[2],
            2*(b*d-a*c)*x[0] + 2*(c*d+a*b)*x[1] + (a*a-b*b-c*c+d*d)*x[2]]
def refvZ(k): return [(US if m == k else 0) + U1Z for m in range(3)]
def innerZ(i, k): return qapplyZ(*Q[i], refvZ(k))
def var(i, m): return 3 * (i - 1) + m
def wP(i, m): return const(WZ[i][m]) if i == 0 else padd(const(WZ[i][m]), {(var(i, m),): WS})
_vc = {}
def vertP(i, k):
    if (i, k) not in _vc:
        _vc[(i, k)] = qapplyP(const(WS), wP(i, 0), wP(i, 1), wP(i, 2), [const(z) for z in innerZ(i, k)])
    return _vc[(i, k)]
def crossP(a, b): return [psub(pmul(a[1], b[2]), pmul(a[2], b[1])), psub(pmul(a[2], b[0]), pmul(a[0], b[2])), psub(pmul(a[0], b[1]), pmul(a[1], b[0]))]
def dotP(a, b): return padd(padd(pmul(a[0], b[0]), pmul(a[1], b[1])), pmul(a[2], b[2]))
def FP(J, E, I, A): return dotP(crossP(vertP(J, (E + 1) % 3), vertP(J, (E + 2) % 3)), vertP(I, A))
SCALE = 10**(3 * (90 + 24))   # eval FP = SCALE * f
# constraints from Glue.lean
G = open('../../../lean/N19Opt/Glue.lean').read()
cpat = re.compile(r'dot \(nrmD \(vert u w (\d+)\) (\d)\) \(vert u w (\d+) (\d)\) ≤ 0')
body = G[G.index('structure Constraints'):G.index('theorem constraints_of_disjoint')]
CONS = []
for m in cpat.finditer(body):
    t = tuple(int(x) for x in m.groups())
    if t not in CONS: CONS.append(t)
