# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Feasible packing of Feasible.lean in the collar coordinates of Statement.lean (exact integers)."""
import json, re
from fractions import Fraction as Fr
F = json.load(open('../leanfeas/feasible.json')); S = json.load(open('../leanfeas/statement_data.json'))
Q = [[int(x) for x in re.findall(r'-?\d+', row)] for row in re.findall(r'!\[(-?\d+, -?\d+, -?\d+, -?\d+)\]', S['quats'])]
assert len(Q) == 19 and all(len(q) == 4 for q in Q)
whatZ = S['whatZ']
q = [[int(x) for x in r] for r in F['quats']]
p, s = F['t']
def qmul(a, b):
    a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
    return [a0*b0 - a1*b1 - a2*b2 - a3*b3, a0*b1 + a1*b0 + a2*b3 - a3*b2, a0*b2 - a1*b3 + a2*b0 + a3*b1, a0*b3 + a1*b2 - a2*b1 + a3*b0]
conj = lambda a: [a[0], -a[1], -a[2], -a[3]]
def qap(qq, x):
    a, b, c, d = qq
    return [(a*a+b*b-c*c-d*d)*x[0] + 2*(b*c-a*d)*x[1] + 2*(b*d+a*c)*x[2],
            2*(b*c+a*d)*x[0] + (a*a-b*b+c*c-d*d)*x[1] + 2*(c*d-a*b)*x[2],
            2*(b*d-a*c)*x[0] + 2*(c*d+a*b)*x[1] + (a*a-b*b-c*c+d*d)*x[2]]
dotI = lambda a, b: sum(x*y for x, y in zip(a, b))
G = qmul(Q[0], conj(q[0]))
qp = [qmul(G, qi) for qi in q]
from math import gcd
def red(v):
    g = 0
    for x in v: g = gcd(g, x)
    return [x // g for x in v]
qp = [red(x) for x in qp]   # positive scaling of a quaternion keeps the rotation
for x in qp: assert x[0] != 0
sv = [red(qmul(qp[i], conj(Q[i]))) for i in range(19)]
for i in range(19):
    if sv[i][0] < 0: sv[i] = [-x for x in sv[i]]
    # check p_i * Q_i = |Q_i|^2 * lam * qp_i for some positive rational: compute ratio
assert sv[0][1:] == [0, 0, 0]
A = s*s - 2*p*p; B = 2*p*s
refI = [[A if m == k else B for m in range(3)] for k in range(3)]
Dref = A - B; assert Dref > 0
N = [[qap(qp[i], refI[k]) for k in range(3)] for i in range(19)]
# multiplier: sv_i * Q_i = M_i * qp_i with M_i integer >0 ?
Ms = []
for i in range(19):
    pr = qmul(sv[i], Q[i]); r = Fr(pr[0], qp[i][0])
    assert all(Fr(pr[j]) == r * qp[i][j] for j in range(4)) and r > 0
    assert r.denominator == 1
    Ms.append(r.numerator)
# separation with rotated normals
nr = {}
for key, n in F['normals'].items():
    i, j = map(int, key.split(',')); n = [int(x) for x in n]
    n2 = qap(G, n); g = 0
    for x in n2: g = gcd(g, x)
    n2 = [x // g for x in n2]
    for k in range(3): assert dotI(n2, N[i][k]) > 0 and dotI(n2, N[j][k]) < 0
    nr[(i, j)] = n2
for i in range(19):
    cr = [N[i][0][1]*N[i][1][2]-N[i][0][2]*N[i][1][1], N[i][0][2]*N[i][1][0]-N[i][0][0]*N[i][1][2], N[i][0][0]*N[i][1][1]-N[i][0][1]*N[i][1][0]]
    assert dotI(cr, N[i][2]) > 0
# collar distance
E = 10**45; mx = Fr(0); tot = Fr(0)
for i in range(19):
    for m in range(3):
        d = Fr(sv[i][m+1], sv[i][0]) - Fr(whatZ[i][m], E)
        mx = max(mx, abs(d)); tot += d*d
print('max |dw| =', float(mx), ' |dw|_2 =', float(tot)**0.5)
uF = Fr(B, Dref); uLow = Fr(S['uLowZ'], 10**24)
print('uF =', uF, float(uF)); print('uF - uLow =', float(uF - uLow), uF - uLow)
cF = Fr(int(F['c'][0]), int(F['c'][1])); cu = (2*uF + 3*uF*uF) / (1 + 2*uF + 3*uF*uF)
print('c(uF) == cFeas:', cu == cF)
print('digits: qp', max(len(str(abs(x))) for r in qp for x in r), 'sv', max(len(str(abs(x))) for r in sv for x in r), 'N', max(len(str(abs(x))) for r in N for v in r for x in v), 'nrm', max(len(str(abs(x))) for v in nr.values() for x in v))
json.dump(dict(p=p, s=s, A=A, B=B, qp=qp, sv=sv, M=Ms, N=N, nrm=[nr[(i, j)] for i in range(19) for j in range(i+1, 19)], Q=Q, whatZ=whatZ, uLowZ=S['uLowZ']), open('data.json', 'w'))
