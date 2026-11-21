# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Find and exactly certify a rational hybrid (SMM) RP^2 3-packing.
T1 = E (positive octant), T2 = Rx(b) with rational (cos b, sin b) (shares vertex e1 with T1),
T3 = [c, s, c x s] with s orthogonal to T2's third vertex and c orthogonal to e2 and s.  Exact checks with Fractions:
  * T3 orthonormal, det 1;  * all 12 cross pairs of lifts weakly separated by an exact rational normal;
  * pair kinds: (1,2) shared, (1,3) and (2,3) no shared vertex (|v.w| != 1).
"""
import itertools, json
import numpy as np
from fractions import Fraction as Fr
from n3lib import E, Rx, packing_margin, classify, zero_pairs


from math import isqrt
def is_sq(fr):
    return fr >= 0 and isqrt(fr.numerator)**2 == fr.numerator and isqrt(fr.denominator)**2 == fr.denominator
def fsqrt(fr):
    return Fr(isqrt(fr.numerator), isqrt(fr.denominator))
pyth = set()
for m in range(1, 9):
    for n in range(0, m):
        h = m*m + n*n; x, y = Fr(m*m - n*n, h), Fr(2*m*n, h)
        for X, Y in ((x, y), (y, x)):
            for sx in (1, -1):
                for sy in (1, -1):
                    pyth.add((sx*X, sy*Y))
pyth = sorted(pyth, key=lambda t: (t[0].denominator, t[0], t[1]))
found = None
for (cb, sb) in [t for t in pyth if t[0] < 0 and t[1] != 0]:
    w = [0, -sb, cb]; r1 = [0, cb, sb]
    for (cp, sp) in pyth:
        S = [cp, sp*r1[1], sp*r1[2]]            # unit, orthogonal to w (= T2 column 3)
        nn = 1 - S[1]**2
        if nn == 0 or not is_sq(nn):
            continue
        k = fsqrt(nn)
        for sg in (1, -1):
            C = [sg*S[2]/k, 0, -sg*S[0]/k]       # e2 x S normalized: orthogonal to e2 and S
            X = [C[1]*S[2]-C[2]*S[1], C[2]*S[0]-C[0]*S[2], C[0]*S[1]-C[1]*S[0]]
            R3f = np.array([[float(C[r]), float(S[r]), float(X[r])] for r in range(3)])
            R2f = Rx(np.arctan2(float(sb), float(cb)))
            Rs = [E, R2f, R3f]
            if packing_margin(Rs) >= -1e-12 and classify(Rs) == 'hybrid':
                found = (cb, sb, [[C[r], S[r], X[r]] for r in range(3)])
                break
        if found: break
    if found: break
print('found', found)
cb, sb, R3 = found
R2x = [[1, 0, 0], [0, cb, -sb], [0, sb, cb]]
# exact verification
R1 = [[Fr(int(i == j)) for j in range(3)] for i in range(3)]
cols = lambda R: [[R[r][k] for r in range(3)] for k in range(3)]
dot = lambda u, v: sum(x*y for x, y in zip(u, v))
cross = lambda u, v: [u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0]]
for R in (R2x, R3):
    C = cols(R)
    assert all(dot(C[i], C[j]) == (1 if i == j else 0) for i in range(3) for j in range(3))
    assert dot(cross(C[0], C[1]), C[2]) == 1
def lifts(R):
    C = cols(R); return [C, [[-x for x in C[0]], [-x for x in C[2]], [-x for x in C[1]]]]
def exact_sep(A, B):
    """find rational n with n.A_k >= 0 >= n.B_k among cross products of candidate constraint normals."""
    # constraint normals in n-space: A_k (n.A_k >= 0) and -B_k
    G = A + [[-x for x in v] for v in B]
    for g, h in itertools.combinations(G, 2):
        n = cross(g, h)
        if all(x == 0 for x in n):
            continue
        for s in (1, -1):
            nn = [s*x for x in n]
            if all(dot(nn, v) >= 0 for v in A) and all(dot(nn, v) <= 0 for v in B):
                return nn
    return None
Ts = [R1, R2x, R3]
certs = {}
for i, j in itertools.combinations(range(3), 2):
    for ai, A in enumerate(lifts(Ts[i])):
        for bj, B in enumerate(lifts(Ts[j])):
            n = exact_sep(A, B)
            assert n is not None, (i, j, ai, bj)
            certs[f'T{i+1}{"-" if ai else "+"} vs T{j+1}{"-" if bj else "+"}'] = [str(x) for x in n]
kinds = {}
for i, j in itertools.combinations(range(3), 2):
    sh = [(a, b) for a in range(3) for b in range(3) if abs(dot(cols(Ts[i])[a], cols(Ts[j])[b])) == 1]
    zp = [(a, b) for a in range(3) for b in range(3) if dot(cols(Ts[i])[a], cols(Ts[j])[b]) == 0]
    kinds[f'{i+1}{j+1}'] = dict(shared=sh, orthogonal_vertex_pairs=zp)
res = dict(T2_cos_sin=[str(cb), str(sb)], T3=[[str(x) for x in row] for row in R3],
           separating_normals=certs, pair_structure=kinds)
json.dump(res, open('n3_exact_hybrid.json', 'w'), indent=1)
print(json.dumps(res, indent=1))
