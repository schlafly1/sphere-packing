# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Exact arithmetic in K = Q(u, w), u = sqrt2, w = sqrt(tau), tau = (sqrt5-1)/2  (w^4 + w^2 - 1 = 0), [K:Q] = 8,
and the exact N=4 candidate (D2 frame).  cos^2 R* = sqrt5 - 2 = tau^3, cos R* = tau*w, sin R* = sqrt2*tau.
Square 0 vertices (a,b,-a), (-d,-e,-c), (-c,-e,-d), (-a,b,a) with
a = tau/sqrt2, b = w, c = sqrt2(2-tau)/2, d = sqrt2(2-3tau)/2, e = (2-3tau)/w;
squares 1,2,3 = diag(1,-1,-1), diag(-1,1,-1), diag(-1,-1,1) images of square 0."""
from fractions import Fraction as Fr
import itertools
import mpmath
from mpmath import iv

def _red(c):   # c: dict (i,j)->Fr with i<=2, j<=6 ; reduce u^2=2, w^4=1-w^2
    out = [[Fr(0)]*4 for _ in range(2)]
    for (i, j), v in c.items():
        if v == 0: continue
        f = Fr(1)
        while i >= 2: i -= 2; f *= 2
        # w^j reduce
        poly = {j: Fr(1)}
        changed = True
        while changed:
            changed = False
            for k in sorted(poly):
                if k >= 4 and poly[k] != 0:
                    m = poly.pop(k); poly[k-4] = poly.get(k-4, 0) + m; poly[k-2] = poly.get(k-2, 0) - m; changed = True; break
        for k, m in poly.items(): out[i][k] += f*v*m
    return out

class K:
    __slots__ = ('c',)
    def __init__(self, c=None):
        if c is None: c = [[Fr(0)]*4 for _ in range(2)]
        elif isinstance(c, (int, Fr)): x = Fr(c); c = [[x, Fr(0), Fr(0), Fr(0)], [Fr(0)]*4]
        self.c = c
    @staticmethod
    def of(x): return x if isinstance(x, K) else K(x)
    def __add__(s, o): o = K.of(o); return K([[s.c[i][j]+o.c[i][j] for j in range(4)] for i in range(2)])
    __radd__ = __add__
    def __neg__(s): return K([[-x for x in r] for r in s.c])
    def __sub__(s, o): return s + (-K.of(o))
    def __rsub__(s, o): return K.of(o) - s
    def __mul__(s, o):
        if isinstance(o, (int, Fr)): return K([[x*o for x in r] for r in s.c])
        d = {}
        for i1, j1 in itertools.product(range(2), range(4)):
            a = s.c[i1][j1]
            if a == 0: continue
            for i2, j2 in itertools.product(range(2), range(4)):
                b = o.c[i2][j2]
                if b == 0: continue
                d[(i1+i2, j1+j2)] = d.get((i1+i2, j1+j2), 0) + a*b
        return K(_red(d))
    __rmul__ = __mul__
    def vec(s): return [s.c[i][j] for i in range(2) for j in range(4)]
    def is_zero(s): return all(x == 0 for x in s.vec())
    def inv(s):
        basis = [K([[Fr(int(i == a and j == b)) for b in range(4)] for a in range(2)]) for i in range(2) for j in range(4)]
        M = [(s*e).vec() for e in basis]          # columns
        A = [[M[c][r] for c in range(8)] + [Fr(int(r == 0))] for r in range(8)]
        for col in range(8):
            p = next(r for r in range(col, 8) if A[r][col] != 0); A[col], A[p] = A[p], A[col]
            pv = A[col][col]; A[col] = [x/pv for x in A[col]]
            for r in range(8):
                if r != col and A[r][col] != 0:
                    f = A[r][col]; A[r] = [x - f*y for x, y in zip(A[r], A[col])]
        x = [A[r][8] for r in range(8)]
        return K([[x[0], x[1], x[2], x[3]], [x[4], x[5], x[6], x[7]]])
    def __truediv__(s, o): return s*(K.of(o).inv() if isinstance(o, K) else Fr(1, 1)/Fr(o))
    def iv(s):
        u = iv.sqrt(2); w = iv.sqrt((iv.sqrt(5)-1)/2); t = 0
        for i in range(2):
            for j in range(4):
                if s.c[i][j] != 0: t = t + iv.mpf(s.c[i][j].numerator)/s.c[i][j].denominator * u**i * w**j
        return t if not isinstance(t, int) else iv.mpf(0)
    def __float__(s): return float(s.iv().mid)
    def __repr__(s): return f'K({float(s):.15g})'

U = K([[0]*4, [1, 0, 0, 0]]); U.c = [[Fr(0)]*4, [Fr(1), Fr(0), Fr(0), Fr(0)]]
W = K([[Fr(0), Fr(1), Fr(0), Fr(0)], [Fr(0)]*4])
TAU = W*W
def dot(a, b): return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]
def cross(a, b): return [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]]
def vsc(k, a): return [k*x for x in a]
def vadd(a, b): return [x+y for x, y in zip(a, b)]

COSR = TAU*W; SINR = U*TAU
def candidate():
    t = TAU; half = Fr(1, 2)
    a = t*U*half; b = W; c = U*(2-t)*half; d = U*(2-3*t)*half; e = (2-3*t)/W
    sq0 = [[a, b, -a], [-d, -e, -c], [-c, -e, -d], [-a, b, a]]
    S = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    return [[[sg[k]*v[k] for k in range(3)] for v in sq0] for sg in S]

P = list(itertools.combinations(range(4), 2))
def centres(V): return [vsc(Fr(1, 2)/COSR if False else (COSR*2).inv(), vadd(q[0], q[2])) for q in V]
def contacts(V):
    """For each pair (i,j): exact normal n* (n.v <= 0 on square i, >= 0 on square j), list of active (square, vertex)."""
    out = []
    for i, j in P:
        found = None
        cands = [(q, a, b) for q in (i, j) for a, b in itertools.combinations(range(4), 2)]
        cands += [(None, (i, a), (j, b)) for a in range(4) for b in range(4)]
        for q, a, b in cands:
            va, vb = (V[q][a], V[q][b]) if q is not None else (V[a[0]][a[1]], V[b[0]][b[1]])
            n = cross(va, vb)
            if all(x.is_zero() for x in n): continue
            si = [float(dot(n, v)) for v in V[i]]; sj = [float(dot(n, v)) for v in V[j]]
            for sg in (1, -1):
                if max(sg*x for x in si) < 1e-12 and min(sg*x for x in sj) > -1e-12:
                    found = vsc(sg, n); break
            if found: break
        act = [(i, k) for k in range(4) if dot(found, V[i][k]).is_zero()] + [(j, k) for k in range(4) if dot(found, V[j][k]).is_zero()]
        out.append((found, act))
    return out

EX = [K(1), K(0), K(0)]
def chart(V=None):
    """Local chart data: per pair p: n*, t1, t2, active list; per square: centre."""
    V = V or candidate(); C = centres(V); cs = contacts(V); data = []
    for (i, j), (n, act) in zip(P, cs):
        t1 = cross(n, [K(1), K(0), K(0)])
        if all(float(x) == 0 for x in t1): t1 = cross(n, [K(0), K(1), K(0)])
        t2 = cross(n, t1)
        data.append(dict(pair=(i, j), n=n, t1=t1, t2=t2, act=act))
    return V, C, data
NV = 22   # z = (w1[3], w2[3], w3[3], r, (alpha_p, beta_p) x 6)
def rows():
    """List of active constraints: (pair index p, square q, vertex k, sign)."""
    V, C, data = chart(); out = []
    for p, d in enumerate(data):
        i, j = d['pair']
        for q, k in d['act']: out.append((p, q, k, -1 if q == i else 1))
    return out
def jacobian_exact():
    V, C, data = chart(); J = []
    for p, q, k, sg in rows():
        d = data[p]; n = d['n']; v = V[q][k]; row = [K(0)]*NV
        if q > 0:
            vn = cross(v, n)
            for a in range(3): row[3*(q-1)+a] = sg*vn[a]
        dvdR = vsc(SINR.inv(), vadd(vsc(COSR, v), vsc(-1, C[q])))
        row[9] = sg*dot(n, dvdR)
        row[10+2*p] = sg*dot(d['t1'], v); row[11+2*p] = sg*dot(d['t2'], v)
        J.append(row)
    return J
def solve_kkt(free_vals=None):
    """Solve J^T lam = -e_R exactly. Returns (lam list in K, free indices, consistency flag)."""
    J = jacobian_exact(); m = len(J)
    A = [[J[k][r] for k in range(m)] + [K(-1) if r == 9 else K(0)] for r in range(NV)]
    piv = []; row = 0
    for col in range(m):
        pr = next((r for r in range(row, NV) if not A[r][col].is_zero()), None)
        if pr is None: continue
        A[row], A[pr] = A[pr], A[row]; inv = A[row][col].inv(); A[row] = [x*inv for x in A[row]]
        for r in range(NV):
            if r != row and not A[r][col].is_zero():
                f = A[r][col]; A[r] = [x - f*y for x, y in zip(A[r], A[row])]
        piv.append(col); row += 1
    consistent = all(A[r][m].is_zero() for r in range(row, NV))
    free = [c for c in range(m) if c not in piv]
    return A, piv, free, row, consistent
