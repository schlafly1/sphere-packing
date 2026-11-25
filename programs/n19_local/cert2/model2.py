# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Exact model for the N=19 local-optimality certificate (python-flint arb intervals).
Variables x = [u, w_1..w_18 (Cayley vectors, triangle 0 fixed = gauge), eta_0..eta_2 (2 each)]  (61)
Triangle i vertex k:  X_ik = Cnum(w_i) Q_i (e_k + u(1,1,1)),  Cnum(w) = (1-|w|^2)I + 2ww^T + 2[w]x  (= (1+|w|^2)*rotation)
Q_i = exact rational rotation from an integer quaternion. All constraints are homogeneous in vertex vectors, so the
positive scale factors do not matter. Edge cosine c_e = (3u^2+2u)/(3u^2+2u+1); theta decreases in u."""
import sys, json, numpy as np
from fractions import Fraction
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'analysis'))
from flint import arb, arb_mat, fmpq, ctx
ZERO = arb(0); ONE = arb(1)
def fq(x):  # exact rational from float or Fraction
    f = Fraction(x); return arb(fmpq(f.numerator, f.denominator))
NV = 55
def widx(i): return None if i == 0 else 1 + 3 * (i - 1)
def eidx(k): return 55 + 2 * k

class Jet:
    __slots__ = ('v', 'g', 'H')
    def __init__(s, v, g, H): s.v, s.g, s.H = v, g, H
    @staticmethod
    def const(c, m): return Jet(c, [ZERO] * m, [[ZERO] * m for _ in range(m)])
    @staticmethod
    def var(c, k, m):
        g = [ZERO] * m; g[k] = ONE; return Jet(c, g, [[ZERO] * m for _ in range(m)])
    def __add__(a, b):
        if not isinstance(b, Jet): return Jet(a.v + b, a.g, a.H)
        m = len(a.g); return Jet(a.v + b.v, [a.g[i] + b.g[i] for i in range(m)], [[a.H[i][j] + b.H[i][j] for j in range(m)] for i in range(m)])
    __radd__ = __add__
    def __neg__(a): return Jet(-a.v, [-x for x in a.g], [[-x for x in r] for r in a.H])
    def __sub__(a, b): return a + (-b)
    def __rsub__(a, b): return (-a) + b
    def scale(a, c): return Jet(a.v * c, [x * c for x in a.g], [[x * c for x in r] for r in a.H])
    def __mul__(a, b):
        if not isinstance(b, Jet): return a.scale(b)
        m = len(a.g); H = [[None] * m for _ in range(m)]
        for i in range(m):
            for j in range(i, m):
                H[i][j] = H[j][i] = a.v * b.H[i][j] + b.v * a.H[i][j] + a.g[i] * b.g[j] + a.g[j] * b.g[i]
        return Jet(a.v * b.v, [a.v * b.g[i] + b.v * a.g[i] for i in range(m)], H)
    __rmul__ = __mul__

def cross(a, b): return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
def dot(a, b): return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
def det3(p, q, v): return dot(p, cross(q, v))
def cnum(w):
    n2 = w[0] * w[0] + w[1] * w[1] + w[2] * w[2]
    one = 1 - n2
    return [[one + 2 * w[0] * w[0], 2 * w[0] * w[1] - 2 * w[2], 2 * w[0] * w[2] + 2 * w[1]],
            [2 * w[1] * w[0] + 2 * w[2], one + 2 * w[1] * w[1], 2 * w[1] * w[2] - 2 * w[0]],
            [2 * w[2] * w[0] - 2 * w[1], 2 * w[2] * w[1] + 2 * w[0], one + 2 * w[2] * w[2]]]
def quatmat_exact(q):  # integer quaternion -> exact rational rotation (list of fmpq)
    a, b, c, d = [int(x) for x in q]; n = a * a + b * b + c * c + d * d
    M = [[a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)], [2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)], [2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d]]
    return [[fmpq(M[r][k], n) for k in range(3)] for r in range(3)]

class Cert:
    def __init__(s, data):
        """data: dict with Q (19 integer quaternions), n0/u1/u2 per shared pair (float triples), contact lists."""
        s.D = data
        s.Q = [quatmat_exact(q) for q in data['quats']]
        s.Qa = [[[arb(x) for x in r] for r in Q] for Q in s.Q]
        s.c = [[[s.Qa[i][r][k] for r in range(3)] for k in range(3)] for i in range(19)]   # Q_i e_k
        s.d = [[s.Qa[i][r][0] + s.Qa[i][r][1] + s.Qa[i][r][2] for r in range(3)] for i in range(19)]  # Q_i (1,1,1)
        s.sh = [dict(i=t['i'], ai=t['ai'], j=t['j'], bj=t['bj'], n0=[fq(x) for x in t['n0']], u1=[fq(x) for x in t['u1']], u2=[fq(x) for x in t['u2']]) for t in data['shared']]
    # ---------- plain (interval) evaluation of vertices -------------
    def verts(s, x):
        X = []
        for i in range(19):
            u = x[0]; base = [[s.c[i][k][r] + u * s.d[i][r] for r in range(3)] for k in range(3)]
            if i == 0: X.append(base); continue
            w = x[widx(i):widx(i) + 3]; C = cnum(w)
            X.append([[C[r][0] * b[0] + C[r][1] * b[1] + C[r][2] * b[2] for r in range(3)] for b in base])
        return X
    def normal(s, k, x):
        t = s.sh[k]; e = x[eidx(k):eidx(k) + 2]
        return [t['n0'][r] + e[0] * t['u1'][r] + e[1] * t['u2'][r] for r in range(3)]
    # ---------- constraint jets -------------
    def _vjet(s, i, k, loc, xv, m):
        uj = Jet.var(xv[0], loc[0], m)
        base = [uj * s.d[i][r] + s.c[i][k][r] for r in range(3)]
        if i == 0: return base
        wi = widx(i); w = [Jet.var(xv[wi + t], loc[wi + t], m) for t in range(3)]
        C = cnum(w)
        return [C[r][0] * base[0] + C[r][1] * base[1] + C[r][2] * base[2] for r in range(3)]
    def con_jet(s, con, xv):
        """con: ('ve',i,a,j,e,sg) or ('sh',k,t). Returns (global var list, Jet)."""
        if con[0] == 've':
            _, i, a, j, e, sg = con
            gl = [0] + [g for tri in sorted({i, j}) if tri != 0 for g in range(widx(tri), widx(tri) + 3)]
        else:
            _, k, t = con; tt = s.sh[k]; tri = tt['i'] if t < 2 else tt['j']
            gl = [0] + ([] if tri == 0 else list(range(widx(tri), widx(tri) + 3))) + [eidx(k), eidx(k) + 1]
        m = len(gl); loc = {g: n for n, g in enumerate(gl)}
        if con[0] == 've':
            p = s._vjet(j, (e + 1) % 3, loc, xv, m); q = s._vjet(j, (e + 2) % 3, loc, xv, m); v = s._vjet(i, a, loc, xv, m)
            h = det3(p, q, v) * arb(sg)
        else:
            vtx = s._vjet(tri, tt['ai'][t] if t < 2 else tt['bj'][t - 2], loc, xv, m)
            e0 = Jet.var(xv[eidx(k)], loc[eidx(k)], m); e1 = Jet.var(xv[eidx(k) + 1], loc[eidx(k) + 1], m)
            n = [e0 * tt['u1'][r] + e1 * tt['u2'][r] + tt['n0'][r] for r in range(3)]
            h = dot(n, vtx) * arb(1 if t < 2 else -1)
        return gl, h
    def cons(s, branch):
        L = [('ve',) + tuple(c) for c in s.D['ve']]
        vb, sb = branch
        for k, b in enumerate(sb): L += [('ve',) + tuple(c) for c in s.D['sharedcons'][k][b]]
        L += [('ve',) + tuple(s.D['disj'][k][b]) for k, b in enumerate(vb)]
        return L
    def jets(s, cons, xv):
        return [s.con_jet(c, xv) for c in cons]
    def kkt(s, cons, xv, lam, need_jac=True):
        """F = [grad f - sum lam grad h (61); h (60)], f = u. Jacobian 121x121 (arb_mat)."""
        Js = s.jets(cons, xv); nc = len(cons); n = NV + nc
        F = [ZERO] * n; F[0] = ONE
        for k, (gl, h) in enumerate(Js):
            for a, ga in enumerate(gl): F[ga] = F[ga] - lam[k] * h.g[a]
            F[NV + k] = h.v
        if not need_jac: return F, Js
        J = arb_mat(n, n)
        for k, (gl, h) in enumerate(Js):
            for a, ga in enumerate(gl):
                J[ga, NV + k] = -h.g[a]; J[NV + k, ga] = h.g[a]
                for b, gb in enumerate(gl):
                    J[ga, gb] = J[ga, gb] - lam[k] * h.H[a][b]
        return F, Js, J
