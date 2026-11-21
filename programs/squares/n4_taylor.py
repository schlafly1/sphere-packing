# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Degree-3 Taylor polynomials (exact up to interval rounding) of the 24 active contact functions in the exp-map chart
g_k(z) = s_k (n*_p + a_p t1_p + b_p t2_p) . exp([w_q]x) u_qk(R* + r),  u(R*+r) = cos r * v + sin r * v',  v' = dv/dR = (cosR* v - c)/sinR*.
exp([w]x) x = sum_a [w]x^a x / a!.  z = (w1,w2,w3, r, (a_p,b_p)_p), square 0 frozen (gauge)."""
import itertools, math
from fractions import Fraction as Fr
import n4_exact as E
DEG = 3
def padd(A, B):
    C = dict(A)
    for k, v in B.items(): C[k] = C[k] + v if k in C else v
    return C
def pmul(A, B):
    C = {}
    for ka, va in A.items():
        for kb, vb in B.items():
            k = tuple(sorted(ka + kb))
            if len(k) > DEG: continue
            C[k] = C[k] + va*vb if k in C else va*vb
    return C
def pscale(A, s): return {k: v*s for k, v in A.items()}
def vcross(w, v):  # w: list of 3 polys, v: list of 3 polys
    return [padd(pmul(w[1], v[2]), pscale(pmul(w[2], v[1]), -1)), padd(pmul(w[2], v[0]), pscale(pmul(w[0], v[2]), -1)), padd(pmul(w[0], v[1]), pscale(pmul(w[1], v[0]), -1))]
def taylor_rows(conv):
    """conv: K element -> coefficient type (Fraction-free: e.g. float or iv). Returns list of (poly dict monomial->coef, local var list)."""
    V, C, data = E.chart(); out = []
    one = conv(E.K(1))
    for p, q, k, sg in E.rows():
        d = data[p]; v = V[q][k]
        vp = E.vsc(E.SINR.inv(), E.vadd(E.vsc(E.COSR, v), E.vsc(-1, C[q])))
        # u(r) = cos r v + sin r v'  (poly in var 9)
        cosr = {(): one, (9, 9): -one/2, (9, 9, 9, 9): one/24}; sinr = {(9,): one, (9, 9, 9): -one/6}
        u = [padd(pscale(cosr, conv(v[t])), pscale(sinr, conv(vp[t]))) for t in range(3)]
        if q > 0:
            w = [{(3*(q-1)+a,): one} for a in range(3)]
            term = u; tot = u
            for a in range(1, DEG+1):
                term = [pscale(x, one/a) for x in vcross(w, term)]; tot = [padd(x, y) for x, y in zip(tot, term)]
            u = tot
        nn = [padd({(): conv(d['n'][t])}, padd({(10+2*p,): conv(d['t1'][t])}, {(11+2*p,): conv(d['t2'][t])})) for t in range(3)]
        g = {}
        for t in range(3): g = padd(g, pmul(nn[t], u[t]))
        out.append((pscale(g, sg), q, p))
    return out
