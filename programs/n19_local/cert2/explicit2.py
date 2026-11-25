# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Explicit-radius certificate with exact Taylor polynomials (fmpq_mpoly) and arb for the PD test.
Box: |u - uhat| <= r_u, |w_i - what_i|_inf <= r_w (i = 1..18; triangle 0 fixed).  All 64 branches.
Identity: u - uhat = sum_k sigma_k(d) h_k(xhat+d) + Psi(d), sigma_k = lam_k - rho G_k.d ; the cubic term rho sum (G_k d) q_k(d)
is split by AM-GM: >= -rho*eps|Gd|^2 - rho/(4 eps) |q(d)|^2, so Q = -H_L/2 + rho(1-eps) G^T G and |q|^2 <= sum ||H_k||_F^2/4 |d|^4.
Psi >= -A0 - A1|d| + (m - E)|d|^2 on the ball  =>  on the feasible set of the branch, u - uhat >= -A0 - A1^2/(4(m-E))."""
import json, sys, time, itertools, numpy as np
from fractions import Fraction
from decimal import Decimal, getcontext
from flint import fmpq_mpoly_ctx, fmpq, arb, arb_mat, ctx
from model2 import Cert, NV, widx, cross, dot, det3, cnum, quatmat_exact
ctx.prec = 400
getcontext().prec = 200
r_w = Fraction(sys.argv[1]) if len(sys.argv) > 1 else Fraction(1, 10**6)
RHO = Fraction(sys.argv[2]) if len(sys.argv) > 2 else Fraction(1, 2)
r_u = Fraction(1, 10**30)
EPS = Fraction(sys.argv[3]) if len(sys.argv) > 3 else Fraction(1, 2)
RHOq = fmpq(RHO.numerator, RHO.denominator)
RQ1 = RHOq * fmpq((1 - EPS).numerator, (1 - EPS).denominator)
D = json.load(open('data2.json')); X0 = json.load(open('xtilde.json'))
def toq(s, nd=70): f = Fraction(Decimal(s)).limit_denominator(10**nd); return fmpq(f.numerator, f.denominator)
xh = [toq(s) for s in X0['x']]
Qm = [quatmat_exact(q) for q in D['quats']]
rad = [r_u] + [r_w] * (NV - 1)
def sqrt_up(f):
    return Fraction((Decimal(f.numerator) / Decimal(f.denominator)).sqrt()) * Fraction(1000001, 1000000)
from functools import lru_cache
def monmax(gk): return _mm(tuple(sorted(p for _, p in gk)))
@lru_cache(None)
def _mm(ps):
    gk = [(0, p) for p in ps]; dd = sum(ps); num = Fraction(1)
    for _, p in gk: num *= Fraction(p, dd) ** p
    return sqrt_up(num)
Rb = sqrt_up(r_w * r_w + r_u * r_u)
T0 = time.time()
RbP = {d: Rb ** (d - 2) for d in range(2, 12)}
cache = {}
def poly(con):
    """exact Taylor polynomial of constraint con around xhat in local variables; returns (gl, dict exps->fmpq)."""
    key = tuple(con)
    if key in cache: return cache[key]
    i, a, j, e, sg = con
    gl = [0] + [g for tri in sorted({i, j}) if tri != 0 for g in range(widx(tri), widx(tri) + 3)]
    R = fmpq_mpoly_ctx.get(('d', len(gl)), 'lex'); gens = R.gens(); loc = {g: n for n, g in enumerate(gl)}
    def vert(t, k):
        u = gens[0] + xh[0]
        base = [Qm[t][rr][k] + u * (Qm[t][rr][0] + Qm[t][rr][1] + Qm[t][rr][2]) for rr in range(3)]
        if t == 0: return base
        w = [gens[loc[widx(t) + c]] + xh[widx(t) + c] for c in range(3)]
        C = cnum(w); return [C[rr][0] * base[0] + C[rr][1] * base[1] + C[rr][2] * base[2] for rr in range(3)]
    h = det3(vert(j, (e + 1) % 3), vert(j, (e + 2) % 3), vert(i, a)) * sg
    terms = {tuple(ex): c for ex, c in h.terms()}
    cache[key] = (gl, terms); return cache[key]
def weight(ex, gl, skip):
    """product of radii over all but `skip` factors, dropping the largest radii first."""
    rs = sorted([rad[gl[n]] for n, p in enumerate(ex) for _ in range(p)], reverse=True)
    out = Fraction(1)
    for x in rs[skip:]: out *= x
    return out
def arbq(f): return arb(fmpq(f.numerator, f.denominator)) if isinstance(f, Fraction) else arb(f)
results = {}; allok = True; worst = None
C2 = Cert(D)
for vb in itertools.product(range(2), repeat=3):
    for sb in itertools.product(range(2), repeat=3):
        br = (vb, sb); cons = [c[1:] for c in C2.cons(br)]; nc = len(cons)
        P = [poly(c) for c in cons]
        G = [[fmpq(0)] * NV for _ in range(nc)]; h0 = []; H = [dict() for _ in range(nc)]
        for k, (gl, tm) in enumerate(P):
            h0.append(tm.get(tuple([0] * len(gl)), fmpq(0)))
            for ex, c in tm.items():
                d = sum(ex)
                if d == 1: G[k][gl[ex.index(1)]] = c
                if d == 2:
                    idx = [n for n, p in enumerate(ex) for _ in range(p)]
                    H[k][(gl[idx[0]], gl[idx[1]])] = c     # coefficient of the monomial
        # multipliers: solve 54x54 (drop last equation) in arb, round to rationals
        rows = list(range(NV - 1))
        A = arb_mat([[arb(G[k][g]) for k in range(nc)] for g in rows]); bb = arb_mat([[arb(1) if g == 0 else arb(0)] for g in rows])
        la = A.solve(bb)
        lam = [fmpq(Fraction(Decimal(la[k, 0].mid().str(60, radius=False))).limit_denominator(10**60).numerator,
                    Fraction(Decimal(la[k, 0].mid().str(60, radius=False))).limit_denominator(10**60).denominator) for k in range(nc)]
        res = [(fmpq(1) if g == 0 else fmpq(0)) - sum((G[k][g] * lam[k] for k in range(nc)), fmpq(0)) for g in range(NV)]
        lin = [res[g] + RHOq * sum((h0[k] * G[k][g] for k in range(nc)), fmpq(0)) for g in range(NV)]
        A1 = sum((arb(z) ** 2 for z in lin), arb(0)).sqrt()
        A0 = sum((abs(arb(lam[k] * h0[k])) for k in range(nc)), arb(0))
        # quadratic form Q (exact): -sum lam_k (monomial coeffs of degree 2) + rho G^T G
        Q = [[fmpq(0)] * NV for _ in range(NV)]
        for k in range(nc):
            for (p_, q_), c in H[k].items():
                if p_ == q_: Q[p_][p_] -= lam[k] * c
                else: Q[p_][q_] -= lam[k] * c / 2; Q[q_][p_] -= lam[k] * c / 2
        Gnp = np.array([[float(x) for x in row] for row in G])
        for p_ in range(NV):
            for q_ in range(NV):
                s = sum((G[k][p_] * G[k][q_] for k in range(nc) if G[k][p_] != 0 and G[k][q_] != 0), fmpq(0))
                Q[p_][q_] += RQ1 * s
        Qf = np.array([[float(x) for x in row] for row in Q]); ev0 = np.linalg.eigvalsh(Qf)[0]
        m = Fraction(ev0 * 0.97).limit_denominator(10**9)
        # LDL of Q - m I in arb
        L = [[arb(Q[i][j]) - (arbq(m) if i == j else 0) for j in range(NV)] for i in range(NV)]
        pd = True
        for kk in range(NV):
            if not (L[kk][kk] > 0): pd = False; break
            for i in range(kk + 1, NV):
                f = L[i][kk] / L[kk][kk]
                for j in range(kk + 1, NV): L[i][j] = L[i][j] - f * L[kk][j]
        # error coefficient E for the ball |delta|_2 <= Rb (Rb^2 = R^2 + r_u^2)
        E = Fraction(0); sig_ok = True; SQ = Fraction(0); AGG = {}
        for k, (gl, tm) in enumerate(P):
            G2sq = sum((Fraction(int(G[k][g].p), int(G[k][g].q)) ** 2 for g in range(NV)), Fraction(0))
            G2 = sqrt_up(G2sq)
            lk = Fraction(int(lam[k].p), int(lam[k].q))
            Hf = Fraction(0); s3 = Fraction(0)
            for ex, c in tm.items():
                d = int(sum(ex)); cc = abs(Fraction(int(c.p), int(c.q)))
                if d == 2:
                    # Frobenius^2 of the symmetric Hessian: diagonal monomial c x^2 -> H_aa = 2c ; cross c x y -> H_ab = H_ba = c
                    Hf += (4 * cc * cc) if int(max(ex)) == 2 else (2 * cc * cc)
                if d >= 3:
                    s3 += cc * Rb ** (d - 2)
                    gk = tuple(sorted((gl[n], int(p)) for n, p in enumerate(ex) if p))
                    AGG[gk] = AGG.get(gk, fmpq(0)) + lam[k] * c
            Hn = sqrt_up(Hf)
            E += RHO * G2 * Rb * s3; SQ += Hf / 4
            if not (lk - RHO * G2 * Rb > 0): sig_ok = False
        E += RHO / (4 * EPS) * SQ * Rb * Rb
        # aggregated sum_k lam_k T_k: |monomial prod x_i^a_i| <= |d|^deg * prod (a_i/deg)^(a_i/2)
        Eagg = fmpq(0)
        for gk, cf in AGG.items():
            dd = sum(p for _, p in gk); mm = monmax(gk) * RbP[dd]
            Eagg += abs(cf) * fmpq(mm.numerator, mm.denominator)
        E += Fraction(int(Eagg.p), int(Eagg.q))
        ok = pd and m > E and sig_ok and min(lam) > 0
        bound = (-A0 - A1 * A1 / (4 * (arbq(m) - arbq(E)))) if m > E else None
        allok &= ok
        if bound is not None and (worst is None or bound < worst): worst = bound
        results[str(br)] = dict(ok=bool(ok), m=float(m), E=float(E), lam_min=float(min(lam)), bound=bound.str(5) if bound is not None else None)
        print(br, 'ok' if ok else 'FAIL', 'm %.4e E %.4e lam_min %.4e pd %s sig %s bound %s  %.0fs' % (float(m), float(E), float(min(lam)), pd, sig_ok, bound.str(3) if bound is not None else None, time.time() - T0), flush=True)
print('ALL OK' if allok else 'SOME FAIL', 'r_w =', float(r_w), 'r_u =', float(r_u), 'rho =', float(RHO), 'worst bound', worst.str(5) if worst is not None else None)
json.dump(dict(r_w=str(r_w), r_u=str(r_u), rho=str(RHO), ok=allok, worst=worst.str(10) if worst is not None else None, branches=results), open(('explicit2_%s_%s.json' % (sys.argv[1] if len(sys.argv) > 1 else 'def', sys.argv[2] if len(sys.argv) > 2 else 'def')).replace('/', 'o'), 'w'), indent=1)
