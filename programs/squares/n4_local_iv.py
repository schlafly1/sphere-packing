# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""N=4 rigorous local certificate (interval arithmetic, mpmath.iv 120 bit + exact arithmetic in Q(sqrt2, sqrt tau)).
Claim: let z = (w1,w2,w3, r, (a_p,b_p)_{p=1..6}) be exp-map / tangent-normal chart coordinates around the exact candidate
(square 0 frozen).  If |z|_2 <= Z (Z below) and r > 0, then the 24 active separation inequalities g_k(z) >= 0 cannot all hold.
Proof: F(z) = r + sum_k Lam_k(z) g_k(z), Lam_k = lam_k - (K z)_k.  (i) lam exact, J^T lam = -e_R exactly (KKT in K);
(ii) Lam_k > 0 on |z|<=Z; (iii) F = Q2 + C3 + Rem4, F(z) < 0 for 0 < |z| <= Z (flex/complement split, interval bounds,
analytic 4th-order Leibniz bound along rays).  Then r = F - sum Lam g <= F < 0, contradiction.
Then the normal-localisation lemma maps |w_q| <= rho_w (pose collar) into |z| <= Z."""
import sys, json, itertools, math, time, os
import numpy as np
from fractions import Fraction as Fr
from mpmath import iv, mp
iv.prec = 120; mp.prec = 120
import n4_exact as E, n4_taylor as T
n = 22; C_MULT = Fr(os.environ.get("CM", "3/10"))
def F_(x): return float(x.mid) if hasattr(x, 'mid') else float(x)
def up(x): return float(x.b)                    # upper end (rounded outward at 120 bit; float() of endpoint then nudged)
def upf(x): v = float(x.b); return v + abs(v)*1e-15 + 1e-300
def lof(x): v = float(x.a); return v - abs(v)*1e-15 - 1e-300
def ivsqrt_up(x): return iv.sqrt(x).b
def log(*a): print(*a, flush=True)

def multipliers(lam_float):
    A, piv, free, rank, cons = E.solve_kkt(); m = 24
    assert rank == 21 and cons
    fv = {f: Fr(lam_float[f]).limit_denominator(10**6) for f in free}
    lam = [None]*m
    for f in free: lam[f] = E.K(fv[f])
    for r, col in enumerate(piv): lam[col] = A[r][m] - sum((A[r][f]*fv[f] for f in free), E.K(0))
    Jx = E.jacobian_exact()
    res = [sum((Jx[k][c]*lam[k] for k in range(m)), E.K(0)) + (1 if c == 9 else 0) for c in range(n)]
    assert all(x.is_zero() for x in res)
    return lam, fv, Jx

def chol_pd(M):
    """interval Cholesky of symmetric iv matrix M; True => every symmetric member positive definite."""
    N = len(M); L = [[iv.mpf(0)]*N for _ in range(N)]
    for j in range(N):
        s = M[j][j] - sum((L[j][k]**2 for k in range(j)), iv.mpf(0))
        if not s.a > 0: return False
        L[j][j] = iv.sqrt(s)
        for i in range(j+1, N):
            L[i][j] = (M[i][j] - sum((L[i][k]*L[j][k] for k in range(j)), iv.mpf(0)))/L[j][j]
    return True

NTH = 2000
import os
NOR = os.environ.get('NOR', '0') == '1'
def main(lam_lp, beta=1.0, wr=1.0):
    t0 = time.time()
    lam, fv, Jx = multipliers(lam_lp)
    lamI = [x.iv() for x in lam]; log('exact KKT ok; lam_min >=', min(lof(x) for x in lamI))
    D4 = os.environ.get('D4', '0') == '1'
    if D4: T.DEG = 4
    rows = T.taylor_rows(lambda x: x.iv())
    G = np.array([[iv.mpf(0)]*n for _ in range(24)], dtype=object); Qk = []; Tk = []; Fk = []
    for k, (poly, q, p) in enumerate(rows):
        Q = {}; Tc = {}; F4 = {}
        for mon, v in poly.items():
            if len(mon) == 1: G[k, mon[0]] += v
            elif len(mon) == 2: Q[mon] = v
            elif len(mon) == 3: Tc[mon] = v
            elif len(mon) == 4: F4[mon] = v
            elif len(mon) == 0: assert v.a <= 0 <= v.b and abs(F_(v)) < 1e-30
        Qk.append(Q); Tk.append(Tc); Fk.append(F4)
    # exact Jacobian check
    for k in range(24):
        for c in range(n): assert (Jx[k][c].iv() - G[k, c]).a <= 0 <= (Jx[k][c].iv() - G[k, c]).b
    # ---- weighted chart: zt = W z ; normal block in angle units * beta, r weighted by wr
    V0, C0, data0 = E.chart()
    nstI = [iv.sqrt(sum((x.iv()**2 for x in d_['n']), iv.mpf(0))) for d_ in data0]
    t1I = [iv.sqrt(sum((x.iv()**2 for x in d_['t1']), iv.mpf(0))) for d_ in data0]
    t2I = [iv.sqrt(sum((x.iv()**2 for x in d_['t2']), iv.mpf(0))) for d_ in data0]
    W = [iv.mpf(1)]*9 + [iv.mpf(wr)]
    for p in range(6): W += [iv.mpf(beta)*t1I[p]/nstI[p], iv.mpf(beta)*t2I[p]/nstI[p]]
    for k in range(24):
        for c in range(n): G[k, c] = G[k, c]/W[c]
        Qk[k] = {m: v/(W[m[0]]*W[m[1]]) for m, v in Qk[k].items()}
        Tk[k] = {m: v/(W[m[0]]*W[m[1]]*W[m[2]]) for m, v in Tk[k].items()}
        Fk[k] = {m: v/(W[m[0]]*W[m[1]]*W[m[2]]*W[m[3]]) for m, v in Fk[k].items()}
    Gf = np.array([[F_(x) for x in r] for r in G])
    if NOR: Gf[:, 9] = 0.0          # r = 0 exactly: K has no r column
    K = (float(C_MULT)*Gf)          # K: chosen float matrix (any K is allowed)
    # quadratic form S (z S z = degree-2 part of F)
    S = np.array([[iv.mpf(0)]*n for _ in range(n)], dtype=object)
    for k in range(24):
        for (a, b), v in Qk[k].items(): S[a, b] += lamI[k]*v/2; S[b, a] += lamI[k]*v/2
    KG = np.array([[sum((iv.mpf(K[k, a])*G[k, b] for k in range(24)), iv.mpf(0)) for b in range(n)] for a in range(n)], dtype=object)
    S = S - (KG + KG.T)/2
    # cubic tensor (symmetric) T(z,z,z) = degree-3 part of F
    Tt = np.array([[[iv.mpf(0)]*n for _ in range(n)] for _ in range(n)], dtype=object)
    def addsym(a, b, c, v):
        P = set(itertools.permutations((a, b, c))); w = v/len(P)
        for x in P: Tt[x] += w
    for k in range(24):
        for (a, b, c), v in Tk[k].items(): addsym(a, b, c, lamI[k]*v)
        for (b, c), v in Qk[k].items():          # -(K z)_k * Q_k(z)
            for a in range(n):
                if K[k, a] != 0: addsym(a, b, c, -iv.mpf(K[k, a])*v)
    log('tensors built %.0fs' % (time.time()-t0))
    if NOR:   # r = 0 exactly (statement at R = R*): coordinate 9 is identically 0 on the real slice; decouple it
        for a in range(n): S[9, a] = iv.mpf(0); S[a, 9] = iv.mpf(0)
        S[9, 9] = iv.mpf(-1)
        for a in range(n):
            for b in range(n): Tt[9, a, b] = Tt[a, 9, b] = Tt[a, b, 9] = iv.mpf(0)
    Sm = np.array([[F_(x) for x in r] for r in S]); w, Vv = np.linalg.eigh(Sm); d = Vv[:, -1]
    dI = [iv.mpf(x) for x in d]; dd = sum((x*x for x in dI), iv.mpf(0))
    Sd = [sum((S[a, b]*dI[b] for b in range(n)), iv.mpf(0)) for a in range(n)]
    dSd = sum((dI[a]*Sd[a] for a in range(n)), iv.mpf(0))
    mu0 = -dSd/dd                                   # z = s d + y, quadratic s^2 dSd + 2 s dSy + ySy
    eps = iv.sqrt(sum(((Sd[a] - dSd/dd*dI[a])**2 for a in range(n)), iv.mpf(0)))
    # mu1: y S y <= -mu1 |y|^2 for y perp d: M = S - alpha d d^T + mu1 I negative definite
    mu1f = -w[-2]*0.98; alpha = 1.0
    Mneg = [[-(S[a, b] - alpha*dI[a]*dI[b] + (mu1f if a == b else 0)) for b in range(n)] for a in range(n)]
    assert chol_pd(Mneg), 'mu1 check failed'
    # cubic pieces
    Tdd = [sum((Tt[a, b, c]*dI[a]*dI[b] for a in range(n) for b in range(n)), iv.mpf(0)) for c in range(n)]
    ddd = abs(sum((Tdd[c]*dI[c] for c in range(n)), iv.mpf(0)))
    A_ = iv.sqrt(sum((x*x for x in Tdd), iv.mpf(0)))
    Td = [[sum((Tt[a, b, c]*dI[a] for a in range(n)), iv.mpf(0)) for c in range(n)] for b in range(n)]
    B_ = iv.sqrt(sum((x*x for r in Td for x in r), iv.mpf(0)))
    E_ = iv.sqrt(sum((x*x for x in Tt.ravel()), iv.mpf(0)))
    if os.environ.get('SPEC', '1') == '1':
        # rigorous spectral bounds: |T(d,y,y)| <= ||Td||_2 |y|^2 ; |T(y,y,y)| <= ||T_(1)||_2 |y|^3  (T_(1): n x n^2 unfolding)
        def spec_ub(rowsM):
            Mf = np.array([[F_(x) for x in r] for r in rowsM]); lam_ = float(np.linalg.norm(Mf, 2))**2*1.001 + 1e-30
            MM = [[sum((rowsM[a][k]*rowsM[b][k] for k in range(len(rowsM[0]))), iv.mpf(0)) for b in range(len(rowsM))] for a in range(len(rowsM))]
            assert chol_pd([[(iv.mpf(lam_) if a == b else iv.mpf(0)) - MM[a][b] for b in range(len(rowsM))] for a in range(len(rowsM))]), 'spec cert failed'
            return iv.sqrt(iv.mpf(lam_))
        B_ = min(B_, spec_ub([[Td[b][c] for c in range(n)] for b in range(n)]), key=lambda x: x.b)
        E_ = min(E_, spec_ub([[Tt[a, b, c] for b in range(n) for c in range(n)] for a in range(n)]), key=lambda x: x.b)
    if os.environ.get('DUMP'):
        np.savez(os.environ['DUMP'], S=Sm, T=np.array([[[F_(Tt[a, b, c]) for c in range(n)] for b in range(n)] for a in range(n)]), d=d)
    log('mu0', mu0, 'mu1', mu1f, 'eps', eps, 'ddd', ddd, 'a', A_, 'b', B_, 'e', E_)
    # remainder data
    V, C, data = E.chart(); rws = E.rows()
    nst = [ivsqrt_up(sum((x.iv()**2 for x in d_['n']), iv.mpf(0))) for d_ in data]
    t1n = [ivsqrt_up(sum((x.iv()**2 for x in d_['t1']), iv.mpf(0))) for d_ in data]
    t2n = [ivsqrt_up(sum((x.iv()**2 for x in d_['t2']), iv.mpf(0))) for d_ in data]
    Krow = [math.sqrt(sum(x*x for x in K[k]))*(1+1e-12) for k in range(24)]
    def rem(Z):
        # upper bound of |F - P3| for |zt| <= Z.  Along a ray phi(t)=F(t z): phi'''' = sum_k Lam_k g_k'''' + 4 Lam_k' g_k'''.
        # g_k = sgn N_p(t).exp(t w_q)u_k(R*+t r): |g^(j)| <= |N| m^j + j|nu| m^(j-1), m = |w_q|+|r| (q = square of the vertex).
        # Aggregate per square: sum_q A_q (x_q + rbar)^j <= A_max (||x||_j + 4^(1/j) rbar)^j <= A_max (Z + 4^(1/j) rbar)^j,
        # since sum_q x_q^2 <= Z^2 (x_0 = 0 for the gauge square), Minkowski in l_j and ||x||_j <= ||x||_2 for j >= 2.
        Z = iv.mpf(Z); rbar = Z/wr; nu_b = [nst[p]*Z/beta for p in range(6)]
        A4 = [iv.mpf(0)]*4; B3 = [iv.mpf(0)]*4; B2 = [iv.mpf(0)]*4
        for k, (p, q, kk, sg) in enumerate(rws):
            Lb = lamI[k] + Krow[k]*Z; Kz = Krow[k]*Z; N = nst[p] + nu_b[p]
            A4[q] += Lb*N; B3[q] += Lb*4*nu_b[p] + 4*Kz*N; B2[q] += 4*Kz*3*nu_b[p]
        mx = lambda L: max(L, key=lambda x: x.b)
        M = lambda j: (Z + iv.mpf(4)**(iv.mpf(1)/j)*rbar)**j
        s = mx(A4)*M(4) + mx(B3)*M(3) + mx(B2)*M(2)
        return s/24
    # ---- flex-aware remainder: along z = rho*(s1*d + y1), |y1| = q1, block norms |z_B| <= rho*(|s1| |d_B| + q1)
    dB_w = [iv.mpf(0)] + [iv.sqrt(sum((dI[3*(q-1)+i]**2 for i in range(3)), iv.mpf(0))) for q in (1, 2, 3)]
    dB_r = abs(dI[9]); dB_n = [iv.sqrt(dI[10+2*p]**2 + dI[11+2*p]**2) for p in range(6)]
    Kd = [abs(sum((iv.mpf(K[k, c])*dI[c] for c in range(n)), iv.mpf(0))) for k in range(24)]   # = c*|G_k d| ~ 0 (flex in ker G)
    def rem_dir(Z, s1, q1):
        # same Leibniz bound as rem(), but each contact k is charged its own block sizes in this direction
        Z = iv.mpf(Z); s1 = abs(s1); tot = iv.mpf(0)
        for k, (p, q, kk, sg) in enumerate(rws):
            m = Z*(s1*dB_w[q] + q1) + Z*(s1*dB_r + q1)/wr
            nu = nst[p]*Z*(s1*dB_n[p] + q1)/beta; N = nst[p] + nu
            Kz = Z*(s1*Kd[k] + q1*Krow[k]); Lb = lamI[k] + Kz
            tot += Lb*(N*m**4 + 4*nu*m**3) + 4*Kz*(N*m**3 + 3*nu*m**2)
        return iv.mpf(tot.b)/24
    if D4:
        # quartic part of F: sum lam_k g4_k - sum (K z)_k g3_k ; as float tensor + rigorous error via interval coefficients
        import collections
        Q4 = collections.defaultdict(lambda: iv.mpf(0))
        def addq(idx, v):
            P = set(itertools.permutations(idx)); w = v/len(P)
            for x in P: Q4[x] += w
        for k in range(24):
            for m, v in Fk[k].items(): addq(m, lamI[k]*v)
            for m, v in Tk[k].items():
                for a in range(n):
                    if K[k, a] != 0: addq((a,) + m, -iv.mpf(K[k, a])*v)
        if NOR:
            for key in list(Q4):
                if 9 in key: del Q4[key]
        # rigorous scalar pieces for z = s d + y (|y| = q): Q(z) = s^4 q4d + 4 s^3 Q(d,d,d,y) + 6 s^2 Q(d,d,y,y) + 4 s Q(d,y,y,y) + Q(y,y,y,y)
        def contract(nd):
            out = collections.defaultdict(lambda: iv.mpf(0))
            for key, v in Q4.items():
                c = v
                for t in key[:nd]: c = c*dI[t]
                out[key[nd:]] += c
            return out
        C4 = contract(4); C3 = contract(3); C2 = contract(2); C1 = contract(1)
        q4d = C4[()]
        a4 = iv.sqrt(sum((x*x for x in C3.values()), iv.mpf(0)))
        def opnorm(entries, rows_of, cols_of):
            # ||M||_2 <= min(Frobenius, sqrt(||M||_1 ||M||_inf))  (rigorous, interval)
            fro = iv.sqrt(sum((x*x for x in entries.values()), iv.mpf(0)))
            rs = collections.defaultdict(lambda: iv.mpf(0)); cs = collections.defaultdict(lambda: iv.mpf(0))
            for key, v in entries.items(): rs[rows_of(key)] += abs(v); cs[cols_of(key)] += abs(v)
            hy = iv.sqrt(max(rs.values(), key=lambda x: x.b)*max(cs.values(), key=lambda x: x.b))
            return min(fro, hy, key=lambda x: x.b)
        b4 = opnorm(C2, lambda k: k[0], lambda k: k[1])
        c4 = opnorm(C1, lambda k: k[0], lambda k: k[1:])
        e4 = opnorm(Q4, lambda k: k[:2], lambda k: k[2:])
        log('quartic: q4d', q4d, 'a4', a4, 'b4', b4, 'c4', c4, 'e4', e4, '%.0fs' % (time.time()-t0))
    def rem5(Z):
        Z = iv.mpf(Z); rbar = Z/wr; nu_b = [nst[p]*Z/beta for p in range(6)]
        A5 = [iv.mpf(0)]*4; B4 = [iv.mpf(0)]*4; B3 = [iv.mpf(0)]*4
        for k, (p, q, kk, sg) in enumerate(rws):
            Lb = lamI[k] + Krow[k]*Z; Kz = Krow[k]*Z; N = nst[p] + nu_b[p]
            # phi^(5) = sum Lam g^(5) + 5 Lam' g^(4);  |g^(j)| <= N m^j + j nu m^(j-1)
            A5[q] += Lb*N; B4[q] += Lb*5*nu_b[p] + 5*Kz*N; B3[q] += 5*Kz*4*nu_b[p]
        mx = lambda L: max(L, key=lambda x: x.b)
        M = lambda j: (Z + iv.mpf(4)**(iv.mpf(1)/j)*rbar)**j
        return (mx(A5)*M(5) + mx(B4)*M(4) + mx(B3)*M(3))/120
    CS = os.environ.get('CS', '0') == '1'
    Gn = [ivsqrt_up(sum((G[k, c]**2 for c in range(n) if not (NOR and c == 9)), iv.mpf(0))) for k in range(24)]
    def extra(Z):
        # Contact split: certificate Phi = sum_k max(Lam_k,0) g_k (valid: Lam>=0 on used terms, g>=0 feasible).
        # Phi = F + sum_{Lam_k<0} |Lam_k| g_k <= F + sum_k max(0, |K_k|Z - lam_k) * gmax_k(Z).
        # gmax_k: |g_k(z)| <= |G_k| Z + sup|g''|/2, |g''| <= N m^2 + 2 nu m (same ray bounds as rem()).
        Zi = iv.mpf(Z); rbar = Zi/wr; tot = iv.mpf(0); cases = []
        for k, (p, q, kk, sg) in enumerate(rws):
            neg = Krow[k]*Zi - lamI[k]
            if neg.b <= 0: continue
            nu = nst[p]*Zi/beta; N = nst[p] + nu; m = Zi + 2*rbar
            gmax = Gn[k]*Zi + (N*m**2 + 2*nu*m)/2
            tot += iv.mpf([0, neg.b])*gmax; cases.append(k)
        return tot, cases
    def check(Z):
        if CS:
            EX, _ = extra(Z); EX = EX/(iv.mpf(Z)**2)
            if os.environ.get("NOEX"): EX = iv.mpf(0)  # diagnostic only, NOT sound
        else:
            EX = iv.mpf(0)
            if any(lof(lamI[k]) - Krow[k]*Z <= 0 for k in range(24)): return False
        R4 = rem(Z)/(iv.mpf(Z)**2)
        if D4: R5 = rem5(Z)
        NT = NTH
        for i in range(NT):
            th = iv.mpf([math.pi/2*i/NT, math.pi/2*(i+1)/NT]); cs, sn = iv.cos(th), iv.sin(th)
            # z = s d + y with s = cs*rho/sqrt(dd) , q = sn*rho  (|z|^2 = s^2 dd + q^2 = rho^2)
            s1 = cs/iv.sqrt(dd); q1 = sn
            Qd = -mu0*dd*s1**2 + 2*eps*s1*q1 - mu1f*q1**2
            Cb = ddd*s1**3 + 3*A_*s1**2*q1 + 3*B_*s1*q1**2 + E_*q1**3
            ub = Qd.b + Z*max(Cb.b, 0) + R4.b + EX.b
            if not ub < 0 and D4:
                Qb = q4d*s1**4 + 4*a4*abs(s1)**3*q1 + 6*b4*s1**2*q1**2 + 4*c4*abs(s1)*q1**3 + e4*q1**4
                ub = Qd.b + Z*max(Cb.b, 0) + (iv.mpf(Z)**2*Qb).b + (R5/(iv.mpf(Z)**2)).b + EX.b
            if not ub < 0: ub = Qd.b + Z*max(Cb.b, 0) + (rem_dir(Z, s1, q1)/(iv.mpf(Z)**2)).b + EX.b
            if not ub < 0: return False
        return True
    lo, hi = 0.0, (0.6 if D4 else 0.1)
    for _ in range(18):
        mid = (lo+hi)/2; lo, hi = (mid, hi) if check(mid) else (lo, mid)
    Z = lo; assert check(Z)
    if CS: log('split contacts at Z:', extra(Z)[1], 'lam:', [round(lof(lamI[k]),5) for k in extra(Z)[1]])
    log('certified Z = %.6f rad' % Z, ' %.0fs' % (time.time()-t0))
    out = dict(c_mult=str(C_MULT), free_multipliers={str(k): str(v) for k, v in fv.items()},
               lam=[[lof(x), upf(x)] for x in lamI], lam_min=min(lof(x) for x in lamI),
               mu0=[lof(mu0), upf(mu0)], mu1=mu1f, eps=upf(eps), ddd=upf(ddd), a=upf(A_), b=upf(B_), e=upf(E_),
               rem_at_Z=upf(rem(Z)), Z=Z, beta=beta, wr=wr, K_row_norm_max=max(Krow),
               flex_dir=d.tolist())
    return out, data, V, C

# ---------- normal-localisation lemma ----------
def gamma_pair(V, data, p):
    """min over in-plane unit m of max(max_i m.x_i, max_j -m.x_j) over active candidate points (rigorous lower bound)."""
    d_ = data[p]; i, j = d_['pair']; nI = [x.iv() for x in d_['n']]; nn = iv.sqrt(sum((x*x for x in nI), iv.mpf(0)))
    nh = [x/nn for x in nI]
    t1 = [x.iv() for x in d_['t1']]; t1n = iv.sqrt(sum((x*x for x in t1), iv.mpf(0))); e1 = [x/t1n for x in t1]
    e2 = [nh[1]*e1[2]-nh[2]*e1[1], nh[2]*e1[0]-nh[0]*e1[2], nh[0]*e1[1]-nh[1]*e1[0]]
    pts = [(-1 if q == i else 1, [x.iv() for x in V[q][k]]) for q, k in d_['act']]
    co = [(sg, sum((a*b for a, b in zip(e1, x)), iv.mpf(0)), sum((a*b for a, b in zip(e2, x)), iv.mpf(0))) for sg, x in pts]
    NG = 4000; best = 1e9; twopi = 2*iv.pi
    for t in range(NG):
        th = iv.mpf([t, t+1])*twopi/NG; c, s = iv.cos(th), iv.sin(th)
        val = max(float((-sg*(c*x + s*y)).a) for sg, x, y in co)   # rigorous lower bound of max_pt coeff on this arc
        best = min(best, val)
    return best*(1-1e-12) - 1e-300

def normal_lemma(V, data, out, beta=1.0, wr=1.0):
    gam = [gamma_pair(V, data, p) for p in range(6)]
    t1n = [math.sqrt(sum(float(x)**2 for x in d_['t1'])) for d_ in data]; t2n = [math.sqrt(sum(float(x)**2 for x in d_['t2'])) for d_ in data]
    nst = [math.sqrt(sum(float(x)**2 for x in d_['n'])) for d_ in data]
    # inactive margin (unit normal): min |n^.x| over inactive vertices
    marg = []
    for p, d_ in enumerate(data):
        i, j = d_['pair']; nh = np.array([float(x) for x in d_['n']])/nst[p]
        marg.append(min(abs(nh@np.array([float(x) for x in V[q][k]])) for q in (i, j) for k in range(4) if (q, k) not in d_['act']))
    Z = out['Z']; r0 = 0.0 if NOR else 1e-6
    def zbound(rho):
        tot = 3*rho**2 + (wr*r0)**2
        for p, d_ in enumerate(data):
            i, j = d_['pair']; dl = max((rho if i > 0 else 0.0), rho) + r0
            sphi = dl/gam[p]*(1+1e-12)                          # |sin phi| * gamma <= max vertex displacement
            if sphi >= 0.5 or dl + sphi >= marg[p]*math.sqrt(1-sphi**2)*0.99: return float('inf')   # excludes n near -n*
            tphi = sphi/math.sqrt(1-sphi**2)
            ab2 = (beta*tphi)**2*(1+1e-12)                       # weighted normal coords: |zt_ab| = beta*tan(phi)
            tot += ab2
        return math.sqrt(tot)
    lo, hi = 0.0, Z
    for _ in range(50):
        mid = (lo+hi)/2; lo, hi = (mid, hi) if zbound(mid) <= Z*(1-1e-9) else (lo, mid)
    return dict(gamma=gam, inactive_margin=marg, r0=r0, rho_w=lo, rho_w_deg=math.degrees(lo), zbound_at_rho=zbound(lo))

if __name__ == '__main__':
    lam_lp = np.load(sys.argv[1]) if len(sys.argv) > 1 else None
    beta = float(sys.argv[2]) if len(sys.argv) > 2 else 1.0; wr = float(sys.argv[3]) if len(sys.argv) > 3 else 1.0
    out, data, V, C = main(lam_lp, beta, wr)
    nl = normal_lemma(V, data, out, beta, wr); out['normal_lemma'] = nl
    log(json.dumps({k: v for k, v in out.items() if k not in ('lam', 'flex_dir')}, indent=1))
    json.dump(out, open(sys.argv[4] if len(sys.argv) > 4 else 'n4_local_iv.json', 'w'), indent=1)
