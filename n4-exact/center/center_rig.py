# STEP 1: fully rigorous centre certificate (exact K arithmetic + mpmath interval + exact rationals; no float slack).
# Imports center_iv.py (exact candidate, contacts, exact J, exact lam with J^T lam = 0, interval tensors T2, T3).
# Every bound below is an mpmath interval / exact Fraction computation; floats are used only to PROPOSE mu, s, rho.
import os as _os
HERE = _os.path.dirname(_os.path.abspath(__file__)); TOP = _os.path.dirname(HERE); REPO = _os.path.dirname(TOP)
import sys, json, itertools, time
sys.path.insert(0, HERE)
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import center_iv as CI
from fractions import Fraction as Fr
from mpmath import iv, mpf, mp
import numpy as np
iv.prec = 100
m = CI.m; lam = CI.lam_iv; T2 = CI.T2; T3 = CI.T3; JI = CI.JI; nI = CI.nI; PI = CI.PI; rows = CI.rows
from mpmath.libmp import to_rational
def _q(t): p, q = to_rational(t); return Fr(int(p), int(q))
def lo(x): return _q(x._mpi_[0])     # exact rational lower endpoint of an mpmath interval
def hi(x): return _q(x._mpi_[1])
def ivF(q): return iv.mpf(q.numerator)/q.denominator   # enclosure of a rational
def ldl_pd(M):
    """exact: is the symmetric rational matrix M positive definite?"""
    n = len(M); A = [r[:] for r in M]
    for k in range(n):
        if A[k][k] <= 0: return False
        for i in range(k+1, n):
            f = A[i][k]/A[k][k]
            for j in range(k+1, n): A[i][j] -= f*A[k][j]
    return True
def mid_rad(Mi):
    """interval matrix -> (exact rational midpoint, exact rational radius-Frobenius^2)"""
    n = len(Mi); Mm = [[None]*n for _ in range(n)]; fr2 = Fr(0)
    for a in range(n):
        for b in range(n):
            l, h = lo(Mi[a][b]), hi(Mi[a][b]); Mm[a][b] = (l + h)/2; fr2 += ((h - l)/2)**2
    return Mm, fr2
def sqrt_up(q):     # rational upper bound of sqrt(q)
    s = iv.sqrt(ivF(q)); return hi(s)
def lmax_bound(Mi, sign=1):
    """rigorous upper bound of lambda_max(sign*M) over the interval matrix: mu with (mu - f) I - sign*Mmid > 0 exactly."""
    Mm, fr2 = mid_rad(Mi); n = len(Mm); f = sqrt_up(fr2)
    S = [[sign*Mm[a][b] for b in range(n)] for a in range(n)]
    w = np.linalg.eigvalsh(np.array([[float(x) for x in r] for r in S]))[-1]
    mu = Fr(w).limit_denominator(10**12) + Fr(1, 10**9)
    while not ldl_pd([[(mu - f)*(1 if a == b else 0) - S[a][b] for b in range(n)] for a in range(n)]): mu += Fr(1, 10**7)
    return mu
SQ2 = iv.sqrt(iv.mpf(2))
Lm = [iv.mpf(1) if 0 in (r['i'], r['j']) else SQ2 for r in rows]          # |u_i| + |u_j| <= Lm |u|
Jn = [iv.sqrt(sum(JI[k][a]**2 for a in range(9))) for k in range(m)]      # |J_m|
nP = [iv.sqrt(sum(x*x for x in nI[k]))*iv.sqrt(sum(x*x for x in PI[k])) for k in range(m)]
wedge = CI.wedge                                                         # interval of min normalized margin
def certify(c, verbose=True):
    cI = ivF(c)
    # quadratic form matrix M = sum lam T2 - c J^T J  (interval entries)
    M = [[sum((lam[k]*T2[k, a, b] for k in range(m)), iv.mpf(0)) - cI*sum((JI[k][a]*JI[k][b] for k in range(m)), iv.mpf(0)) for b in range(9)] for a in range(9)]
    qmax = lmax_bound(M)
    # cubic tensor C_abc = sum lam T3_abc - c * sym_abc( sum_m J_ma T2_m,bc )
    X = [[[sum((JI[k][a]*T2[k, b, cc] for k in range(m)), iv.mpf(0)) for cc in range(9)] for b in range(9)] for a in range(9)]
    s2 = Fr(0)
    for a in range(9):
        Ca = [[sum((lam[k]*T3[k, a, b, cc] for k in range(m)), iv.mpf(0)) - cI*(X[a][b][cc] + X[b][a][cc] + X[cc][b][a])/3 for cc in range(9)] for b in range(9)]
        s = max(lmax_bound(Ca, 1), lmax_bound(Ca, -1))      # ||C_a||_2 over the interval slice
        s2 += s*s
    cmax = sqrt_up(s2)                                      # |C(u)| <= sqrt(sum_a ||C_a||^2) for |u| = 1
    def conds(rho):
        r = ivF(rho)
        B4 = sum((lam[k]*nP[k]*Lm[k]**4*iv.exp(r*Lm[k])/24 + cI*Jn[k]*nP[k]*Lm[k]**3*iv.exp(r*Lm[k])/6 for k in range(m)), iv.mpf(0))
        phi = ivF(qmax) + r*ivF(cmax) + r*r*B4
        lamok = all((lam[k] - cI*r*Jn[k]).a > 0 for k in range(m))
        wedok = all((wedge[k] - Lm[k]*r).a > 0 for k in range(m))
        return phi.b < 0 and lamok and wedok and lo(lam[0]) > 0, phi, B4
    lo_, hi_ = Fr(0), Fr(1, 5)
    for _ in range(40):
        md = (lo_ + hi_)/2
        if conds(md)[0]: lo_ = md
        else: hi_ = md
    rho = Fr(int(lo_*10**6), 10**6)                         # round down to 6 decimals
    ok, phi, B4 = conds(rho)
    if not ok: print('FAIL at rho', rho, 'qmax', float(qmax), 'cmax', float(cmax), 'phi', phi); return Fr(0), {}
    if verbose: print('c=%s qmax<=%.6f cmax<=%.5f B4<=%.4f phi(rho)<=%.3e rho_cert=%s' % (c, float(qmax), float(cmax), float(B4.b), float(phi.b), rho))
    return rho, dict(c=str(c), qmax=str(qmax), cmax=str(cmax), rho=str(rho), phi_hi=float(phi.b))
t0 = time.time()
assert all(x.a > 0 for x in lam)
assert lo(iv.mpf(1)/3) < Fr(1, 3) < hi(iv.mpf(1)/3)
print('lam > 0 (interval) for all 24 contacts; min lam_lo = %.6f' % min(float(x.a) for x in lam))
print('wedge margins (normalized, interval lower): min %.6f' % min(float(w.a) for w in wedge))
print('full-edge contacts:', [(r['i'], r['j'], str(r['t'])) for r in rows if r['full']])
best = None
for c in [Fr(9, 10), Fr(1), Fr(11, 10)]:
    rho, info = certify(c)
    if best is None or rho > best[0]: best = (rho, info)
print('RIGOROUS rho_cert (Euclidean body norm) =', best[0], '=', float(best[0]), ' secs %.1f' % (time.time() - t0))
json.dump(best[1], open(_os.path.join(HERE, 'center_rig.json'), 'w'), indent=1)
