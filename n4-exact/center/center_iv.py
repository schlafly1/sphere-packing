# Rigorous (exact + interval) setup of the N=6-style centre certificate for N=4, no separating normals.
# Exact: candidate vertices in K = Q(sqrt2, sqrt tau) (programs/squares/n4_exact.py), contact points with rational t,
#        unnormalized inward normals n = v_e x v_{e+1} (in K), Jacobian J (in K), multipliers lam (in K) with J^T lam = 0
#        exactly, h_m(0) = 0 exactly.
# Interval (mpmath.iv, 100 bits): tensors T2, T3 of the exact Taylor series of h_m(t u), norms, wedge margins.
import os as _os
HERE = _os.path.dirname(_os.path.abspath(__file__)); TOP = _os.path.dirname(HERE); REPO = _os.path.dirname(TOP)
import sys, json, itertools, pickle, time
sys.path.insert(0, _os.path.join(REPO, 'programs', 'squares')); sys.path.insert(0, HERE)
import numpy as np
from fractions import Fraction as Fr
import n4_exact as E
from mpmath import iv, mpf
from scipy.optimize import linprog
iv.prec = 100
V = E.candidate()                      # V[q][k] : list of 3 K elements
Vf = [[np.array([float(x) for x in v]) for v in sq] for sq in V]
import cand
assert max(np.abs(np.array(Vf[q]) - cand.V[q]).max() for q in range(4)) < 1e-14, 'vertex order mismatch'
def kiv(x): return x.iv()
def normal(q, e):                      # inward (unnormalized) normal of edge e of square q, in K
    n = E.cross(V[q][e], V[q][(e+1) % 4]); c = sum(Vf[q]); s = float(E.dot(n, [E.K(Fr(0))]*0 + V[q][(e+2) % 4]))
    return n if s > 0 else [-x for x in n]
def contacts(tfull=(Fr(3, 10), Fr(7, 10)), tslide=(Fr(0), Fr(1, 5))):
    out = []
    for i in range(4):
        for j in range(4):
            if i == j: continue
            full = {i, j} in ({0, 2}, {1, 3})
            for e in range(4):
                n = normal(j, e); nf = np.array([float(x) for x in n])
                on = [p for p in range(4) if abs(nf @ Vf[i][p]) < 1e-12]
                if len(on) != 2: continue
                assert all(E.dot(n, V[i][p]).is_zero() for p in on)
                A, B = on
                if (B - A) % 4 != 1: A, B = B, A
                Nj = [np.array([float(x) for x in normal(j, ee)]) for ee in range(4)]
                mA = min(Nj[ee] @ Vf[i][A] for ee in range(4) if ee != e); mB = min(Nj[ee] @ Vf[i][B] for ee in range(4) if ee != e)
                if not full and mB > mA: A, B = B, A
                for t in (tfull if full else tslide): out.append((i, j, e, A, B, t, full))
    return out
C = contacts()
rows = []
for (i, j, e, A, B, t, full) in C:
    P = [(1 - t)*a + t*b for a, b in zip(V[i][A], V[i][B])]
    n = normal(j, e)
    assert E.dot(n, P).is_zero()
    rows.append(dict(i=i, j=j, e=e, A=A, B=B, t=t, full=full, n=n, P=P))
m = len(rows); print('contacts', m, 'full-edge', sum(r['full'] for r in rows))
# exact Jacobian of h = -(E_j n).(E_i P): i-block -(P x n), j-block +(P x n)
J = [[E.K(0)]*9 for _ in range(m)]
for k, r in enumerate(rows):
    v = E.cross(r['P'], r['n'])
    if r['i'] > 0:
        for a in range(3): J[k][3*(r['i']-1)+a] = J[k][3*(r['i']-1)+a] - v[a]
    if r['j'] > 0:
        for a in range(3): J[k][3*(r['j']-1)+a] = J[k][3*(r['j']-1)+a] + v[a]
Jf = np.array([[float(x) for x in row] for row in J])
nPf = np.array([np.linalg.norm([float(x) for x in r['n']])*np.linalg.norm([float(x) for x in r['P']]) for r in rows])
# float LP for lam (sum lam*nP = 1 normalisation), maximize min lam*nP and flex curvature ~ as in center_cert2 (lam_w = 1)
_, sv, Vt = np.linalg.svd(Jf); d = Vt[-1]
print('J singular values', np.round(sv, 5))
def h2f(u):
    out = np.zeros(m)
    for k, r in enumerate(rows):
        n = np.array([float(x) for x in r['n']]); P = np.array([float(x) for x in r['P']])
        Aj = cand_hat(u, r['j']); Bi = cand_hat(u, r['i'])
        out[k] = -(n @ (Aj @ Aj/2) @ P*0 + 0) if False else 0
    return out
def hat(w): return np.array([[0, -w[2], w[1]], [w[2], 0, -w[0]], [-w[1], w[0], 0]])
def ser(u, kmax=3):
    """float Taylor coefficients of h_m(t u) (for the LP only)."""
    out = np.zeros((m, kmax+1))
    for k, r in enumerate(rows):
        n = np.array([float(x) for x in r['n']]); P = np.array([float(x) for x in r['P']])
        Aj = hat(u[3*(r['j']-1):3*r['j']]) if r['j'] > 0 else np.zeros((3, 3)); Bi = hat(u[3*(r['i']-1):3*r['i']]) if r['i'] > 0 else np.zeros((3, 3))
        L = [n]; R = [P]
        for q in range(1, kmax+1): L.append(Aj @ L[-1]/q); R.append(Bi @ R[-1]/q)
        for q in range(kmax+1): out[k, q] = -sum(L[a] @ R[q-a] for a in range(q+1))
    return out
h2d = ser(d)[:, 2]
cvec = np.zeros(m+1); cvec[-1] = -1
Aeq = np.hstack([np.vstack([Jf.T, nPf[None, :]]), np.zeros((10, 1))]); beq = np.zeros(10); beq[9] = 1
Aub = np.vstack([np.hstack([-np.diag(nPf), np.ones((m, 1))]), np.hstack([h2d[None, :], [[1.0]]])])
res = linprog(cvec, A_ub=Aub, b_ub=np.zeros(m+1), A_eq=Aeq, b_eq=beq, bounds=[(0, None)]*m+[(None, None)])
lamf = res.x[:m]; print('LP', res.status, 'min lam*nP', (lamf*nPf).min(), 'flex curv', lamf @ h2d)
# exact lam: choose 8 pivot columns of J^T (9 x m) with exact elimination; free values = rationals near lamf
JT = [[J[k][a] for k in range(m)] for a in range(9)]
def rank_pivots(M):
    M = [row[:] for row in M]; piv = []; r0 = 0; ncol = len(M[0])
    order = sorted(range(ncol), key=lambda c: -abs(float(lamf[c])))   # prefer large lam as pivots
    for c in order:
        pr = next((r for r in range(r0, len(M)) if not M[r][c].is_zero()), None)
        if pr is None: continue
        M[r0], M[pr] = M[pr], M[r0]; inv = M[r0][c].inv(); M[r0] = [x*inv for x in M[r0]]
        for r in range(len(M)):
            if r != r0 and not M[r][c].is_zero():
                f = M[r][c]; M[r] = [x - f*y for x, y in zip(M[r], M[r0])]
        piv.append(c); r0 += 1
        if r0 == len(M): break
    return piv, M, r0
t0 = time.time()
piv, RREF, rank = rank_pivots(JT)
print('exact rank of J', rank, 'pivots', piv, 'secs %.1f' % (time.time()-t0))
assert rank == 8
assert all(all(x.is_zero() for x in RREF[r]) for r in range(8, 9))
free = [c for c in range(m) if c not in piv]
lam = [None]*m
for c in free: lam[c] = E.K(Fr(lamf[c]).limit_denominator(10**6))
for r, c in enumerate(piv):
    lam[c] = -sum((RREF[r][f]*lam[f] for f in free), E.K(0))
# exact verification J^T lam = 0
resid = [sum((J[k][a]*lam[k] for k in range(m)), E.K(0)) for a in range(9)]
assert all(x.is_zero() for x in resid), 'J^T lam != 0'
lam_iv = [kiv(x) for x in lam]
print('exact J^T lam = 0 verified; min lam (interval lower) =', min(float(x.a) for x in lam_iv), ' min lam*nP', min(float(lam_iv[k].a)*nPf[k] for k in range(m)))
assert all(x.a > 0 for x in lam_iv)
pickle.dump(dict(rows=[{k: (v if k not in ('n', 'P') else [str(float(z)) for z in v]) for k, v in r.items()} for r in rows],
                 lam=[str(x) for x in lam_iv]), open(_os.path.join(HERE, 'center_iv_lam.pkl'), 'wb'))
# ---------- interval tensors -----------
nI = [[kiv(x) for x in r['n']] for r in rows]; PI = [[kiv(x) for x in r['P']] for r in rows]
def ihat(w): return [[iv.mpf(0), -w[2], w[1]], [w[2], iv.mpf(0), -w[0]], [-w[1], w[0], iv.mpf(0)]]
def imv(A, v): return [A[a][0]*v[0] + A[a][1]*v[1] + A[a][2]*v[2] for a in range(3)]
def iser(u, kmax):
    out = []
    for k, r in enumerate(rows):
        Z = [iv.mpf(0)]*3
        Aj = ihat(u[3*(r['j']-1):3*r['j']]) if r['j'] > 0 else ihat(Z); Bi = ihat(u[3*(r['i']-1):3*r['i']]) if r['i'] > 0 else ihat(Z)
        L = [nI[k]]; R = [PI[k]]
        for q in range(1, kmax+1): L.append([x/q for x in imv(Aj, L[-1])]); R.append([x/q for x in imv(Bi, R[-1])])
        out.append([-sum((L[a][0]*R[q-a][0] + L[a][1]*R[q-a][1] + L[a][2]*R[q-a][2] for a in range(q+1)), iv.mpf(0)) for q in range(kmax+1)])
    return out
Ie = [[iv.mpf(1) if a == b else iv.mpf(0) for a in range(9)] for b in range(9)]
def vadd(*vs): return [sum(x) for x in zip(*vs)]
def vneg(v): return [-x for x in v]
t0 = time.time()
T2 = np.empty((m, 9, 9), dtype=object); T3 = np.empty((m, 9, 9, 9), dtype=object)
cache = {}
def f(u, q):
    key = tuple(str(x) for x in u) + (q,)
    return iser(u, q)
for a in range(9):
    for b in range(a, 9):
        sp = iser(vadd(Ie[a], Ie[b]), 2); sm = iser(vadd(Ie[a], vneg(Ie[b])), 2)
        for k in range(m): T2[k, a, b] = T2[k, b, a] = (sp[k][2] - sm[k][2])/4
for a in range(9):
    for b in range(a, 9):
        for c in range(b, 9):
            s1 = iser(vadd(Ie[a], Ie[b], Ie[c]), 3); s2 = iser(vadd(Ie[a], Ie[b], vneg(Ie[c])), 3)
            s3 = iser(vadd(Ie[a], vneg(Ie[b]), Ie[c]), 3); s4 = iser(vadd(Ie[a], vneg(Ie[b]), vneg(Ie[c])), 3)
            for k in range(m):
                v = (s1[k][3] - s2[k][3] - s3[k][3] + s4[k][3])/24
                for p in set(itertools.permutations((a, b, c))): T3[k][p] = v
print('interval tensors secs %.1f' % (time.time()-t0))
# also verify h0 = 0 and h1 = J u exactly-consistent (sanity, float)
JI = [[kiv(x) for x in row] for row in J]
# wedge margins at 0 (normalized other normals, |P|): P strictly inside other 3 edges of j
wedge = []
for k, r in enumerate(rows):
    Pn = iv.sqrt(sum(x*x for x in PI[k]))
    mm = None
    for ee in range(4):
        if ee == r['e']: continue
        nn = [kiv(x) for x in normal(r['j'], ee)]; nl = iv.sqrt(sum(x*x for x in nn))
        val = sum(a*b for a, b in zip(nn, PI[k]))/(nl*Pn)
        mm = val if mm is None or val.a < mm.a else mm
    wedge.append(mm)
print('min wedge margin (cos-normalized) lower =', min(float(w.a) for w in wedge))
def lo(x): return float(x.a)
def hi(x): return float(x.b)
out = dict(m=m, lam_lo=[lo(x) for x in lam_iv], lam_hi=[hi(x) for x in lam_iv],
           T2_lo=[[[lo(T2[k, a, b]) for b in range(9)] for a in range(9)] for k in range(m)],
           T2_hi=[[[hi(T2[k, a, b]) for b in range(9)] for a in range(9)] for k in range(m)],
           T3_lo=np.vectorize(lambda x: lo(x))(T3).tolist(), T3_hi=np.vectorize(lambda x: hi(x))(T3).tolist(),
           J_lo=[[lo(x) for x in row] for row in JI], J_hi=[[hi(x) for x in row] for row in JI],
           nP_hi=[hi(iv.sqrt(sum(x*x for x in nI[k]))*iv.sqrt(sum(x*x for x in PI[k]))) for k in range(m)],
           wedge_lo=[lo(w) for w in wedge], P_hi=[hi(iv.sqrt(sum(x*x for x in PI[k]))) for k in range(m)],
           ij=[(r['i'], r['j']) for r in rows], full=[r['full'] for r in rows], t=[str(r['t']) for r in rows], d=d.tolist())
json.dump(out, open(_os.path.join(HERE, 'center_iv_data.json'), 'w'))
print('saved center_iv_data.json')
