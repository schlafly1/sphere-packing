#!/usr/bin/env python3
"""psatz.py - rigorous (arb) version of n6_local.py's Positivstellensatz box certificate.

Claim certified for a box B(w) = {x in R^15 : |x_j| <= w_j}:
  if x in B(w) and g_m(x) >= 0 for all 18 active incidences m, then x = 0.
Method: F(x) = sum_m Lambda_m(x) g_m(x), Lambda(x) = lam + K0 x, with lam an EXACT positive vector of ker J^T
(enclosed by an interval linear solve; exactness of rank J = 14 is the paper lemma 'symmetric flex', see README),
K0 a float matrix (any matrix is allowed; it is chosen as in n6_local.py so the quadratic part is ~ diag(kappa/2, gamma)).
On B(w): Lambda > 0, so F >= 0 at a packing; and -F(x) >= A s^2 - 2 B |s||e| + C |e|^2 with x = s d + e, e _|_ d,
A, C > 0, AC > B^2, so -F > 0 unless x = 0.  Every quantity is an arb ball; spectral norms and the transverse
eigenvalue bound are proved by interval Cholesky factorizations."""
import sys, json, pickle, itertools, time, math
sys.dont_write_bytecode = True
import numpy as np
from flint import arb, arb_mat, ctx
ctx.prec = 200
t0 = time.time()
F = pickle.load(open('frames.pkl', 'rb'))
inc, act = F['inc'], F['act']
NV, NM = 15, 18
Ja = [[arb(x) for x in r] for r in F['J']]
Ha = [[[arb(x) for x in r] for r in Hm] for Hm in F['H']]
Ca = [{k: arb(v) for k, v in Cm.items()} for Cm in F['C']]
sin_a = arb(F['sin_a'])
Jf = np.array([[float(x.mid()) for x in r] for r in Ja]); Hf = np.array([[[float(x.mid()) for x in r] for r in Hm] for Hm in Ha])
Cf = np.zeros((NM, NV, NV, NV))
for m in range(NM):
    for k, v in Ca[m].items(): Cf[m][k] = float(v.mid())

# ---------- float construction of lam0, d, K0 (as n6_local.py) ----------
u_svd, s_svd, vt_svd = np.linalg.svd(Jf)
d_null = vt_svd[-1]; d_null = d_null if d_null[0] >= 0 else -d_null
B_orb = np.zeros((NM, 3))
for m, (i, p, j, a) in enumerate(inc): B_orb[m, p] = 1.0
_, s_orb, vt_orb = np.linalg.svd(Jf.T @ B_orb); w_orb = vt_orb[-1]; w_orb = w_orb if w_orb[0] >= 0 else -w_orb
lam0 = B_orb @ w_orb; lam0 = lam0 / lam0.sum()
L_xx = np.einsum('m,mij->ij', lam0, Hf); kappa = float(-(d_null @ L_xx @ d_null))
P_null = np.outer(d_null, d_null); P_perp = np.eye(NV) - P_null
J_pinv_T = u_svd[:, :14] @ np.diag(1.0 / s_svd[:14]) @ vt_svd[:14, :]
U_cok = u_svd[:, 14:]
h_null_vec = np.einsum('mij,i,j->m', Hf, d_null, d_null)
u_cok = U_cok @ (U_cok.T @ h_null_vec); u_cok /= np.linalg.norm(u_cok)
H_cok = np.einsum('m,mij->ij', u_cok, Hf); h_cok_null = float(d_null @ H_cok @ d_null)
C_lam0 = np.einsum('m,mijk->ijk', lam0, Cf)
GAMMA = float(sys.argv[1]) if len(sys.argv) > 1 and not sys.argv[1].startswith('-') else 0.10
RHS = -P_perp @ L_xx @ P_null - 0.5 * P_perp @ L_xx @ P_perp - GAMMA * P_perp
K0_base = -(J_pinv_T @ RHS)
alpha_vec = -((1.0 / 3.0) * np.einsum('ijk,i,j->k', C_lam0, d_null, d_null) + (K0_base.T @ h_null_vec)) / h_cok_null
K0 = K0_base + np.outer(u_cok, alpha_vec)
print(f'float: rank gap s14={s_svd[13]:.6f} s15={s_svd[14]:.2e} kappa={kappa:.8f} min lam0={lam0.min():.6f}')

# ---------- exact lam in ker J^T (arb) ----------
import scipy.linalg as sla
_, _, piv = sla.qr(Jf.T, pivoting=True)            # columns of J^T = incidences
dep = sorted(piv[:14]); free = sorted(piv[14:])
_, _, pivr = sla.qr(Jf[dep, :], pivoting=True)     # rows of J^T (variables): choose 14 independent equations
rows = sorted(pivr[:14]); dropped = [r for r in range(NV) if r not in rows]
A = arb_mat([[Ja[m][r] for m in dep] for r in rows])
bvec = arb_mat([[-sum((Ja[m][r] * arb(float(lam0[m])) for m in free), arb(0))] for r in rows])
sol = A.solve(bvec)
lam = [None] * NM
for k, m in enumerate(dep): lam[m] = sol[k, 0]
for m in free: lam[m] = arb(float(lam0[m]))
resid = [sum((Ja[m][r] * lam[m] for m in range(NM)), arb(0)) for r in range(NV)]
assert all(x.contains(0) for x in resid)
lam_lower = min(float(x.lower()) for x in lam)
assert lam_lower > 0
lam_rad = max(float(x.rad()) for x in lam)
print(f'exact lam: min lower {lam_lower:.6f}, max radius {lam_rad:.1e}, free {free}, dropped eq {dropped}, '
      f'max |J^T lam| residual (all contain 0) {max(float(abs(x).upper()) for x in resid):.1e}')

# ---------- arb helpers ----------
def M_(X): return arb_mat([[x if isinstance(x, arb) else arb(float(x)) for x in r] for r in X])
def cholesky_pd(M):
    """True if the arb symmetric matrix M is certified positive definite (interval Cholesky succeeds)."""
    n = M.nrows(); Lc = [[arb(0)] * n for _ in range(n)]
    for j in range(n):
        s = M[j, j] - sum((Lc[j][k] * Lc[j][k] for k in range(j)), arb(0))
        if not s > 0: return False
        Lc[j][j] = s.sqrt()
        for i in range(j + 1, n):
            Lc[i][j] = (M[i, j] - sum((Lc[i][k] * Lc[j][k] for k in range(j)), arb(0))) / Lc[j][j]
    return True
def sym(M): return (M + M.transpose()) * arb(0.5)
def eye(n, s=1): return arb_mat([[arb(s) if i == j else arb(0) for j in range(n)] for i in range(n)])
def mid_np(M): return np.array([[float(M[i, j].mid()) for j in range(M.ncols())] for i in range(M.nrows())])
def specnorm_ub(M):
    """certified upper bound on ||M||_2 for symmetric arb M."""
    est = float(np.max(np.abs(np.linalg.eigvalsh(mid_np(M)))))
    for f in (1e-9, 1e-6, 1e-3):
        mu = arb(est * (1 + f) + 1e-14)
        if cholesky_pd(eye(M.nrows()) * mu - M) and cholesky_pd(eye(M.nrows()) * mu + M): return mu
    raise RuntimeError('specnorm')
def vnorm_ub(v): return sum((x * x for x in v), arb(0)).sqrt()

Jm = M_(Ja); K0m = M_(K0)
Lxx = arb_mat(NV, NV)
for m in range(NM): Lxx = Lxx + M_(Ha[m]) * lam[m]
Qm = sym(Lxx * arb(-0.5) + (K0m.transpose() * Jm) * arb(0.5) + (Jm.transpose() * K0m) * arb(0.5))
d = M_([[x] for x in d_null]); nd = (d.transpose() * d)[0, 0]
Pp = eye(NV) - (d * d.transpose()) * (1 / nd)
q_dd = (d.transpose() * Qm * d)[0, 0]
v_de = vnorm_ub([(Pp * Qm * d)[i, 0] for i in range(NV)])
PQP = Pp * Qm * Pp
Mq = sym(PQP + d * d.transpose())
est = float(np.min(np.linalg.eigvalsh(mid_np(Mq))))
mu_Q = None
for f in (1e-9, 1e-6, 1e-3, 1e-2):
    mu = arb(est * (1 - f))
    if cholesky_pd(Mq - eye(NV) * mu): mu_Q = mu; break
assert mu_Q is not None
# cubic matrices Cj (symmetrized) and per-incidence slices
C_lam = [[[sum((lam[m] * Ca[m].get((a, b, j), arb(0)) for m in range(NM) if (a, b, j) in Ca[m]), arb(0))
           for b in range(NV)] for a in range(NV)] for j in range(NV)]
Hm_ = [M_(Ha[m]) for m in range(NM)]
Cj = []
for j in range(NV):
    M = M_(C_lam[j]) * (arb(1) / 6)
    for m in range(NM): M = M + Hm_[m] * (arb(float(K0[m, j])) / 2)
    Cj.append(sym(M))
cj_dd = [abs((d.transpose() * Cj[j] * d)[0, 0]) for j in range(NV)]
cj_dp = [vnorm_ub([(Pp * Cj[j] * d)[i, 0] for i in range(NV)]) for j in range(NV)]
cj_pp = [specnorm_ub(sym(Pp * Cj[j] * Pp)) for j in range(NV)]
Cm_slices = {}
for m in range(NM):
    for j in act[m]:
        S = sym(M_([[Ca[m].get((a, b, j), arb(0)) for b in range(NV)] for a in range(NV)]))
        Cm_slices[(m, j)] = (abs((d.transpose() * S * d)[0, 0]),
                             vnorm_ub([(Pp * S * d)[i, 0] for i in range(NV)]),
                             specnorm_ub(sym(Pp * S * Pp)))
L1d = [sum((abs(arb(float(d_null[i]))) for i in act[m]), arb(0)) for m in range(NM)]
bestp = []
for m in range(NM):
    idx = act[m]; best = arb(0)
    for sg in itertools.product((-1, 1), repeat=len(idx)):
        s = arb_mat([[arb(sg[idx.index(i)]) if i in idx else arb(0)] for i in range(NV)])
        best = best.max(vnorm_ub([(Pp * s)[i, 0] for i in range(NV)]))
    bestp.append(best)
c4 = sin_a / 24
print(f'setup done {time.time()-t0:.1f}s: q_dd={q_dd.str(8)} (kappa/2={kappa/2:.8f}) mu_Q={mu_Q.str(8)} |P Q d|<={v_de.str(4)} '
      f'max|dCjd|={max(float(x.upper()) for x in cj_dd):.1e}')

def certify(w_deg):
    w = [arb(x) * arb.pi() / 180 for x in w_deg]
    lam_min = min(lam[m] - sum((abs(arb(float(K0[m, j]))) * w[j] for j in range(NV)), arb(0)) for m in range(NM))
    cub_dd = sum((w[j] * cj_dd[j] for j in range(NV)), arb(0))
    b_cub = sum((w[j] * cj_dp[j] for j in range(NV)), arb(0))
    c_cub = sum((w[j] * cj_pp[j] for j in range(NV)), arb(0))
    a_rem = b_rem = c_rem = arb(0)
    for m in range(NM):
        idx = act[m]
        L1x = sum((w[i] for i in idx), arb(0))
        kw = sum((abs(arb(float(K0[m, j]))) * w[j] for j in range(NV)), arb(0))
        lub = lam[m] + kw
        d3dd = sum((w[j] * Cm_slices[(m, j)][0] for j in idx), arb(0)) / 6
        d3dp = sum((w[j] * Cm_slices[(m, j)][1] for j in idx), arb(0)) / 6
        d3pp = sum((w[j] * Cm_slices[(m, j)][2] for j in idx), arb(0)) / 6
        a_rem += lub * c4 * L1x ** 2 * L1d[m] ** 2 + kw * d3dd
        b_rem += lub * c4 * L1x ** 2 * L1d[m] * bestp[m] + kw * d3dp
        c_rem += lub * c4 * L1x ** 2 * bestp[m] ** 2 + kw * d3pp
    A = q_dd - cub_dd - a_rem; B = v_de + b_cub + b_rem; Cc = mu_Q - c_cub - c_rem
    det = A * Cc - B * B
    ok = bool(lam_min > 0 and A > 0 and Cc > 0 and det > 0)
    f = lambda x: float(x.lower())
    return ok, dict(lam_min_lower=f(lam_min), A_lower=f(A), C_lower=f(Cc), B_upper=float(B.upper()), det_lower=f(det),
                    det_rel=f(det) / float((A * Cc).upper()), certified=ok)

if __name__ == '__main__':
    res = {}
    boxes = [(r, r) for r in (1.0, 2.0, 2.5, 2.75)] + [(2.5, c) for c in (2.4, 2.5, 2.55, 2.6)]
    for (r_, wc) in boxes:
        ok, c = certify([r_, r_, wc] * 5)
        res[f'ab{r_:.2f}_c{wc:.2f}'] = c
        print(f'  box |a|,|b|<={r_} deg, |c|<={wc} deg: {c}')
    json.dump(dict(gamma=GAMMA, kappa_float=kappa, q_dd=q_dd.str(15), mu_Q=mu_Q.str(15), lam=[x.str(20) for x in lam],
                   lam_free_indices=[int(x) for x in free], boxes=res, seconds=round(time.time() - t0, 1)),
              open(f'psatz_g{GAMMA}.json', 'w'), indent=1)
    np.savez(f'psatz_mult_g{GAMMA}.npz', K0=K0, d=d_null, lam0=lam0, lam_mid=np.array([float(x.mid()) for x in lam]))
    print('seconds', round(time.time() - t0, 1))
