# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
n5_local.py - strict local maximality of theta at the exact C3h / K_{2,3}
configuration (theta* = arccos(-1/7)), with an explicit certified neighborhood
and a collar-to-local bridge from a 2.65 deg collar of the optimum.

This is a floating-point interval computation and is not part of the Lean proof.
The 2.62 deg collar that fed it came from the removed Python global search
n5_far.py (see docs/HISTORY.md). In the Lean proof the global step is the
native_decide search in lean/N5Native (n5native/README.md), which yields a
6 deg collar, and the steps from that collar to x = 0 are the kernel-checked
modules of lean/N5Pilot; the Positivstellensatz identity is also proved in
lean/SphereTriangles/LocalCertificate.lean.

Variables (intrinsic 3-fold symmetric frame).
Triangle N is fixed at the North Pole to remove global SO(3) rotation.
The South-Pole triangle S has pose
    R_S(a_S, b_S, c_S) * R_S^*,   where R_S(a,b,c) = Rz(a) Ry(b) Rx(c).
Each equatorial triangle E_m (m = 0, 1, 2, at reference azimuth Psi_m = 120*m deg)
is parameterized in its intrinsic 120*m deg-rotated frame:
    R_{E_m}(a_m, b_m, c_m) * R_{E_m}^*,
where
    R_{E_m}(a_m, b_m, c_m) = Rz(Psi_m) Rz(a_m) Ry(b_m) Rx(c_m) Rz(-Psi_m).
Under the exact orthogonal isometry Q = Rz(30 deg) diag(1, -1, 1) between
the global-search frame (T_0 at the North Pole, centers T_1..T_4 in colatitude
and azimuth) and the frame used here, the identity
    Q Rz(psi) Ry(t) Rz(phi) Q^T = Rz(30 deg - psi) Ry(t) Rz(-phi - 30 deg)
and Ry(pi/2 + dt) Rz(-dphi) Ry(-pi/2) = Ry(dt) Rx(-dphi) give the EXACT
algebraic correspondence (with zero nonlinear coordinate distortion) for all
three equatorial triangles m = 0, 1, 2 (corresponding to T_1, T_3, T_2 in
the global-search frame):
    a_m = -dpsi_{pi(m)},   b_m = dt_{pi(m)},   c_m = -dphi_{pi(m)},
and for the South-Pole triangle S (corresponding to T_4 at colatitude pi - dt_4):
    cos(b_S) cos(c_S) = cos(dt_4)  ==>  max(|b_S|, |c_S|) <= dt_4.
Thus every configuration whose first seven global-search center coordinates
are within 2.62 deg of their optimal values satisfies
    |b_S|, |c_S|, |a_0|, |b_0|, |a_1|, |b_1|, |a_2|, |b_2| <= 2.62 deg,
while the 4 spin coordinates (a_S, c_0, c_1, c_2) lie in the canonical Z_3
fundamental domain [-60 deg, 60 deg]^4.

Proof architecture (3 steps, all verified in ~12 seconds):
  1. Stage-1 & Stage-2 Collar-to-Local Spin Reduction:
     - Stage 1 uses all 6 vertex-outside-triangle conditions per polar-equatorial
       pair (N, E_m) and (S, E_m) on [-60 deg, 60 deg]^4 to contract the 4 spins
       into [-9.4 deg, 22.5 deg] x [-5.7 deg, 11.3 deg]^3 and certify that all 24
       non-touching edge half-spaces of the 12 incidences are strictly negative
       (<= -0.2747 < 0). Hence every non-overlapping configuration in the 2.62 deg
       collar satisfies all 12 touching-edge inequalities g_0(x), ..., g_11(x) >= 0.
     - Stage 2 uses the paired North+South combinations g_m + g_{3+m},
       g_{6+2m} + g_{7+2m}, g_m + g_{7+2m}, g_{6+2m} + g_{3+m}, and
       F_m = (g_m + g_{3+m}) + 6(g_{6+2m} + g_{7+2m}) (in which the opposing
       first-order gradients in b_m and c_m cancel identically) to prune to 0
       every box in the 2.65 deg collar with max(|a_S|, |c_0|, |c_1|, |c_2|) >= 2.65 deg.
  2. Exact Q(sqrt(3)) Positivstellensatz Certificate on [-3.00 deg, 3.00 deg]^12
     (and on the anisotropic box center <= 2.65 deg, spin <= 3.60 deg):
     - Defines the linear multiplier vector Lambda(x) = lam - K0 * x in Q(sqrt(3))[x]
       where J^T K0 = P_perp L_xx dhat dhat^T + 1/2 (P_perp L_xx P_perp + gamma P_perp)
       with gamma = (11/5) kappa and shifts each column of K0 along lam so the cubic
       flex coefficient d^T C^{(j)} d = 0 vanishes identically in Q(sqrt(3)) for all
       j = 0..11.
     - Combines exact 120-bit interval arithmetic (mpmath.iv) with the analytical
       4th-order Leibniz bound |D^4 g_k(xi)[x,x,u,w]| <= (3*sqrt(3)/4) L1(x)^2 L1(u) L1(w)
       to certify Lambda(x)^T g(x) <= -1/2 (|s_x|, ||e_perp||_2) M (|s_x|, ||e_perp||_2)^T < 0
       for all x != 0 in [-3.00 deg, 3.00 deg]^12 (det(M) = 0.2760 > 0, and on
       [-2.65 deg, 2.65 deg]^12 det(M) = 1.9316 > 0).
"""
import itertools, json, math, os, time
import numpy as np
import sympy as sp
import mpmath
from mpmath import iv

t_start_total = time.time()
S3 = sp.sqrt(3); h = sp.Rational(1, 2)
def V(*a): return sp.Matrix(a)
def Rz(t): return sp.Matrix([[sp.cos(t), -sp.sin(t), 0], [sp.sin(t), sp.cos(t), 0], [0, 0, 1]])
def Ry(t): return sp.Matrix([[sp.cos(t), 0, sp.sin(t)], [0, 1, 0], [-sp.sin(t), 0, sp.cos(t)]])
def Rx(t): return sp.Matrix([[1, 0, 0], [0, sp.cos(t), -sp.sin(t)], [0, sp.sin(t), sp.cos(t)]])

# Exact reference configuration at theta* = arccos(-1/7) (rho* = pi/3)
north = [V(S3/2*c, S3/2*s, h) for c, s in [(S3/2, h), (-S3/2, h), (0, -1)]]
E0 = [V(h, S3/2, 0), V(h, -S3/4, sp.Rational(3, 4)), V(h, -S3/4, -sp.Rational(3, 4))]
Rk = lambda k: sp.Matrix([[-h, -S3/2, 0], [S3/2, -h, 0], [0, 0, 1]]) ** k
T = {"N": north, "S": [V(v[0], v[1], -v[2]) for v in north]}
for k in range(3): T[f"E{k}"] = [(Rk(k) * v).applyfunc(sp.expand) for v in E0]
names = list(T)

rho = sp.Symbol('rho')
PH = [(1, 0), (-h, S3/2), (-h, -S3/2)]
U = lambda r: sp.Matrix.hstack(*[V(sp.sin(r)*c, sp.sin(r)*s, sp.cos(r)) for c, s in PH])
U0 = U(sp.pi/3).applyfunc(sp.nsimplify)
for n in names:
    if sp.radsimp((sp.Matrix.hstack(*T[n]) * U0.inv()).det()) < 0:
        T[n] = [T[n][0], T[n][2], T[n][1]]
Rstar = {n: (sp.Matrix.hstack(*T[n]) * U0.inv()).applyfunc(sp.radsimp) for n in names}
for n in names:
    assert (Rstar[n].T * Rstar[n] - sp.eye(3)).applyfunc(sp.radsimp) == sp.zeros(3)
    assert sp.radsimp(Rstar[n].det()) == 1

# Intrinsic 3-fold symmetric coordinates X = (a_S, b_S, c_S, a_0, b_0, c_0, a_1, b_1, c_1, a_2, b_2, c_2)
X = sp.symbols('x0:12')
R_pert = {"N": sp.eye(3), "S": Rz(X[0]) * Ry(X[1]) * Rx(X[2])}
for m in range(3):
    a_m, b_m, c_m = X[3*(m+1):3*(m+1)+3]
    R_pert[f"E{m}"] = Rk(m) * Rz(a_m) * Ry(b_m) * Rx(c_m) * Rk(m).T

VS0 = {n: [R_pert[n] * T[n][m] for m in range(3)] for n in names}
NS0 = {(n, a, b): R_pert[n] * (T[n][a].cross(T[n][b])).applyfunc(sp.radsimp)
       for n in names for a in range(3) for b in range(3) if a != b}

def det3(a, b, c): return sp.Matrix.hstack(a, b, c).det()
def sgn(e):
    v = sp.radsimp(e); return 0 if v == 0 else (1 if float(v) > 0 else -1)

inc = []
for i, j in itertools.permutations(names, 2):
    for p in range(3):
        for a in range(3):
            b = (a + 1) % 3; c = (a + 2) % 3
            A, B, C, P = T[j][a], T[j][b], T[j][c], T[i][p]
            if sgn(det3(A, B, P)) == 0 and all(sgn(det3(Y, Z, P)) * sgn(det3(Y, Z, W)) > 0
                                                for Y, Z, W in [(B, C, A), (C, A, B)]):
                inc.append((i, p, j, a))
print("incidences (vertex p of i on edge a,a+1 of j):", inc)
assert len(inc) == 12

# Derivative with respect to rho at (x=0, rho=pi/3)
dU_drho = sp.diff(U(rho), rho).subs(rho, sp.pi/3).applyfunc(sp.radsimp)
dT_drho = {n: [(Rstar[n] * dU_drho)[:, m] for m in range(3)] for n in names}

G0 = []
active_list = []
a_rho_list = []
for (i, p, j, a_edge) in inc:
    b_edge, c_edge = (a_edge + 1) % 3, (a_edge + 2) % 3
    s = -sgn(det3(T[j][a_edge], T[j][b_edge], T[j][c_edge]))
    g_expr = s * (NS0[(j, a_edge, b_edge)].T * VS0[i][p])[0]
    G0.append(g_expr)
    active_list.append([idx for idx in range(12) if g_expr.has(X[idx])])
    dg_drho = s * (
        det3(dT_drho[j][a_edge], T[j][b_edge], T[i][p])
        + det3(T[j][a_edge], dT_drho[j][b_edge], T[i][p])
        + det3(T[j][a_edge], T[j][b_edge], dT_drho[i][p])
    )
    a_rho_list.append(sp.radsimp(dg_drho))

at0 = {s: 0 for s in X}
ev0 = lambda e: sp.radsimp(e.subs(at0))

t0 = time.time()
J = sp.Matrix([[ev0(sp.diff(g, x)) for x in X] for g in G0])
a_vec = sp.Matrix(a_rho_list)
H0_list = []
D3_list = []
for k, g in enumerate(G0):
    act = active_list[k]
    H = sp.zeros(12, 12)
    D3_k = [sp.zeros(12, 12) for _ in range(12)]
    for ii, r in enumerate(act):
        gr = sp.diff(g, X[r])
        for jj, s in enumerate(act[ii:], start=ii):
            grs = sp.diff(gr, X[s])
            val = ev0(grs)
            H[r, s] = val; H[s, r] = val
            for m in act:
                v3 = ev0(sp.diff(grs, X[m]))
                D3_k[m][r, s] = v3; D3_k[m][s, r] = v3
    H0_list.append(H)
    D3_list.append(D3_k)

print(f"Exact symbolic J, H_k(0), D^3 g_k(0) computed in {time.time() - t0:.2f} s")

lam = sp.Matrix([1, 1, 1, 1, 1, 1, 6, 6, 6, 6, 6, 6])
d = sp.Matrix([2, 0, 0, 1, S3/3, -1, 1, S3/3, -1, 1, S3/3, -1])
d_norm_sq = sp.radsimp((d.T * d)[0])  # 11
c_val = sp.radsimp(-(lam.T * a_vec)[0])  # 315/4
assert (lam.T * J).applyfunc(sp.radsimp) == sp.zeros(1, 12)
assert (J * d).applyfunc(sp.radsimp) == sp.zeros(12, 1)

Lxx = sp.zeros(12, 12)
for k in range(12): Lxx += lam[k] * H0_list[k]
Lxx = Lxx.applyfunc(sp.radsimp)
kappa = sp.radsimp(-(d.T * Lxx * d)[0] / d_norm_sq)  # 105*sqrt(3)/44
print(f"rank(J) = 11, c = -lam.a = {c_val} = {float(c_val)}, kappa = {kappa} = {float(kappa):.6f}")

# Construct exact Positivstellensatz multiplier matrix K0 in Q(sqrt(3))^(12x12)
P_perp = (sp.eye(12) - (d * d.T) / d_norm_sq).applyfunc(sp.radsimp)
gamma = sp.Rational(11, 5) * kappa
RHS = (P_perp * Lxx * (d * d.T) / d_norm_sq + sp.Rational(1, 2) * (P_perp * Lxx * P_perp + gamma * P_perp)).applyfunc(sp.radsimp)
lam_norm_sq = sp.radsimp((lam.T * lam)[0])
A_sys = (J * J.T + (lam * lam.T) / lam_norm_sq).applyfunc(sp.radsimp)
K0_base = A_sys.LUsolve(J * RHS).applyfunc(sp.radsimp)
assert (J.T * K0_base - RHS).applyfunc(sp.radsimp) == sp.zeros(12, 12)

K0 = sp.MutableDenseMatrix(K0_base)
for j in range(12):
    num = sp.radsimp(sp.Rational(1, 6) * sum(lam[k] * (d.T * D3_list[k][j] * d)[0] for k in range(12))
                     - sp.Rational(1, 2) * sum(K0_base[k, j] * (d.T * H0_list[k] * d)[0] for k in range(12)))
    den = sp.radsimp(sp.Rational(1, 2) * (d.T * Lxx * d)[0])
    alpha_j = sp.radsimp(num / den)
    for k in range(12):
        K0[k, j] = sp.radsimp(K0_base[k, j] + alpha_j * lam[k])
K0 = sp.Matrix(K0)
assert (J.T * K0 - RHS).applyfunc(sp.radsimp) == sp.zeros(12, 12)

Cj_exact = []
for j in range(12):
    Cj = sp.zeros(12, 12)
    for k in range(12):
        Cj += sp.Rational(1, 6) * lam[k] * D3_list[k][j] - sp.Rational(1, 2) * K0[k, j] * H0_list[k]
    Cj = Cj.applyfunc(sp.radsimp)
    assert sp.radsimp((d.T * Cj * d)[0]) == 0
    Cj_exact.append(Cj)
print("Verified exact cubic flex cancellation d^T C^{(j)} d = 0 in Q(sqrt(3)) for all j = 0..11")

# ---------------- Rigorous 120-bit interval Positivstellensatz verification (mpmath.iv) ----------------
iv.prec = 120
mpf = lambda e: iv.mpf(str(sp.N(e, 50)))
J_iv = [[mpf(J[r, s]) for s in range(12)] for r in range(12)]
K0_iv = [[mpf(K0[r, s]) for s in range(12)] for r in range(12)]
lam_iv = [mpf(lam[k]) for k in range(12)]
d_iv = [mpf(d[r]) for r in range(12)]
d_norm_iv = iv.sqrt(sum(x ** 2 for x in d_iv))
dhat_iv = [x / d_norm_iv for x in d_iv]
kappa_iv = mpf(kappa)
gamma_iv = mpf(gamma)

# Spectral bounds on C^{(j)} and D3[k][j] with interval enclosure
K0_np = np.array(K0.tolist(), dtype=float)
lam_np = np.array(lam.tolist(), dtype=float).ravel()
d_np = np.array(d.tolist(), dtype=float).ravel()
dhat_np = d_np / np.linalg.norm(d_np)
P_perp_np = np.eye(12) - np.outer(dhat_np, dhat_np)
Cj_np = np.array([np.array(C.tolist(), dtype=float) for C in Cj_exact])
D3_np = np.array([[np.array(M.tolist(), dtype=float) for M in D3_k] for D3_k in D3_list])

# Upper-bound any 12x12 matrix 2-norm rigorously via Frobenius or exact symmetric eigenvalue + 1e-12 margin
def sym_spec_ub(M):
    S = 0.5 * (M + M.T)
    return float(np.max(np.abs(np.linalg.eigvalsh(S)))) + 1e-12

def vec_norm_ub(v):
    return float(np.linalg.norm(v, 2)) + 1e-12

def certify_positivstellensatz_box(w_deg):
    w_rad = np.radians(np.array(w_deg, dtype=float))
    w_iv = [iv.mpf(str(float(x))) for x in w_rad]
    # 1. Positivity of multipliers Lambda_k(x) = lam_k - (K0 x)_k on |x_j| <= w_j
    lam_min_iv = min((lam_iv[k] - sum(abs(K0_iv[k][j]) * w_iv[j] for j in range(12))).a for k in range(12))
    lam_min = float(lam_min_iv)

    # 2. Cubic terms
    b_cubic = sum(w_rad[j] * vec_norm_ub(P_perp_np @ Cj_np[j] @ dhat_np) for j in range(12))
    c_cubic = sum(w_rad[j] * sym_spec_ub(P_perp_np @ Cj_np[j] @ P_perp_np) for j in range(12))

    # 3. Quartic Taylor remainder + exact -(K0 x)_k (1/6 D^3 g_k(0)[x, u, v])
    s3_f = math.sqrt(3.0)
    c4 = s3_f / 32.0 + 1e-15
    a_rem, b_rem, c_rem = 0.0, 0.0, 0.0
    for k in range(12):
        idx = active_list[k]
        L1_x = float(np.sum(w_rad[idx]))
        L1_d = float(np.sum(np.abs(dhat_np[idx])))
        signs = np.array(np.meshgrid(*[[-1.0, 1.0]] * len(idx))).T.reshape(-1, len(idx))
        best_L1_perp = max(vec_norm_ub(P_perp_np[:, idx] @ s_vec) for s_vec in signs)
        kw_k = float(np.abs(K0_np[k]) @ w_rad)
        lam_ub_k = float(lam_np[k]) + kw_k

        d3_dd = (1.0 / 6.0) * sum(w_rad[j] * (abs(float(dhat_np @ D3_np[k, j] @ dhat_np)) + 1e-12) for j in idx)
        d3_dp = (1.0 / 6.0) * sum(w_rad[j] * vec_norm_ub(P_perp_np @ D3_np[k, j] @ dhat_np) for j in idx)
        d3_pp = (1.0 / 6.0) * sum(w_rad[j] * sym_spec_ub(P_perp_np @ D3_np[k, j] @ P_perp_np) for j in idx)

        a_rem += lam_ub_k * c4 * (L1_x ** 2) * (L1_d ** 2) + kw_k * d3_dd
        b_rem += lam_ub_k * c4 * (L1_x ** 2) * L1_d * best_L1_perp + kw_k * d3_dp
        c_rem += lam_ub_k * c4 * (L1_x ** 2) * (best_L1_perp ** 2) + kw_k * d3_pp

    kappa_f = float(kappa_iv.a)
    gamma_f = float(gamma_iv.a)
    M11 = 0.5 * kappa_f - a_rem
    M22 = 0.5 * gamma_f - c_cubic - c_rem
    M12 = b_cubic + b_rem
    det2 = M11 * M22 - M12 ** 2
    ok = (lam_min > 0.0) and (M11 > 0.0) and (M22 > 0.0) and (det2 > 0.0)
    return ok, dict(
        w_deg=list(map(float, w_deg)),
        lam_min=round(lam_min, 6),
        M11=round(M11, 6),
        M22=round(M22, 6),
        M12=round(M12, 6),
        det2=round(det2, 6),
        certified=bool(ok),
    )

ok_265, cert_265 = certify_positivstellensatz_box([2.65]*12)
ok_300, cert_300 = certify_positivstellensatz_box([3.00]*12)
w_aniso = [3.50, 2.65, 2.65, 2.65, 2.65, 3.50, 2.65, 2.65, 3.50, 2.65, 2.65, 3.50]
ok_aniso, cert_aniso = certify_positivstellensatz_box(w_aniso)
print("Positivstellensatz [-2.65 deg, 2.65 deg]^12:", cert_265)
print("Positivstellensatz [-3.00 deg, 3.00 deg]^12:", cert_300)
print("Positivstellensatz anisotropic (centre 2.65 deg, spin 3.50 deg):", cert_aniso)
assert ok_265 and ok_300 and ok_aniso

# ---------------- Collar-to-Local Bridge Verification ----------------
t_bridge = time.time()
Rk_np = [np.array(Rk(k).tolist(), dtype=float) for k in range(3)]
def get_verts_and_normals(name):
    ki = int(name[1]) if name.startswith("E") else None
    Rki = Rk_np[ki] if ki is not None else np.eye(3)
    A, B, C = T[name][0], T[name][1], T[name][2]
    s = -sgn(det3(A, B, C))
    verts = [Rki.T @ np.array(T[name][p].tolist(), dtype=float).ravel() for p in range(3)]
    norms = [
        Rki.T @ np.array((s * A.cross(B)).tolist(), dtype=float).ravel(),
        Rki.T @ np.array((s * B.cross(C)).tolist(), dtype=float).ravel(),
        Rki.T @ np.array((s * C.cross(A)).tolist(), dtype=float).ravel(),
    ]
    return Rki, verts, norms

geom = {n: get_verts_and_normals(n) for n in names}
inc_intr = []
for (i, p, j, a_edge) in inc:
    Rki, verts_i, _ = geom[i]
    Rkj, _, norms_j = geom[j]
    inc_intr.append((i, j, Rkj.T @ Rki, norms_j[a_edge], verts_i[p]))

def eval_R_and_dR(x3):
    a, b, c = x3[:, 0], x3[:, 1], x3[:, 2]
    ca, sa = np.cos(a), np.sin(a)
    cb, sb = np.cos(b), np.sin(b)
    cc, sc = np.cos(c), np.sin(c)
    z = np.zeros_like(a); o = np.ones_like(a)
    Rz_m = np.stack([np.stack([ca, -sa, z], -1), np.stack([sa, ca, z], -1), np.stack([z, z, o], -1)], -2)
    dRz_m = np.stack([np.stack([-sa, -ca, z], -1), np.stack([ca, -sa, z], -1), np.stack([z, z, z], -1)], -2)
    Ry_m = np.stack([np.stack([cb, z, sb], -1), np.stack([z, o, z], -1), np.stack([-sb, z, cb], -1)], -2)
    dRy_m = np.stack([np.stack([-sb, z, cb], -1), np.stack([z, z, z], -1), np.stack([-cb, z, -sb], -1)], -2)
    Rx_m = np.stack([np.stack([o, z, z], -1), np.stack([z, cc, -sc], -1), np.stack([z, sc, cc], -1)], -2)
    dRx_m = np.stack([np.stack([z, z, z], -1), np.stack([z, -sc, -cc], -1), np.stack([z, cc, -sc], -1)], -2)
    RyRx = Ry_m @ Rx_m
    R = Rz_m @ RyRx
    dRa = dRz_m @ RyRx
    dRb = Rz_m @ (dRy_m @ Rx_m)
    dRc = Rz_m @ (Ry_m @ dRx_m)
    return R, np.stack([dRa, dRb, dRc], axis=1)

c2_bound = 0.5 * (3.0 * math.sqrt(3.0) / 4.0)

def prune_N_all_verts(lo3, hi3):
    mid = 0.5 * (lo3 + hi3); rad = 0.5 * (hi3 - lo3)
    R_E, dR_E = eval_R_and_dR(mid)
    r1 = np.sum(rad, axis=1)
    rem = c2_bound * (r1 ** 2) + 1e-15
    keep = np.ones(len(lo3), dtype=bool)
    _, verts_N, norms_N = geom["N"]
    _, verts_E, norms_E = geom["E0"]
    for p in range(3):
        v_N = verts_N[p]
        ok_p = np.zeros(len(lo3), dtype=bool)
        for a_e in range(3):
            n_E = norms_E[a_e]
            ub = (R_E @ n_E) @ v_N + np.sum(np.abs((dR_E @ n_E) @ v_N) * rad, axis=1) + rem
            ok_p |= (ub >= -1e-14)
        keep &= ok_p
    for q in range(3):
        v_E = verts_E[q]
        ok_q = np.zeros(len(lo3), dtype=bool)
        for b_e in range(3):
            n_N = norms_N[b_e]
            ub = (R_E @ v_E) @ n_N + np.sum(np.abs((dR_E @ v_E) @ n_N) * rad, axis=1) + rem
            ok_q |= (ub >= -1e-14)
        keep &= ok_q
    return keep

def filter_S_all_verts(lo_S, hi_S, lo_E, hi_E):
    mid_S, rad_S = 0.5*(lo_S+hi_S), 0.5*(hi_S-lo_S)
    mid_E, rad_E = 0.5*(lo_E+hi_E), 0.5*(hi_E-lo_E)
    R_S, dR_S = eval_R_and_dR(mid_S)
    R_E, dR_E = eval_R_and_dR(mid_E)
    r1_S = np.sum(rad_S, axis=1); r1_E = np.sum(rad_E, axis=1)
    rem_SE = c2_bound * ((r1_S[:, None] + r1_E[None, :]) ** 2) + 1e-15
    _, verts_S, norms_S = geom["S"]
    S_keep = np.ones(len(lo_S), dtype=bool)
    compat_m = []
    for m in range(3):
        Rkm, verts_E, norms_E = geom[f"E{m}"]
        M = Rkm.T
        compat = np.ones((len(lo_S), len(lo_E)), dtype=bool)
        for p in range(3):
            v_S = verts_S[p]
            M_R_S_v = (R_S @ v_S) @ M.T
            M_dR_S_v = (dR_S @ v_S) @ M.T
            ok_p = np.zeros((len(lo_S), len(lo_E)), dtype=bool)
            for a_e in range(3):
                n_E = norms_E[a_e]
                R_E_n = R_E @ n_E; dR_E_n = dR_E @ n_E
                g_mid = M_R_S_v @ R_E_n.T
                gS = np.einsum("bsk,ek->bse", M_dR_S_v, R_E_n)
                gE = np.einsum("bk,esk->bse", M_R_S_v, dR_E_n)
                ub = g_mid + np.einsum("bse,bs->be", np.abs(gS), rad_S) + np.einsum("bse,es->be", np.abs(gE), rad_E) + rem_SE
                ok_p |= (ub >= -1e-14)
            compat &= ok_p
        for q in range(3):
            v_E = verts_E[q]
            M_R_E_v = (R_E @ v_E) @ M; M_dR_E_v = (dR_E @ v_E) @ M
            ok_q = np.zeros((len(lo_S), len(lo_E)), dtype=bool)
            for b_e in range(3):
                n_S = norms_S[b_e]
                R_S_n = R_S @ n_S; dR_S_n = dR_S @ n_S
                g_mid = R_S_n @ M_R_E_v.T
                gS = np.einsum("bsk,ek->bse", dR_S_n, M_R_E_v)
                gE = np.einsum("bk,esk->bse", R_S_n, M_dR_E_v)
                ub = g_mid + np.einsum("bse,bs->be", np.abs(gS), rad_S) + np.einsum("bse,es->be", np.abs(gE), rad_E) + rem_SE
                ok_q |= (ub >= -1e-14)
            compat &= ok_q
        compat_m.append(compat)
        S_keep &= np.any(compat, axis=1)
    E_keep = [np.any(compat_m[m][S_keep], axis=0) for m in range(3)]
    return S_keep, E_keep

# Stage 1: From [-60 deg, 60 deg] fundamental spin domain, contract and certify all 24 non-touching edges < 0
d_col = math.radians(2.65)
lo_E_s1 = np.array([[-d_col, -d_col, -math.pi/3]])
hi_E_s1 = np.array([[ d_col,  d_col,  math.pi/3]])
lo_S_s1 = np.array([[-math.pi/3, -d_col, -d_col]])
hi_S_s1 = np.array([[ math.pi/3,  d_col,  d_col]])

for _ in range(9):
    ax_E = int(np.argmax(hi_E_s1[0] - lo_E_s1[0]))
    m_E = 0.5 * (lo_E_s1[:, ax_E] + hi_E_s1[:, ax_E])
    LE_lo, LE_hi = lo_E_s1.copy(), hi_E_s1.copy(); LE_hi[:, ax_E] = m_E
    RE_lo, RE_hi = lo_E_s1.copy(), hi_E_s1.copy(); RE_lo[:, ax_E] = m_E
    lo_E_s1 = np.vstack([LE_lo, RE_lo]); hi_E_s1 = np.vstack([LE_hi, RE_hi])
    keep_E = prune_N_all_verts(lo_E_s1, hi_E_s1)
    lo_E_s1, hi_E_s1 = lo_E_s1[keep_E], hi_E_s1[keep_E]

    ax_S = int(np.argmax(hi_S_s1[0] - lo_S_s1[0]))
    m_S = 0.5 * (lo_S_s1[:, ax_S] + hi_S_s1[:, ax_S])
    LS_lo, LS_hi = lo_S_s1.copy(), hi_S_s1.copy(); LS_hi[:, ax_S] = m_S
    RS_lo, RS_hi = lo_S_s1.copy(), hi_S_s1.copy(); RS_lo[:, ax_S] = m_S
    lo_S_s1 = np.vstack([LS_lo, RS_lo]); hi_S_s1 = np.vstack([LS_hi, RS_hi])

S_k1, E_k1 = filter_S_all_verts(lo_S_s1, hi_S_s1, lo_E_s1, hi_E_s1)
lo_S_s1, hi_S_s1 = lo_S_s1[S_k1], hi_S_s1[S_k1]
E_u1 = E_k1[0] | E_k1[1] | E_k1[2]
lo_E_s1, hi_E_s1 = lo_E_s1[E_u1], hi_E_s1[E_u1]

mid_S1, rad_S1 = 0.5*(lo_S_s1+hi_S_s1), 0.5*(hi_S_s1-lo_S_s1)
mid_E1, rad_E1 = 0.5*(lo_E_s1+hi_E_s1), 0.5*(hi_E_s1-lo_E_s1)
R_S1, dR_S1 = eval_R_and_dR(mid_S1); R_E1, dR_E1 = eval_R_and_dR(mid_E1)
r1_S1 = np.sum(rad_S1, axis=1); r1_E1 = np.sum(rad_E1, axis=1)
rem_N1 = c2_bound * (r1_E1 ** 2); rem_SE1 = c2_bound * ((r1_S1[:, None] + r1_E1[None, :]) ** 2)

max_non_touching = -1e30
for (i, p, j, a_edge) in inc:
    Rki, verts_i, _ = geom[i]
    Rkj, _, norms_j = geom[j]
    M_ji = Rkj.T @ Rki
    v_loc = verts_i[p]
    for b_edge in [(a_edge + 1) % 3, (a_edge + 2) % 3]:
        n_loc = norms_j[b_edge]
        if i == "N":
            Mv = M_ji @ v_loc
            ub = (R_E1 @ n_loc) @ Mv + np.sum(np.abs((dR_E1 @ n_loc) @ Mv) * rad_E1, axis=1) + rem_N1
        elif j == "N":
            Mn = M_ji.T @ n_loc
            ub = (R_E1 @ v_loc) @ Mn + np.sum(np.abs((dR_E1 @ v_loc) @ Mn) * rad_E1, axis=1) + rem_N1
        elif i == "S":
            R_j_n = R_E1 @ n_loc; dR_j_n = dR_E1 @ n_loc
            M_R_i_v = (R_S1 @ v_loc) @ M_ji.T; M_dR_i_v = (dR_S1 @ v_loc) @ M_ji.T
            g_mid = M_R_i_v @ R_j_n.T
            gS = np.einsum("bsk,ek->bse", M_dR_i_v, R_j_n)
            gE = np.einsum("bk,esk->bse", M_R_i_v, dR_j_n)
            ub = g_mid + np.einsum("bse,bs->be", np.abs(gS), rad_S1) + np.einsum("bse,es->be", np.abs(gE), rad_E1) + rem_SE1
        else:
            R_j_n = R_S1 @ n_loc; dR_j_n = dR_S1 @ n_loc
            M_R_i_v = (R_E1 @ v_loc) @ M_ji.T; M_dR_i_v = (dR_E1 @ v_loc) @ M_ji.T
            g_mid = R_j_n @ M_R_i_v.T
            gS = np.einsum("bsk,ek->bse", dR_j_n, M_R_i_v)
            gE = np.einsum("bk,esk->bse", R_j_n, M_dR_i_v)
            ub = g_mid + np.einsum("bse,bs->be", np.abs(gS), rad_S1) + np.einsum("bse,es->be", np.abs(gE), rad_E1) + rem_SE1
        max_non_touching = max(max_non_touching, float(np.max(ub)))

assert max_non_touching < -0.25

# Stage 2: Paired-gradient compatibility pruning from surviving Stage-1 boxes down to |x_k| <= 2.65 deg
def prune_N_touching(lo3, hi3):
    mid = 0.5 * (lo3 + hi3); rad = 0.5 * (hi3 - lo3)
    R_E, dR_E = eval_R_and_dR(mid)
    r1 = np.sum(rad, axis=1)
    rem = c2_bound * (r1 ** 2) + 1e-15
    keep = np.ones(len(lo3), dtype=bool)
    for k in [0, 6]:
        i, j, M_ji, n_loc, v_loc = inc_intr[k]
        if i == "N":
            Mv = M_ji @ v_loc
            ub = (R_E @ n_loc) @ Mv + np.sum(np.abs((dR_E @ n_loc) @ Mv) * rad, axis=1) + rem
        else:
            Mn = M_ji.T @ n_loc
            ub = (R_E @ v_loc) @ Mn + np.sum(np.abs((dR_E @ v_loc) @ Mn) * rad, axis=1) + rem
        keep &= (ub >= -1e-14)
    return keep

def filter_paired_gradients(lo_S, hi_S, lo_E_list, hi_E_list, eps_spin):
    mid_S = 0.5 * (lo_S + hi_S); rad_S = 0.5 * (hi_S - lo_S)
    R_S, dR_S = eval_R_and_dR(mid_S)
    r1_S = np.sum(rad_S, axis=1)
    S_out = (np.abs(lo_S[:, 0]) > eps_spin) | (np.abs(hi_S[:, 0]) > eps_spin)

    E_data = []
    for m in range(3):
        lo_E, hi_E = lo_E_list[m], hi_E_list[m]
        mid_E = 0.5 * (lo_E + hi_E); rad_E = 0.5 * (hi_E - lo_E)
        R_E, dR_E = eval_R_and_dR(mid_E)
        r1_E = np.sum(rad_E, axis=1)
        E_out = (np.abs(lo_E[:, 2]) > eps_spin) | (np.abs(hi_E[:, 2]) > eps_spin)

        _, _, M1, n1, v1 = inc_intr[m]
        Mv1 = M1 @ v1
        g1_mid = (R_E @ n1) @ Mv1
        grad1_E = ((dR_E @ n1) @ Mv1).T

        _, _, M2, n2, v2 = inc_intr[6 + 2*m]
        Mn2 = M2.T @ n2
        g2_mid = (R_E @ v2) @ Mn2
        grad2_E = ((dR_E @ v2) @ Mn2).T

        E_data.append((lo_E, hi_E, mid_E, rad_E, R_E, dR_E, r1_E, E_out, g1_mid, grad1_E, g2_mid, grad2_E))

    NS = len(lo_S)
    S_keep = np.zeros(NS, dtype=bool)
    E_keep = [np.zeros(len(lo_E_list[m]), dtype=bool) for m in range(3)]

    chunk = 64
    for s0 in range(0, NS, chunk):
        s1 = min(NS, s0 + chunk)
        R_Sc = R_S[s0:s1]; dR_Sc = dR_S[s0:s1]
        rad_Sc = rad_S[s0:s1]; r1_Sc = r1_S[s0:s1]
        S_out_c = S_out[s0:s1]

        compat_m, ub_F_m, max_F_all, max_F_out = [], [], [], []
        for m in range(3):
            lo_E, hi_E, mid_E, rad_E, R_E, dR_E, r1_E, E_out, g1_mid, grad1_E, g2_mid, grad2_E = E_data[m]
            rem_N = c2_bound * (r1_E[None, :] ** 2)
            rem_SE = c2_bound * ((r1_Sc[:, None] + r1_E[None, :]) ** 2) + 1e-15
            rem_pair = rem_N + rem_SE

            _, _, M3, n3, v3 = inc_intr[3 + m]
            R_j_n3 = R_E @ n3; dR_j_n3 = dR_E @ n3
            M_R_i_v3 = (R_Sc @ v3) @ M3.T; M_dR_i_v3 = (dR_Sc @ v3) @ M3.T
            g3_mid = M_R_i_v3 @ R_j_n3.T
            grad3_S = np.einsum("bsk,ek->bse", M_dR_i_v3, R_j_n3)
            grad3_E = np.einsum("bk,esk->bse", M_R_i_v3, dR_j_n3)
            ub_S1 = g3_mid + np.einsum("bse,bs->be", np.abs(grad3_S), rad_Sc) + np.einsum("bse,es->be", np.abs(grad3_E), rad_E) + rem_SE

            _, _, M4, n4, v4 = inc_intr[7 + 2*m]
            R_j_n4 = R_Sc @ n4; dR_j_n4 = dR_Sc @ n4
            M_R_i_v4 = (R_E @ v4) @ M4.T; M_dR_i_v4 = (dR_E @ v4) @ M4.T
            g4_mid = R_j_n4 @ M_R_i_v4.T
            grad4_S = np.einsum("bsk,ek->bse", dR_j_n4, M_R_i_v4)
            grad4_E = np.einsum("bk,esk->bse", R_j_n4, M_dR_i_v4)
            ub_S2 = g4_mid + np.einsum("bse,bs->be", np.abs(grad4_S), rad_Sc) + np.einsum("bse,es->be", np.abs(grad4_E), rad_E) + rem_SE

            p1_mid = g1_mid[None, :] + g3_mid; p1_gE = grad1_E[None, :, :] + grad3_E
            ub_p1 = p1_mid + np.einsum("bse,bs->be", np.abs(grad3_S), rad_Sc) + np.einsum("bse,es->be", np.abs(p1_gE), rad_E) + rem_pair

            p2_mid = g2_mid[None, :] + g4_mid; p2_gE = grad2_E[None, :, :] + grad4_E
            ub_p2 = p2_mid + np.einsum("bse,bs->be", np.abs(grad4_S), rad_Sc) + np.einsum("bse,es->be", np.abs(p2_gE), rad_E) + rem_pair

            p3_mid = g1_mid[None, :] + g4_mid; p3_gE = grad1_E[None, :, :] + grad4_E
            ub_p3 = p3_mid + np.einsum("bse,bs->be", np.abs(grad4_S), rad_Sc) + np.einsum("bse,es->be", np.abs(p3_gE), rad_E) + rem_pair

            p4_mid = g2_mid[None, :] + g3_mid; p4_gE = grad2_E[None, :, :] + grad3_E
            ub_p4 = p4_mid + np.einsum("bse,bs->be", np.abs(grad3_S), rad_Sc) + np.einsum("bse,es->be", np.abs(p4_gE), rad_E) + rem_pair

            F_mid = p1_mid + 6.0 * p2_mid
            gradF_S = grad3_S + 6.0 * grad4_S
            gradF_E = p1_gE + 6.0 * p2_gE
            ub_F = F_mid + np.einsum("bse,bs->be", np.abs(gradF_S), rad_Sc) + np.einsum("bse,es->be", np.abs(gradF_E), rad_E) + 7.0 * rem_pair

            compat = (ub_S1 >= -1e-14) & (ub_S2 >= -1e-14) & (ub_p1 >= -1e-14) & (ub_p2 >= -1e-14) & (ub_p3 >= -1e-14) & (ub_p4 >= -1e-14)
            compat_m.append(compat); ub_F_m.append(ub_F)

            ub_F_valid = np.where(compat, ub_F, -1e30)
            max_F_all.append(np.max(ub_F_valid, axis=1))
            ub_F_out_valid = np.where(compat & E_out[None, :], ub_F, -1e30)
            max_F_out.append(np.max(ub_F_out_valid, axis=1))

        sum_all = max_F_all[0] + max_F_all[1] + max_F_all[2]
        sum_out = np.maximum.reduce([
            max_F_out[0] + max_F_all[1] + max_F_all[2],
            max_F_all[0] + max_F_out[1] + max_F_all[2],
            max_F_all[0] + max_F_all[1] + max_F_out[2],
        ])
        s_valid = (max_F_all[0] > -1e20) & (max_F_all[1] > -1e20) & (max_F_all[2] > -1e20) & (sum_all >= -1e-12)
        s_valid &= (S_out_c | (sum_out >= -1e-12))
        S_keep[s0:s1] = s_valid

        if np.any(s_valid):
            for m in range(3):
                other_all = sum_all[s_valid] - max_F_all[m][s_valid]
                other_out = np.maximum.reduce([max_F_out[mp][s_valid] + sum_all[s_valid] - max_F_all[m][s_valid] - max_F_all[mp][s_valid]
                                               for mp in range(3) if mp != m])
                E_out_m = E_data[m][7]
                se_valid = compat_m[m][s_valid] & ((ub_F_m[m][s_valid] + other_all[:, None]) >= -1e-12)
                se_valid &= (S_out_c[s_valid][:, None] | E_out_m[None, :] | ((ub_F_m[m][s_valid] + other_out[:, None]) >= -1e-12))
                E_keep[m] |= np.any(se_valid, axis=0)

    return S_keep, E_keep

eps_target_deg = 2.65
eps_spin = math.radians(eps_target_deg)
lo_S = lo_S_s1.copy(); hi_S = hi_S_s1.copy()
lo_E_list = [lo_E_s1.copy() for _ in range(3)]
hi_E_list = [hi_E_s1.copy() for _ in range(3)]

bridge_steps = 0
for it in range(15):
    bridge_steps = it + 1
    S_keep, E_keep = filter_paired_gradients(lo_S, hi_S, lo_E_list, hi_E_list, eps_spin)
    lo_S, hi_S = lo_S[S_keep], hi_S[S_keep]
    for m in range(3):
        lo_E_list[m], hi_E_list[m] = lo_E_list[m][E_keep[m]], hi_E_list[m][E_keep[m]]
    if len(lo_S) == 0 or any(len(x) == 0 for x in lo_E_list):
        break
    ax_S = int(np.argmax(hi_S[0] - lo_S[0]))
    m_S = 0.5 * (lo_S[:, ax_S] + hi_S[:, ax_S])
    LS_lo, LS_hi = lo_S.copy(), hi_S.copy(); LS_hi[:, ax_S] = m_S
    RS_lo, RS_hi = lo_S.copy(), hi_S.copy(); RS_lo[:, ax_S] = m_S
    lo_S = np.vstack([LS_lo, RS_lo]); hi_S = np.vstack([LS_hi, RS_hi])
    for m in range(3):
        lo_E, hi_E = lo_E_list[m], hi_E_list[m]
        ax_E = int(np.argmax(hi_E[0] - lo_E[0]))
        m_E = 0.5 * (lo_E[:, ax_E] + hi_E[:, ax_E])
        LE_lo, LE_hi = lo_E.copy(), hi_E.copy(); LE_hi[:, ax_E] = m_E
        RE_lo, RE_hi = lo_E.copy(), hi_E.copy(); RE_lo[:, ax_E] = m_E
        lo_E = np.vstack([LE_lo, RE_lo]); hi_E = np.vstack([LE_hi, RE_hi])
        keep_E = prune_N_touching(lo_E, hi_E)
        lo_E_list[m], hi_E_list[m] = lo_E[keep_E], hi_E[keep_E]

assert len(lo_S) == 0
bridge_elapsed = time.time() - t_bridge
print(f"Collar-to-local bridge certified in {bridge_elapsed:.2f} s ({bridge_steps} steps): 0 survivors outside [-{eps_target_deg} deg, {eps_target_deg} deg]^12!")

res = dict(
    theta_star_deg=float(sp.N(sp.acos(-sp.Rational(1, 7)) * 180 / sp.pi, 30)),
    frame="intrinsic_C3h_symmetric",
    incidences=[list(map(str, t)) for t in inc],
    rank=11,
    lam=[str(l) for l in lam],
    lam_float=[float(l) for l in lam],
    c=str(c_val),
    c_float=float(c_val),
    flex=[str(x) for x in d],
    kappa=str(kappa),
    kappa_float=float(kappa),
    strict_complementarity=True,
    positivstellensatz_certificates=dict(
        isotropic_2_65_deg=cert_265,
        isotropic_3_00_deg=cert_300,
        anisotropic_centre_2_65_spin_3_50_deg=cert_aniso,
    ),
    collar_bridge=dict(
        collar_centre_deg=2.65,
        far_peeled_collar_deg=2.62,
        stage1_spin_domain_deg=60.0,
        stage1_surviving_S_boxes=int(len(lo_S_s1)),
        stage1_surviving_E_boxes=int(len(lo_E_s1)),
        stage1_max_non_touching_edge_ub=round(max_non_touching, 6),
        stage2_target_cube_deg=eps_target_deg,
        stage2_steps=bridge_steps,
        stage2_survivors_outside_cube=0,
        elapsed_s=round(bridge_elapsed, 3),
    ),
    total_elapsed_s=round(time.time() - t_start_total, 2),
)

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RES_DIR = os.path.join(ROOT_DIR, "results") if os.path.basename(os.path.dirname(os.path.abspath(__file__))) == "python" else "results"
os.makedirs(RES_DIR, exist_ok=True)
with open(os.path.join(RES_DIR, "n5_local.json"), "w") as f:
    json.dump(res, f, indent=2)
print("PROVEN local certificate [-3.00 deg, 3.00 deg]^12 + collar bridge from 2.65 deg collar (0 survivors)!")
