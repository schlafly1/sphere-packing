"""Global ("far") branch-and-bound reduction for N=5 spherical triangles.

Combines four reductions to make the global search above theta* = arccos(-1/7)
tractable without branching on the 4 triangle spin coordinates:

1. Geodesic Parallel-Transport Spin Frame, Exact Endpoint Centre Bounds & South-Pole Cap:
   For each triangle T_i (i=1..4, with T_0 fixed at the North pole, phi_0 = 0), choose a
   reference frame M_i^(0) with centre c_i^(0) = M_i^(0) e_3 and parameterize T_i at centre
   c_i and spin tilde_phi_i in [0, 120 deg) via minimal geodesic parallel transport:
     M_i(c_i, tilde_phi_i) = A(c_i^(0) -> c_i) M_i^(0) R_z(tilde_phi_i),
   where A(c_i^(0) -> c_i) in SO(3) is the minimal rotation mapping c_i^(0) to c_i.
   Because A(c_i^(0) -> c_i) moves every point on S^2 by at most d(c_i^(0), c_i) <= Dc_i,
   coordinate-frame holonomy vanishes identically and the vertex motion bound is simply
     D_i = Dc_i + sin(R) * w_{tilde_phi,i}.
   At the box midpoint (t_{i,m}, psi_{i,m}), concavity of g(t) = cos(t_m)cos(t) + cos(w_psi)sin(t_m)sin(t)
   on {g >= 0} gives the exact maximum spherical distance from (t_{i,m}, psi_{i,m}) to the box
   at the colatitude endpoints {t_{i,lo}, t_{i,hi}}; and whenever pi - t_{i,lo} < Dc_{i,mid},
   placing M_i^(0) = R_y(pi) at the South Pole bounds the entire cap by Dc_i = pi - t_{i,lo}
   independently of w_{psi,i}.

2. Pinning the Minimum-Distance Pair + Symmetry Breaking + 4-Corner/4-Edge Quasiconvex CSP:
   Order the 5 triangles so (T_0, T_1) achieves the minimum pairwise centre distance
   d_min = t_1 = min_{0 <= a < b <= 4} d(c_a, c_b) <= pi/2 (by Tammes for N=5), with
   psi_1 in [0, pi/3] by D_3 symmetry of T_0. Choose T_4 among {T_1..T_4} to maximize
   max(d(c_0, c_k), d(c_1, c_k)), giving t_1 <= t_2, t_3 <= t_4 and d(c_1, c_k) <= t_4,
   and order psi_2 <= psi_3. By the spherical triangle inequality from the South pole,
   t_i + t_j + t_1 <= 2*pi for all 1 <= i < j <= 4 (hence t_2, t_3 <= pi - t_1/2).
   Before splitting any box, we contract coordinate intervals via:
   - Unary forbidden azimuth arcs around {0, 120, 240, 360 deg} and minimum colatitude
     bounds d_min(psi_1) certified over all spins against T_0;
   - Exact 4-corner pairwise azimuth upper bounds c_ub = max_{a,b in {0,1}} (rhs - cos t_{i,a} cos t_{j,b}) / (sin t_{i,a} sin t_{j,b})
     from quasiconvexity of cos d(c_i, c_j) on [t_{i,lo}, t_{i,hi}] x [t_{j,lo}, t_{j,hi}],
     clipping forbidden open arcs from [psi_{i,lo}, psi_{i,hi}];
   - Exact division-free quasiconvex 4-corner feasibility and 4-edge root tightening on
     [t_{i,lo}, t_{i,hi}] x [t_{j,lo}, t_{j,hi}] whenever an entire rectangle edge has F < 0.

3. 1-D Spin-Interval Intersection & Incremental 2-D Arc Consistency (AC-3) via O(1) Shifts:
   By rotational invariance P(I, R_z(beta) R_y(d) R_z(sigma)) = P(R_z(-beta), R_y(d) R_z(sigma)),
   P(d, beta, sigma) is 1-Lipschitz in d and sin(R)-Lipschitz in (beta, sigma). At the
   reference poses M_i^(0), the relative pose at spin bin midpoints (u, v) is
   R_z(beta_0 - tilde_phi_{i,u}) R_y(d_m) R_z(sigma_0 + tilde_phi_{j,v}), reducing all
   M x M binary spin checks to an O(1) cyclic index shift of a precomputed table P[k, b, s]
   followed by incremental pair-by-pair domain filtering and AC-3.

4. Exact Midpoint Spin Sub-Bin Refinement for Small Centre Boxes:
   When max_i Dc_i < 0.25 deg (where the M=96 table's discretization slack saturates),
   surviving spin bins from G2 are checked directly at the exact pair midpoints (d_m, beta_0, sigma_0)
   without table-rounding slack (first at M=96, then subdivided 6x to M=576, w_phi = 0.104 deg).
"""
import argparse, json, math, os, time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from n5_bnb import geom, rot, max_sin
from n5_stage import Full, EPS
from n5_pair import penetration

T120 = 2 * math.pi / 3
TWOPI = 2 * math.pi
THETA_STAR_DEG = math.degrees(math.acos(-1.0 / 7.0))
# Known K_{2,3} packing centres in the canonical ordering (under y -> -y reflection):
C_SYM = np.radians([90.0, 30.0, 90.0, 150.0, 90.0, 270.0, 180.0, 0.0])



# Centre-bound fallback (g_min < 0): hypot(wt, S*wp) by default. With N5_DC_L1=1 use the weaker
# L1 bound wt + S*wp, which is the one proved in Lean (FarCentreL1.centre_bound_L1); certificate
# (leaf-log) replays must run with N5_DC_L1=1.
DC_L1 = os.environ.get("N5_DC_L1", "0") == "1"
# G1 Table-hits emulation (kill-loss estimate only, see FarBinSound.lean): with N5_G1_HITS=1 the
# G1 test "P <= thresh" becomes "the box of half-widths (thresh in d, thresh/sinR in beta, sigma)
# around the reference cell meets a residual-candidate cell", a cell being a candidate when
# P <= 0.5*hd + 2*sinR*wphi (it cannot be certified overlapping from its centre value).
G1_HITS = os.environ.get("N5_G1_HITS", "0") == "1"
# With N5_G1_PROVED=1 (hits mode) the spin half-width uses the Lean-proved bound
# (FarBoxAssembly: |dbeta| <= pi*(slack)/sin(1.3 r)) instead of slack/sinR: a factor pi*sinR/sin(1.3 r).
G1_PROVED = os.environ.get("N5_G1_PROVED", "0") == "1"
def _dc_np(a, b):
    return (a + b) if DC_L1 else np.hypot(a, b)
def _dc_f(a, b):
    return (a + b) if DC_L1 else math.hypot(a, b)

def min_cos_diff(alo, ahi, blo, bhi):
    """Exact minimum of cos(a - b) over [alo, ahi] x [blo, bhi]."""
    dlo = alo - bhi
    dhi = ahi - blo
    k_odd = np.ceil((dlo - math.pi) / TWOPI)
    has_pi = (math.pi + TWOPI * k_odd) <= dhi
    return np.where(has_pi, -1.0, np.minimum(np.cos(dlo), np.cos(dhi)))


def _root_up(rhs, a, b, x_lo):
    """Lower root of rhs - a cos(x) - b sin(x) = 0 above x_lo when F(x_lo) < 0 <= F(x_hi)."""
    A = np.maximum(np.hypot(a, b), 1e-15)
    tau = np.arctan2(b, a)
    tau += TWOPI * np.rint((x_lo - tau) / TWOPI)
    delta = np.arccos(np.clip(rhs / A, -1.0, 1.0))
    return tau + delta - EPS


def _root_dn(rhs, a, b, x_hi):
    """Upper root of rhs - a cos(x) - b sin(x) = 0 below x_hi when F(x_hi) < 0 <= F(x_lo)."""
    A = np.maximum(np.hypot(a, b), 1e-15)
    tau = np.arctan2(b, a)
    tau += TWOPI * np.rint((x_hi - tau) / TWOPI)
    delta = np.arccos(np.clip(rhs / A, -1.0, 1.0))
    return tau - delta + EPS


def _maxmin_fast(al, be, L):
    """Allocation-free max over s in [0, L] of min_k (al_k cos s + be_k sin s), then max over 3 edges."""
    sh = al.shape[:-1]
    cands = [
        np.zeros(sh), np.full(sh, L),
        np.mod(np.arctan2(be[..., 0], al[..., 0]), TWOPI),
        np.mod(np.arctan2(be[..., 1], al[..., 1]), TWOPI),
        np.mod(np.arctan2(be[..., 2], al[..., 2]), TWOPI),
    ]
    for k, l in ((0, 1), (0, 2), (1, 2)):
        s0 = np.mod(np.arctan2(al[..., l] - al[..., k], be[..., k] - be[..., l]), math.pi)
        cands.append(s0)
        cands.append(s0 + math.pi)
    out = np.full(sh, -np.inf)
    for S in cands:
        S_c = np.clip(S, 0.0, L)
        cS, sS = np.cos(S_c), np.sin(S_c)
        g0 = al[..., 0] * cS + be[..., 0] * sS
        g1 = al[..., 1] * cS + be[..., 1] * sS
        g2 = al[..., 2] * cS + be[..., 2] * sS
        out = np.maximum(out, np.minimum(np.minimum(g0, g1), g2))
    return out.max(axis=-1)


def _exact_star_t4(F, sinR, pairs_ij, lo, hi, t_m, psi_m, Dc, M0, dm_pairs, valid, alive, G3=None, compat_map=None, star_cache=None):
    V0 = F.V0
    B0 = np.roll(V0, -1, axis=0)
    U0 = B0 - (V0 * B0).sum(-1, keepdims=True) * V0
    U0 /= np.linalg.norm(U0, axis=-1, keepdims=True)
    M = valid.shape[2]
    hphi = T120 / M
    wphi = 0.5 * hphi
    phi_grid = (np.arange(M) + 0.5) * hphi

    for b_idx in np.nonzero(alive)[0]:
        dc123_max = float(Dc[b_idx, :3].max())
        if dc123_max >= math.radians(1.75):
            continue
        u_acts = [np.nonzero(valid[b_idx, i])[0] for i in range(3)]
        if any(len(u) == 0 for u in u_acts) or max(len(u) for u in u_acts) > 36:
            if any(len(u) == 0 for u in u_acts):
                alive[b_idx] = False
            continue
        t4_lo, t4_hi = lo[b_idx, 6], hi[b_idx, 6]
        p4_lo, p4_hi = lo[b_idx, 7], hi[b_idx, 7]
        C123 = M0[b_idx, :3, :, 2]
        Dc123 = Dc[b_idx, :3]
        D123 = Dc123 + sinR * wphi
        t1_lo = lo[b_idx, 0]
        order_i = sorted(range(3), key=lambda ii: len(u_acts[ii]))
        empty = False
        c216_info = None
        if star_cache is not None and M == 648 and b_idx in star_cache:
            Q, np_, sp_rows, tt_lo, tt_hi, pp_lo, pp_hi, use_sp, rep_idx, M0_r, Dc_r, r_sub, V4_rs_216, c216_info = star_cache[b_idx]
            K_r = len(r_sub)
            if 1 <= K_r <= 36 and Dc_r[r_sub].max() > math.radians(0.06):
                q_p = rep_idx[r_sub]
                sub_t_lo, sub_t_hi, sub_p_lo, sub_p_hi, sub_pos = [], [], [], [], []
                n_az_sp = min(16, max(6, np_))
                p_sp_edges = np.linspace(p4_lo, p4_hi, n_az_sp + 1)
                for idx_p in range(K_r):
                    qp = q_p[idx_p]
                    t0_p, t1_p = float(tt_lo[qp]), float(tt_hi[qp])
                    tm_p = 0.5 * (t0_p + t1_p)
                    if use_sp[qp]:
                        # Outer half split into n_az_sp azimuth cells; inner half is 1 South-Pole cap cell
                        for ka in range(n_az_sp):
                            sub_t_lo.append(t0_p); sub_t_hi.append(tm_p)
                            sub_p_lo.append(float(p_sp_edges[ka])); sub_p_hi.append(float(p_sp_edges[ka + 1]))
                            sub_pos.append(idx_p)
                        sub_t_lo.append(tm_p); sub_t_hi.append(t1_p)
                        sub_p_lo.append(float(p4_lo)); sub_p_hi.append(float(p4_hi))
                        sub_pos.append(idx_p)
                    elif K_r <= 24:
                        p0_p, p1_p = float(pp_lo[qp]), float(pp_hi[qp])
                        pm_p = 0.5 * (p0_p + p1_p)
                        for ta, tb in ((t0_p, tm_p), (tm_p, t1_p)):
                            for pa, pb in ((p0_p, pm_p), (pm_p, p1_p)):
                                sub_t_lo.append(ta); sub_t_hi.append(tb)
                                sub_p_lo.append(pa); sub_p_hi.append(pb)
                                sub_pos.append(idx_p)
                    else:
                        p0_p, p1_p = float(pp_lo[qp]), float(pp_hi[qp])
                        for ta, tb in ((t0_p, tm_p), (tm_p, t1_p)):
                            sub_t_lo.append(ta); sub_t_hi.append(tb)
                            sub_p_lo.append(p0_p); sub_p_hi.append(p1_p)
                            sub_pos.append(idx_p)
                if len(sub_t_lo) <= 144:
                    tt_lo = np.array(sub_t_lo, dtype=np.float64)
                    tt_hi = np.array(sub_t_hi, dtype=np.float64)
                    pp_lo = np.array(sub_p_lo, dtype=np.float64)
                    pp_hi = np.array(sub_p_hi, dtype=np.float64)
                    r_pos_216 = np.array(sub_pos, dtype=np.int32)
                    Q = len(tt_lo)
                    sp_rows = []
                    tt_m = 0.5 * (tt_lo + tt_hi)
                    pp_m = 0.5 * (pp_lo + pp_hi)
                    wt = 0.5 * (tt_hi - tt_lo)
                    wp = 0.5 * (pp_hi - pp_lo)
                    c_wp = np.cos(np.minimum(wp, math.pi))
                    g_lo = np.cos(tt_m) * np.cos(tt_lo) + c_wp * np.sin(tt_m) * np.sin(tt_lo)
                    g_hi = np.cos(tt_m) * np.cos(tt_hi) + c_wp * np.sin(tt_m) * np.sin(tt_hi)
                    g_min = np.minimum(g_lo, g_hi)
                    Dc_q = np.where(g_min >= 0.0, np.arccos(np.clip(g_min, -1.0, 1.0)), _dc_np(wt, max_sin(tt_lo, tt_hi) * wp))
                    Dc_sp = math.pi - tt_lo
                    use_sp = Dc_sp < Dc_q
                    Dc_r = np.where(use_sp, Dc_sp, Dc_q)
                    tt_m_eff = np.where(use_sp, math.pi - 1e-12, tt_m)
                    pp_m_eff = np.where(use_sp, 0.0, pp_m)
                    rep_idx = np.arange(Q, dtype=np.int32)
                    M0_r = rot(tt_m_eff, pp_m_eff, np.zeros(Q))
                    r_sub = np.arange(Q, dtype=np.int32)
                    V4_rs = np.repeat(V4_rs_216, 3, axis=1)[r_pos_216]
                else:
                    r_pos_216 = np.arange(K_r, dtype=np.int32)
                    V4_rs = np.repeat(V4_rs_216, 3, axis=1)
            else:
                r_pos_216 = np.arange(K_r, dtype=np.int32)
                V4_rs = np.repeat(V4_rs_216, 3, axis=1)
            C_r = M0_r[:, :, 2]
            D_r = Dc_r + sinR * wphi
            dms = np.empty((3, len(rep_idx)))
            for i in range(3):
                dms[i] = np.arccos(np.clip(C_r @ C123[i], -1.0, 1.0))
            sp_mask_r = use_sp[rep_idx[r_sub]]
            if sp_mask_r.any():
                V4_rs[sp_mask_r] &= valid[b_idx, 3][None, :]
        else:
            target_rad = max(0.30 * dc123_max, math.radians(0.04))
            nt = max(1, min(6, int(math.ceil((t4_hi - t4_lo) / (1.5 * target_rad)))))
            np_ = max(1, min(20, int(math.ceil(0.5 * (p4_hi - p4_lo) * max(float(max_sin(t4_lo, t4_hi)), math.sin(math.radians(0.8))) / target_rad))))
            if nt == 1 and np_ == 1:
                continue
            t_edges = np.linspace(t4_lo, t4_hi, nt + 1)
            p_edges = np.linspace(p4_lo, p4_hi, np_ + 1)
            tt_lo, pp_lo = np.meshgrid(t_edges[:-1], p_edges[:-1], indexing="ij")
            tt_hi, pp_hi = np.meshgrid(t_edges[1:], p_edges[1:], indexing="ij")
            tt_lo, tt_hi = tt_lo.ravel(), tt_hi.ravel()
            pp_lo, pp_hi = pp_lo.ravel(), pp_hi.ravel()
            Q = len(tt_lo)
            tt_m = 0.5 * (tt_lo + tt_hi)
            pp_m = 0.5 * (pp_lo + pp_hi)
            wt = 0.5 * (tt_hi - tt_lo)
            wp = 0.5 * (pp_hi - pp_lo)
            c_wp = np.cos(np.minimum(wp, math.pi))
            g_lo = np.cos(tt_m) * np.cos(tt_lo) + c_wp * np.sin(tt_m) * np.sin(tt_lo)
            g_hi = np.cos(tt_m) * np.cos(tt_hi) + c_wp * np.sin(tt_m) * np.sin(tt_hi)
            g_min = np.minimum(g_lo, g_hi)
            Dc_q = np.where(g_min >= 0.0, np.arccos(np.clip(g_min, -1.0, 1.0)), _dc_np(wt, max_sin(tt_lo, tt_hi) * wp))
            Dc_sp = math.pi - tt_lo
            use_sp = Dc_sp < Dc_q
            Dc_q = np.where(use_sp, Dc_sp, Dc_q)
            tt_m_eff = np.where(use_sp, math.pi - 1e-12, tt_m)
            pp_m_eff = np.where(use_sp, 0.0, pp_m)

            rep_mask = np.ones(Q, dtype=bool)
            sp_rows = []
            for r in range(nt):
                if use_sp[r * np_]:
                    rep_mask[r * np_ + 1 : (r + 1) * np_] = False
                    sp_rows.append(r)

            rep_idx = np.nonzero(rep_mask)[0]
            M0_r = rot(tt_m_eff[rep_idx], pp_m_eff[rep_idx], np.zeros(len(rep_idx)))
            C_r = M0_r[:, :, 2]
            Dc_r = Dc_q[rep_idx]
            D_r = Dc_r + sinR * wphi

            r_ok = np.ones(len(rep_idx), dtype=bool)
            dms = np.empty((3, len(rep_idx)))
            for i in range(3):
                d = np.arccos(np.clip(C_r @ C123[i], -1.0, 1.0))
                dms[i] = d
                r_ok &= (d + Dc123[i] + Dc_r + EPS >= t1_lo)
                if i == 0:
                    r_ok &= (d - Dc123[0] - Dc_r - EPS <= tt_hi[rep_idx])
            if not r_ok.any():
                alive[b_idx] = False
                continue

            r_sub = np.nonzero(r_ok)[0]
            V4_rs = np.ones((len(r_sub), M), dtype=bool)
            if nt == 1 and np_ == 1:
                V4_rs &= valid[b_idx, 3][None, :]
            else:
                sp_mask_r = use_sp[rep_idx[r_sub]]
                if sp_mask_r.any():
                    V4_rs[sp_mask_r] = valid[b_idx, 3][None, :]
            if G3 is not None and M in (G3.M, 3 * G3.M):
                scale_m = M // G3.M
                k0 = np.clip(np.floor((tt_m_eff[rep_idx[r_sub]] - G3.dmin) / G3.hd).astype(int), 0, G3.nd - 1)
                dd0 = np.abs(tt_m_eff[rep_idx[r_sub]] - (G3.dmin + (k0 + 0.5) * G3.hd))
                bm0 = np.mod(pp_m_eff[rep_idx[r_sub]], T120)
                b0_0 = np.clip(np.floor(bm0 / G3.hphi).astype(int), 0, G3.M - 1)
                db0 = np.abs(bm0 - (b0_0 + 0.5) * G3.hphi)
                th0 = (Dc_r[r_sub] + sinR * G3.wphi + dd0 + sinR * db0 + EPS)[:, None]
                v4_g3 = (G3.P[k0[:, None], b0_0[:, None], G3.arM[None, :]] <= th0) | (tt_m_eff[rep_idx[r_sub]] >= G3.dmax)[:, None]
                V4_rs &= np.repeat(v4_g3, scale_m, axis=1) if scale_m > 1 else v4_g3

            if G3 is not None and M in (G3.M, 3 * G3.M):
                scale_m = M // G3.M
                for i in order_i:
                    u_act_g3 = np.unique(u_acts[i] // scale_m)
                    dm_iq = dms[i, r_sub]
                    if (dm_iq >= G3.dmax).all():
                        continue
                    G_rel = np.einsum("ki,qkj->qij", M0[b_idx, i], M0_r[r_sub])
                    b0_rad = np.mod(np.arctan2(G_rel[:, 1, 2], G_rel[:, 0, 2]), T120)
                    s0_rad = np.mod(np.arctan2(G_rel[:, 2, 1], -G_rel[:, 2, 0]), T120)
                    k = np.clip(np.floor((dm_iq - G3.dmin) / G3.hd).astype(int), 0, G3.nd - 1)
                    dd = np.abs(dm_iq - (G3.dmin + (k + 0.5) * G3.hd))
                    b0 = np.rint(b0_rad / G3.hphi).astype(int)
                    db = np.abs(b0_rad - b0 * G3.hphi)
                    s0 = np.rint(s0_rad / G3.hphi).astype(int)
                    ds = np.abs(s0_rad - s0 * G3.hphi)
                    thresh = (Dc123[i] + Dc_r[r_sub] + 2.0 * sinR * G3.wphi + dd + sinR * (db + ds) + EPS)[:, None, None]
                    u_tab = (b0[:, None] - 1 - u_act_g3[None, :]) % G3.M
                    v_tab = (s0[:, None] + G3.arM[None, :]) % G3.M
                    C_qi = (G3.P[k[:, None, None], u_tab[:, :, None], v_tab[:, None, :]] <= thresh) | (dm_iq >= G3.dmax)[:, None, None]
                    v4_g3 = C_qi.any(axis=1)
                    V4_rs &= np.repeat(v4_g3, scale_m, axis=1) if scale_m > 1 else v4_g3
                    alive_r = V4_rs.any(axis=1)
                    if not alive_r.any():
                        empty = True
                        break
                    if not alive_r.all():
                        r_sub = r_sub[alive_r]
                        V4_rs = V4_rs[alive_r]
                if empty:
                    alive[b_idx] = False
                    continue

        # Exact float64 test on all surviving representative cells r_sub (since South-Pole cap rings are already deduplicated to 1 cell per ring!)
        if len(r_sub) <= 144:
            C_qi_ex = [None, None, None]
            v4_cur = np.nonzero(V4_rs.any(axis=0))[0]
            if len(v4_cur) == 0:
                alive[b_idx] = False
                continue
            V4_sub = V4_rs[:, v4_cur].copy()
            for i in order_i:
                u_act = u_acts[i]
                dm_iq = dms[i, r_sub]
                G_rel = np.einsum("ki,qkj->qij", M0[b_idx, i], M0_r[r_sub])
                b0_rad = np.arctan2(G_rel[:, 1, 2], G_rel[:, 0, 2])
                s0_rad = np.arctan2(G_rel[:, 2, 1], -G_rel[:, 2, 0])
                C_qi = np.ones((len(r_sub), len(u_act), len(v4_cur)), dtype=bool)
                if M == 648 and c216_info is not None and c216_info[0][i] is not None:
                    u_m216, v_m216, C_q216 = c216_info[0][i], c216_info[1], c216_info[2][i]
                    ui_216 = u_m216[u_act // 3]
                    vi_216 = v_m216[v4_cur // 3]
                    valid_uv = (ui_216 >= 0)[:, None] & (vi_216 >= 0)[None, :]
                    ui_c = np.maximum(ui_216, 0)
                    vi_c = np.maximum(vi_216, 0)
                    C_qi &= C_q216[r_pos_216[:, None, None], ui_c[None, :, None], vi_c[None, None, :]] & valid_uv[None, :, :] & V4_sub[:, None, :]
                elif G3 is not None and M in (G3.M, 3 * G3.M):
                    sc_m = M // G3.M
                    b0_m = np.mod(b0_rad, T120)
                    s0_m = np.mod(s0_rad, T120)
                    k_g = np.clip(np.floor((dm_iq - G3.dmin) / G3.hd).astype(int), 0, G3.nd - 1)
                    dd_g = np.abs(dm_iq - (G3.dmin + (k_g + 0.5) * G3.hd))
                    b0_g = np.rint(b0_m / G3.hphi).astype(int)
                    db_g = np.abs(b0_m - b0_g * G3.hphi)
                    s0_g = np.rint(s0_m / G3.hphi).astype(int)
                    ds_g = np.abs(s0_m - s0_g * G3.hphi)
                    th_g = (Dc123[i] + Dc_r[r_sub] + 2.0 * sinR * G3.wphi + dd_g + sinR * (db_g + ds_g) + EPS)[:, None, None]
                    u_tg = (b0_g[:, None] - 1 - (u_act // sc_m)[None, :]) % G3.M
                    v_tg = (s0_g[:, None] + (v4_cur // sc_m)[None, :]) % G3.M
                    C_qi &= (G3.P[k_g[:, None, None], u_tg[:, :, None], v_tg[:, None, :]] <= th_g) | (dm_iq >= G3.dmax)[:, None, None]
                    C_qi &= V4_sub[:, None, :]
                q_idx, u_ii, v_jj = np.nonzero(C_qi & (dm_iq < 2 * F.R)[:, None, None])
                C_qi[:] = (dm_iq >= 2 * F.R)[:, None, None]
                if len(q_idx):
                    beta_s = b0_rad[q_idx] - phi_grid[u_act[u_ii]]
                    sig_s = s0_rad[q_idx] + phi_grid[v4_cur[v_jj]]
                    dm_s = dm_iq[q_idx]
                    cb_s, sb_s = np.cos(beta_s), np.sin(beta_s)
                    Rzb_s = np.zeros((len(beta_s), 3, 3))
                    Rzb_s[:, 0, 0] = cb_s; Rzb_s[:, 0, 1] = sb_s
                    Rzb_s[:, 1, 0] = -sb_s; Rzb_s[:, 1, 1] = cb_s
                    Rzb_s[:, 2, 2] = 1.0
                    na_s = np.einsum("nmk,ek->nem", Rzb_s, F.N0)
                    va_s = np.einsum("nmk,vk->nvm", Rzb_s, V0)
                    ua_s = np.einsum("nmk,vk->nvm", Rzb_s, U0)
                    M_ds_s = rot(dm_s, np.zeros(len(dm_s)), sig_s)
                    vb_s = np.einsum("nmk,vk->nvm", M_ds_s, V0)
                    ub_s = np.einsum("nmk,vk->nvm", M_ds_s, U0)
                    nb_s = np.einsum("nmk,ek->nem", M_ds_s, F.N0)
                    h1_s = _maxmin_fast(np.einsum("nkm,nem->nek", na_s, vb_s),
                                        np.einsum("nkm,nem->nek", na_s, ub_s), F.L)
                    sin_th_s = np.sin(np.minimum(D123[i] + D_r[r_sub[q_idx]] + EPS, 0.5 * math.pi))
                    m1 = h1_s <= sin_th_s
                    if m1.any():
                        idx1 = np.nonzero(m1)[0]
                        h2_s = _maxmin_fast(np.einsum("nkm,nem->nek", nb_s[idx1], va_s[idx1]),
                                            np.einsum("nkm,nem->nek", nb_s[idx1], ua_s[idx1]), F.L)
                        m2 = h2_s <= sin_th_s[idx1]
                        idx12 = idx1[m2]
                        C_qi[q_idx[idx12], u_ii[idx12], v_jj[idx12]] = True
                C_qi_ex[i] = C_qi
                V4_sub &= C_qi.any(axis=1)
                alive_r = V4_sub.any(axis=1)
                if not alive_r.any():
                    empty = True
                    break
                alive_v = V4_sub.any(axis=0)
                if not alive_r.all() or not alive_v.all():
                    r_sub = r_sub[alive_r]
                    if M == 648 and c216_info is not None:
                        r_pos_216 = r_pos_216[alive_r]
                    v4_cur = v4_cur[alive_v]
                    V4_sub = V4_sub[alive_r][:, alive_v]
                    for prev_i in order_i:
                        if C_qi_ex[prev_i] is not None:
                            C_qi_ex[prev_i] = C_qi_ex[prev_i][alive_r][:, :, alive_v]
                        if prev_i == i:
                            break
            if empty:
                alive[b_idx] = False
                continue
            if compat_map is not None and b_idx in compat_map:
                cmap = compat_map[b_idx]
                U_r = [(C_qi_ex[i] & V4_sub[:, None, :]).any(axis=2) for i in range(3)]
                for _ in range(2):
                    for (ii, jj), C_ij in cmap.items():
                        M_ij = C_ij[None, :, :] & U_r[ii][:, :, None] & U_r[jj][:, None, :]
                        U_r[ii] = M_ij.any(axis=2)
                        U_r[jj] = M_ij.any(axis=1)
                    for i in range(3):
                        V4_sub &= (C_qi_ex[i] & U_r[i][:, :, None]).any(axis=1)
                    for i in range(3):
                        U_r[i] &= (C_qi_ex[i] & V4_sub[:, None, :]).any(axis=2)
                alive_r = V4_sub.any(axis=1) & U_r[0].any(axis=1) & U_r[1].any(axis=1) & U_r[2].any(axis=1)
                if not alive_r.any():
                    alive[b_idx] = False
                    continue
                for i in range(3):
                    valid[b_idx, i, u_acts[i]] = U_r[i][alive_r].any(axis=0)
                r_sub = r_sub[alive_r]
                if M == 648 and c216_info is not None:
                    r_pos_216 = r_pos_216[alive_r]
                V4_sub = V4_sub[alive_r]
                for k_i in range(3):
                    if C_qi_ex[k_i] is not None:
                        C_qi_ex[k_i] = C_qi_ex[k_i][alive_r]
            if dc123_max >= math.radians(0.03) and len(r_sub) <= 144:
                m_v4_c2 = V4_sub.any(axis=0)
                v4_c2 = v4_cur[m_v4_c2]
                V4_s2 = V4_sub[:, m_v4_c2].copy()
                for k_i in range(3):
                    if C_qi_ex[k_i] is not None:
                        C_qi_ex[k_i] = C_qi_ex[k_i][:, :, m_v4_c2]
                S_list = [False, False, False]
                tti_lo_l, tti_hi_l, ppi_lo_l, ppi_hi_l = [None] * 3, [None] * 3, [None] * 3, [None] * 3
                s_idx_l, u_orig_l, C_su_q_l = [None] * 3, [None] * 3, [None] * 3
                M0_i_l, Di_l, u_su_l, Dci_l = [None] * 3, [None] * 3, [None] * 3, [None] * 3
                M0_r_s = M0_r[r_sub]
                Dc_r_s = Dc_r[r_sub]
                D_r_s = D_r[r_sub]
                sc_m2 = M // G3.M if (G3 is not None and M in (G3.M, 3 * G3.M)) else 0
                for i in order_i:
                    ti_lo, ti_hi = lo[b_idx, 2 * i], hi[b_idx, 2 * i]
                    pi_lo, pi_hi = lo[b_idx, 2 * i + 1], hi[b_idx, 2 * i + 1]
                    ns_t = 4 if (ti_hi - ti_lo) > math.radians(0.18) else (3 if (ti_hi - ti_lo) > math.radians(0.09) else (2 if (ti_hi - ti_lo) > math.radians(0.04) else 1))
                    ns_p = 3 if (pi_hi - pi_lo) * max_sin(ti_lo, ti_hi) > math.radians(0.12) else (2 if (pi_hi - pi_lo) * max_sin(ti_lo, ti_hi) > math.radians(0.04) else 1)
                    ti_e = np.linspace(ti_lo, ti_hi, ns_t + 1)
                    pi_e = np.linspace(pi_lo, pi_hi, ns_p + 1)
                    tti_lo, ppi_lo = np.meshgrid(ti_e[:-1], pi_e[:-1], indexing="ij")
                    tti_hi, ppi_hi = np.meshgrid(ti_e[1:], pi_e[1:], indexing="ij")
                    tti_lo, tti_hi = tti_lo.ravel(), tti_hi.ravel()
                    ppi_lo, ppi_hi = ppi_lo.ravel(), ppi_hi.ravel()
                    tti_lo_l[i], tti_hi_l[i], ppi_lo_l[i], ppi_hi_l[i] = tti_lo, tti_hi, ppi_lo, ppi_hi
                    tti_m = 0.5 * (tti_lo + tti_hi)
                    ppi_m = 0.5 * (ppi_lo + ppi_hi)
                    wti = 0.5 * (tti_hi - tti_lo)
                    wpi = 0.5 * (ppi_hi - ppi_lo)
                    c_wpi = np.cos(np.minimum(wpi, math.pi))
                    g_mini = np.minimum(
                        np.cos(tti_m) * np.cos(tti_lo) + c_wpi * np.sin(tti_m) * np.sin(tti_lo),
                        np.cos(tti_m) * np.cos(tti_hi) + c_wpi * np.sin(tti_m) * np.sin(tti_hi),
                    )
                    Dci = np.where(g_mini >= 0.0, np.arccos(np.clip(g_mini, -1.0, 1.0)), _dc_np(wti, max_sin(tti_lo, tti_hi) * wpi))
                    Di = Dci + sinR * wphi
                    M0_i = rot(tti_m, ppi_m, np.zeros(len(tti_m)))
                    M0_i_l[i], Di_l[i], Dci_l[i] = M0_i, Di, Dci
                    u_act_i = u_acts[i]
                    S_cnt = len(tti_m)
                    U_cnt = len(u_act_i)
                    tm_su = np.repeat(tti_m, U_cnt)
                    pm_su = np.repeat(ppi_m, U_cnt)
                    ph_su = np.tile(phi_grid[u_act_i], S_cnt)
                    pen0 = penetration(F, tm_su, pm_su, ph_su).reshape(S_cnt, U_cnt)
                    valid_su = (pen0 <= (Di[:, None] + EPS)) | (tti_m >= 2 * F.R)[:, None]
                    s_idx, uu_idx = np.nonzero(valid_su)
                    if len(s_idx) == 0:
                        V4_s2[:] = False
                        break
                    u_su = u_act_i[uu_idx]
                    u_su_l[i] = u_su
                    G_rel_sq = np.einsum("ski,qkj->sqij", M0_i, M0_r_s)
                    dm_sq = np.arccos(np.clip(G_rel_sq[:, :, 2, 2], -1.0, 1.0))
                    b0_sq = np.arctan2(G_rel_sq[:, :, 1, 2], G_rel_sq[:, :, 0, 2])
                    s0_sq = np.arctan2(G_rel_sq[:, :, 2, 1], -G_rel_sq[:, :, 2, 0])
                    c_t1_sq = (dm_sq[s_idx, :] + Dci[s_idx, None] + Dc_r_s[None, :] + EPS >= t1_lo)
                    if i == 0:
                        c_t1_sq &= (dm_sq[s_idx, :] - Dci[s_idx, None] - Dc_r_s[None, :] - EPS <= tt_hi[rep_idx[r_sub]][None, :])
                    C_su_q = c_t1_sq[:, :, None] & C_qi_ex[i][:, uu_idx, :].transpose(1, 0, 2) & V4_s2[None, :, :]
                    if M == 648 and c216_info is not None and c216_info[3][i] is not None:
                        u_m216, v_m216, C_su216 = c216_info[0][i], c216_info[1], c216_info[3][i]
                        ui_s2 = np.maximum(u_m216[u_su // 3], 0)
                        vi_s2 = np.maximum(v_m216[v4_c2 // 3], 0)
                        v_uv2 = (u_m216[u_su // 3] >= 0)[:, None, None] & (v_m216[v4_c2 // 3] >= 0)[None, None, :]
                        C_su_q &= C_su216[s_idx[:, None, None], r_pos_216[None, :, None], ui_s2[:, None, None], vi_s2[None, None, :]] & v_uv2
                    elif sc_m2:
                        b0_m2 = np.mod(b0_sq, T120)
                        s0_m2 = np.mod(s0_sq, T120)
                        k_g2 = np.clip(np.floor((dm_sq - G3.dmin) / G3.hd).astype(int), 0, G3.nd - 1)
                        dd_g2 = np.abs(dm_sq - (G3.dmin + (k_g2 + 0.5) * G3.hd))
                        b0_g2 = np.rint(b0_m2 / G3.hphi).astype(int)
                        db_g2 = np.abs(b0_m2 - b0_g2 * G3.hphi)
                        s0_g2 = np.rint(s0_m2 / G3.hphi).astype(int)
                        ds_g2 = np.abs(s0_m2 - s0_g2 * G3.hphi)
                        th_g2 = (Dci[:, None] + Dc_r_s[None, :] + 2.0 * sinR * G3.wphi + dd_g2 + sinR * (db_g2 + ds_g2) + EPS)[s_idx, :, None]
                        u_tg2 = (b0_g2[s_idx, :] - 1 - (u_su // sc_m2)[:, None]) % G3.M
                        v_tg2 = (s0_g2[:, :, None] + (v4_c2 // sc_m2)[None, None, :]) % G3.M
                        C_su_q &= (G3.P[k_g2[s_idx, :, None], u_tg2[:, :, None], v_tg2[s_idx, :, :]] <= th_g2) | (dm_sq[s_idx, :] >= G3.dmax)[:, :, None]
                    su_ii, q_jj, v_kk = np.nonzero(C_su_q & (dm_sq[s_idx, :] < 2 * F.R)[:, :, None])
                    C_su_q[:] = c_t1_sq[:, :, None] & (dm_sq[s_idx, :] >= 2 * F.R)[:, :, None] & V4_s2[None, :, :]
                    if len(su_ii):
                        s_real = s_idx[su_ii]
                        beta_n = b0_sq[s_real, q_jj] - phi_grid[u_su[su_ii]]
                        sig_n = s0_sq[s_real, q_jj] + phi_grid[v4_c2[v_kk]]
                        dm_n = dm_sq[s_real, q_jj]
                        cb_n, sb_n = np.cos(beta_n), np.sin(beta_n)
                        Rzb_n = np.zeros((len(beta_n), 3, 3))
                        Rzb_n[:, 0, 0] = cb_n; Rzb_n[:, 0, 1] = sb_n
                        Rzb_n[:, 1, 0] = -sb_n; Rzb_n[:, 1, 1] = cb_n
                        Rzb_n[:, 2, 2] = 1.0
                        na_n = np.einsum("nmk,ek->nem", Rzb_n, F.N0)
                        va_n = np.einsum("nmk,vk->nvm", Rzb_n, V0)
                        ua_n = np.einsum("nmk,vk->nvm", Rzb_n, U0)
                        M_ds_n = rot(dm_n, np.zeros(len(dm_n)), sig_n)
                        vb_n = np.einsum("nmk,vk->nvm", M_ds_n, V0)
                        ub_n = np.einsum("nmk,vk->nvm", M_ds_n, U0)
                        nb_n = np.einsum("nmk,ek->nem", M_ds_n, F.N0)
                        h1_n = _maxmin_fast(np.einsum("nkm,nem->nek", na_n, vb_n),
                                            np.einsum("nkm,nem->nek", na_n, ub_n), F.L)
                        sin_th_n = np.sin(np.minimum(Di[s_real] + D_r_s[q_jj] + EPS, 0.5 * math.pi))
                        m1_n = h1_n <= sin_th_n
                        if m1_n.any():
                            idx1_n = np.nonzero(m1_n)[0]
                            h2_n = _maxmin_fast(np.einsum("nkm,nem->nek", nb_n[idx1_n], va_n[idx1_n]),
                                                np.einsum("nkm,nem->nek", nb_n[idx1_n], ua_n[idx1_n]), F.L)
                            idx12_n = idx1_n[h2_n <= sin_th_n[idx1_n]]
                            C_su_q[su_ii[idx12_n], q_jj[idx12_n], v_kk[idx12_n]] = True
                    V4_s2 &= C_su_q.any(axis=0)
                    alive_q2 = V4_s2.any(axis=1)
                    if not alive_q2.any():
                        V4_s2[:] = False
                        break
                    alive_v2 = V4_s2.any(axis=0)
                    s_idx_l[i] = s_idx
                    u_orig_l[i] = uu_idx
                    C_su_q_l[i] = C_su_q
                    S_list[i] = True
                    if not alive_q2.all() or not alive_v2.all():
                        r_sub = r_sub[alive_q2]
                        if M == 648 and c216_info is not None:
                            r_pos_216 = r_pos_216[alive_q2]
                        v4_c2 = v4_c2[alive_v2]
                        V4_sub = V4_sub[alive_q2]
                        V4_s2 = V4_s2[alive_q2][:, alive_v2]
                        M0_r_s = M0_r_s[alive_q2]
                        Dc_r_s = Dc_r_s[alive_q2]
                        D_r_s = D_r_s[alive_q2]
                        for prev_i in order_i:
                            if C_qi_ex[prev_i] is not None:
                                C_qi_ex[prev_i] = C_qi_ex[prev_i][alive_q2][:, :, alive_v2]
                            if C_su_q_l[prev_i] is not None:
                                C_su_q_l[prev_i] = C_su_q_l[prev_i][:, alive_q2, :][:, :, alive_v2]
                if not V4_s2.any():
                    alive[b_idx] = False
                    continue
                if all(S_list):
                    su_q_l = [None, None, None]
                    su_act_l = [None, None, None]
                    for i in range(3):
                        C_su_q_l[i] &= V4_s2[None, :, :]
                        su_q = C_su_q_l[i].any(axis=2)
                        su_act = np.nonzero(su_q.any(axis=1))[0]
                        if len(su_act) == 0:
                            V4_s2[:] = False
                            break
                        su_q_l[i] = su_q
                        su_act_l[i] = su_act
                    if V4_s2.any() and all(x is not None and len(x) <= 160 for x in su_act_l):
                        C_pair = {}
                        for ii, jj in ((0, 1), (0, 2), (1, 2)):
                            sa_i, sa_j = su_act_l[ii], su_act_l[jj]
                            si_a, sj_a = s_idx_l[ii][sa_i], s_idx_l[jj][sa_j]
                            ui_a, uj_a = u_su_l[ii][sa_i], u_su_l[jj][sa_j]
                            uo_i, uo_j = u_orig_l[ii][sa_i], u_orig_l[jj][sa_j]
                            G_ij = np.einsum("aki,bkj->abij", M0_i_l[ii], M0_i_l[jj])
                            dm_ij = np.arccos(np.clip(G_ij[:, :, 2, 2], -1.0, 1.0))
                            b0_ij = np.arctan2(G_ij[:, :, 1, 2], G_ij[:, :, 0, 2])
                            s0_ij = np.arctan2(G_ij[:, :, 2, 1], -G_ij[:, :, 2, 0])
                            dm_sub = dm_ij[si_a[:, None], sj_a[None, :]]
                            c_t1 = dm_sub + Dci_l[ii][si_a][:, None] + Dci_l[jj][sj_a][None, :] + EPS >= t1_lo
                            cand_ij = c_t1.copy()
                            if compat_map is not None and b_idx in compat_map and (ii, jj) in compat_map[b_idx]:
                                cand_ij &= compat_map[b_idx][(ii, jj)][uo_i[:, None], uo_j[None, :]]
                            if sc_m2:
                                b0_mp = np.mod(b0_ij, T120)
                                s0_mp = np.mod(s0_ij, T120)
                                k_gp = np.clip(np.floor((dm_ij - G3.dmin) / G3.hd).astype(int), 0, G3.nd - 1)
                                dd_gp = np.abs(dm_ij - (G3.dmin + (k_gp + 0.5) * G3.hd))
                                b0_gp = np.rint(b0_mp / G3.hphi).astype(int)
                                db_gp = np.abs(b0_mp - b0_gp * G3.hphi)
                                s0_gp = np.rint(s0_mp / G3.hphi).astype(int)
                                ds_gp = np.abs(s0_mp - s0_gp * G3.hphi)
                                th_gp = (Dci_l[ii][:, None] + Dci_l[jj][None, :] + 2.0 * sinR * G3.wphi + dd_gp + sinR * (db_gp + ds_gp) + EPS)[si_a[:, None], sj_a[None, :]]
                                u_tgp = (b0_gp[si_a[:, None], sj_a[None, :]] - 1 - (ui_a // sc_m2)[:, None]) % G3.M
                                v_tgp = (s0_gp[si_a[:, None], sj_a[None, :]] + (uj_a // sc_m2)[None, :]) % G3.M
                                cand_ij &= (G3.P[k_gp[si_a[:, None], sj_a[None, :]], u_tgp, v_tgp] <= th_gp) | (dm_sub >= G3.dmax)
                            ai, aj = np.nonzero(cand_ij & (dm_sub < 2 * F.R))
                            Cp = c_t1 & (dm_sub >= 2 * F.R)
                            if len(ai):
                                s_ii, s_jj = si_a[ai], sj_a[aj]
                                beta_p = b0_ij[s_ii, s_jj] - phi_grid[ui_a[ai]]
                                sig_p = s0_ij[s_ii, s_jj] + phi_grid[uj_a[aj]]
                                dm_p = dm_ij[s_ii, s_jj]
                                cb_p, sb_p = np.cos(beta_p), np.sin(beta_p)
                                Rzb_p = np.zeros((len(beta_p), 3, 3))
                                Rzb_p[:, 0, 0] = cb_p; Rzb_p[:, 0, 1] = sb_p
                                Rzb_p[:, 1, 0] = -sb_p; Rzb_p[:, 1, 1] = cb_p
                                Rzb_p[:, 2, 2] = 1.0
                                na_p = np.einsum("nmk,ek->nem", Rzb_p, F.N0)
                                va_p = np.einsum("nmk,vk->nvm", Rzb_p, V0)
                                ua_p = np.einsum("nmk,vk->nvm", Rzb_p, U0)
                                M_ds_p = rot(dm_p, np.zeros(len(dm_p)), sig_p)
                                vb_p = np.einsum("nmk,vk->nvm", M_ds_p, V0)
                                ub_p = np.einsum("nmk,vk->nvm", M_ds_p, U0)
                                nb_p = np.einsum("nmk,ek->nem", M_ds_p, F.N0)
                                h1_p = _maxmin_fast(np.einsum("nkm,nem->nek", na_p, vb_p),
                                                    np.einsum("nkm,nem->nek", na_p, ub_p), F.L)
                                sin_th_p = np.sin(np.minimum(Di_l[ii][s_ii] + Di_l[jj][s_jj] + EPS, 0.5 * math.pi))
                                m1_p = h1_p <= sin_th_p
                                if m1_p.any():
                                    idx1_p = np.nonzero(m1_p)[0]
                                    h2_p = _maxmin_fast(np.einsum("nkm,nem->nek", nb_p[idx1_p], va_p[idx1_p]),
                                                        np.einsum("nkm,nem->nek", nb_p[idx1_p], ua_p[idx1_p]), F.L)
                                    idx12_p = idx1_p[h2_p <= sin_th_p[idx1_p]]
                                    Cp[ai[idx12_p], aj[idx12_p]] = True
                            C_pair[(ii, jj)] = Cp
                        sub_q = [su_q_l[i][su_act_l[i]] for i in range(3)]
                        for _ in range(2):
                            for (ii, jj), Cp in C_pair.items():
                                M_p = Cp[:, :, None] & sub_q[ii][:, None, :] & sub_q[jj][None, :, :]
                                sub_q[ii] = M_p.any(axis=1)
                                sub_q[jj] = M_p.any(axis=0)
                            for i in range(3):
                                sa_i = su_act_l[i]
                                C_su_q_l[i][sa_i] &= sub_q[i][:, :, None] & V4_s2[None, :, :]
                                V4_s2 &= C_su_q_l[i][sa_i].any(axis=0)
                            for i in range(3):
                                sa_i = su_act_l[i]
                                C_su_q_l[i][sa_i] &= V4_s2[None, :, :]
                                sub_q[i] = C_su_q_l[i][sa_i].any(axis=2)
                keep_s2 = V4_s2.any(axis=1)
                if not keep_s2.any():
                    alive[b_idx] = False
                    continue
                box_contracted = [False, False, False]
                for i in range(3):
                    if not S_list[i]:
                        continue
                    C_i = C_su_q_l[i][:, keep_s2, :] & V4_s2[None, keep_s2, :]
                    su_alive = C_i.any(axis=(1, 2))
                    if not su_alive.any():
                        alive[b_idx] = False
                        break
                    u_surv = u_su_l[i][su_alive]
                    m_u = np.zeros(M, dtype=bool)
                    m_u[u_surv] = True
                    valid[b_idx, i] &= m_u
                    s_surv = s_idx_l[i][su_alive]
                    ti_lo, ti_hi = lo[b_idx, 2 * i], hi[b_idx, 2 * i]
                    pi_lo, pi_hi = lo[b_idx, 2 * i + 1], hi[b_idx, 2 * i + 1]
                    new_ti_lo, new_ti_hi = float(tti_lo_l[i][s_surv].min()), float(tti_hi_l[i][s_surv].max())
                    new_pi_lo, new_pi_hi = float(ppi_lo_l[i][s_surv].min()), float(ppi_hi_l[i][s_surv].max())
                    if new_ti_lo > ti_lo + 1e-12 or new_ti_hi < ti_hi - 1e-12 or new_pi_lo > pi_lo + 1e-12 or new_pi_hi < pi_hi - 1e-12:
                        box_contracted[i] = True
                        lo[b_idx, 2 * i], hi[b_idx, 2 * i] = new_ti_lo, new_ti_hi
                        lo[b_idx, 2 * i + 1], hi[b_idx, 2 * i + 1] = new_pi_lo, new_pi_hi
                        tmi = 0.5 * (new_ti_lo + new_ti_hi)
                        pmi = 0.5 * (new_pi_lo + new_pi_hi)
                        wti_n = 0.5 * (new_ti_hi - new_ti_lo)
                        wpi_n = 0.5 * (new_pi_hi - new_pi_lo)
                        cwpi_n = math.cos(min(wpi_n, math.pi))
                        gmini_n = min(
                            math.cos(tmi) * math.cos(new_ti_lo) + cwpi_n * math.sin(tmi) * math.sin(new_ti_lo),
                            math.cos(tmi) * math.cos(new_ti_hi) + cwpi_n * math.sin(tmi) * math.sin(new_ti_hi),
                        )
                        Dc[b_idx, i] = math.acos(max(-1.0, min(1.0, gmini_n))) if gmini_n >= 0.0 else _dc_f(wti_n, float(max_sin(new_ti_lo, new_ti_hi)) * wpi_n)
                        t_m[b_idx, i] = tmi
                        psi_m[b_idx, i] = pmi
                        M0[b_idx, i] = rot(np.array([tmi]), np.array([pmi]), np.zeros(1))[0]
                if not alive[b_idx]:
                    continue
                for p_idx, (ii, jj) in enumerate(pairs_ij):
                    dm_pairs[b_idx, p_idx] = math.acos(max(-1.0, min(1.0, float((M0[b_idx, ii, :, 2] * M0[b_idx, jj, :, 2]).sum()))))
                r_sub = r_sub[keep_s2]
                for k_i in range(3):
                    if C_qi_ex[k_i] is not None:
                        C_qi_ex[k_i] = C_qi_ex[k_i][keep_s2]
                if M == 216 and star_cache is not None:
                    u_map_l, C_qi_l, C_su_l = [None] * 3, [None] * 3, [None] * 3
                    v_map = np.full(216, -1, dtype=np.int32)
                    v_map[v4_c2] = np.arange(len(v4_c2), dtype=np.int32)
                    for k_i in range(3):
                        if not box_contracted[k_i]:
                            u_m = np.full(216, -1, dtype=np.int32)
                            u_m[u_acts[k_i]] = np.arange(len(u_acts[k_i]), dtype=np.int32)
                            u_map_l[k_i] = u_m
                            C_qi_l[k_i] = C_qi_ex[k_i] & V4_s2[keep_s2, None, :]
                            if S_list[k_i]:
                                S_cnt_k = len(tti_lo_l[k_i])
                                C_su_full = np.zeros((S_cnt_k, len(r_sub), len(u_acts[k_i]), len(v4_c2)), dtype=bool)
                                C_su_full[s_idx_l[k_i], :, u_orig_l[k_i], :] = C_su_q_l[k_i][:, keep_s2, :] & V4_s2[None, keep_s2, :]
                                C_su_l[k_i] = C_su_full
                    c216_save = (u_map_l, v_map, C_qi_l, C_su_l)
                V4_sub = np.zeros((len(r_sub), len(v4_cur)), dtype=bool)
                V4_sub[:, np.isin(v4_cur, v4_c2)] = V4_s2[keep_s2]
            elif M == 216 and star_cache is not None:
                u_map_l, C_qi_l, C_su_l = [None] * 3, [None] * 3, [None] * 3
                v_map = np.full(216, -1, dtype=np.int32)
                v_map[v4_cur] = np.arange(len(v4_cur), dtype=np.int32)
                for k_i in range(3):
                    u_m = np.full(216, -1, dtype=np.int32)
                    u_m[u_acts[k_i]] = np.arange(len(u_acts[k_i]), dtype=np.int32)
                    u_map_l[k_i] = u_m
                    C_qi_l[k_i] = C_qi_ex[k_i] & V4_sub[:, None, :]
                c216_save = (u_map_l, v_map, C_qi_l, C_su_l)
            V4_rs = np.zeros((len(r_sub), M), dtype=bool)
            V4_rs[:, v4_cur] = V4_sub
        if False:
            for i in order_i:
                u_act = u_acts[i]
                dm_iq = dms[i, r_sub]
                v4_cur = np.nonzero(V4_rs.any(axis=0))[0]
                if len(v4_cur) == 0:
                    empty = True
                    break
                G_rel = np.einsum("ki,qkj->qij", M0[b_idx, i], M0_r[r_sub])
                b0_rad = np.arctan2(G_rel[:, 1, 2], G_rel[:, 0, 2])
                s0_rad = np.arctan2(G_rel[:, 2, 1], -G_rel[:, 2, 0])
                beta_qu = (b0_rad[:, None] - phi_grid[u_act][None, :]).ravel()
                cb, sb = np.cos(beta_qu), np.sin(beta_qu)
                Rzb_T = np.zeros((len(beta_qu), 3, 3))
                Rzb_T[:, 0, 0] = cb; Rzb_T[:, 0, 1] = sb
                Rzb_T[:, 1, 0] = -sb; Rzb_T[:, 1, 1] = cb
                Rzb_T[:, 2, 2] = 1.0
                N_A = np.einsum("bmk,ek->bem", Rzb_T, F.N0).reshape(len(r_sub), len(u_act), 3, 3)
                V_A = np.einsum("bmk,vk->bvm", Rzb_T, V0).reshape(len(r_sub), len(u_act), 3, 3)
                U_A = np.einsum("bmk,vk->bvm", Rzb_T, U0).reshape(len(r_sub), len(u_act), 3, 3)

                sig_qv = (s0_rad[:, None] + phi_grid[v4_cur][None, :]).ravel()
                dm_qv = np.repeat(dm_iq, len(v4_cur))
                M_ds = rot(dm_qv, np.zeros(len(dm_qv)), sig_qv)
                V_B = np.einsum("smk,vk->svm", M_ds, V0).reshape(len(r_sub), len(v4_cur), 3, 3)
                U_B = np.einsum("smk,vk->svm", M_ds, U0).reshape(len(r_sub), len(v4_cur), 3, 3)
                N_B = np.einsum("smk,ek->sem", M_ds, F.N0).reshape(len(r_sub), len(v4_cur), 3, 3)

                h1 = _maxmin_fast(np.einsum("qukm,qvem->quvek", N_A, V_B),
                                  np.einsum("qukm,qvem->quvek", N_A, U_B), F.L)
                h2 = _maxmin_fast(np.einsum("qvkm,quem->quvek", N_B, V_A),
                                  np.einsum("qvkm,quem->quvek", N_B, U_A), F.L)
                sin_th = np.sin(np.minimum(D123[i] + D_r[r_sub] + EPS, 0.5 * math.pi))[:, None, None]
                C_qi = (np.maximum(h1, h2) <= sin_th) | (dm_iq >= 2 * F.R)[:, None, None]
                V4_rs[:, v4_cur] &= C_qi.any(axis=1)
                alive_r = V4_rs.any(axis=1)
                if not alive_r.any():
                    empty = True
                    break
                if not alive_r.all():
                    r_sub = r_sub[alive_r]
                    V4_rs = V4_rs[alive_r]
            if empty:
                alive[b_idx] = False
                continue

        if star_cache is not None and M == 216:
            star_cache[b_idx] = (Q, np_, sp_rows, tt_lo, tt_hi, pp_lo, pp_hi, use_sp, rep_idx, M0_r, Dc_r, r_sub.copy(), V4_rs.copy(), c216_save if len(r_sub) <= 144 else None)
        q_surv_mask = np.zeros(Q, dtype=bool)
        q_surv_mask[rep_idx[r_sub]] = True
        for r in sp_rows:
            if q_surv_mask[r * np_]:
                q_surv_mask[r * np_ : (r + 1) * np_] = True
        q_idx = np.nonzero(q_surv_mask)[0]

        new_t4_lo, new_t4_hi = float(tt_lo[q_idx].min()), float(tt_hi[q_idx].max())
        if not (new_t4_hi >= math.pi - 1e-9 and use_sp[q_idx].any()):
            p_lo_s, p_hi_s = pp_lo[q_idx], pp_hi[q_idx]
            new_p4_lo, new_p4_hi = float(p_lo_s.min()), float(p_hi_s.max())
            if new_p4_hi - new_p4_lo > math.pi and len(p_lo_s) >= 2:
                ord_p = np.argsort(p_lo_s)
                p_lo_o, p_hi_o = p_lo_s[ord_p], p_hi_s[ord_p]
                p_hi_cum = np.maximum.accumulate(p_hi_o[:-1])
                gaps = p_lo_o[1:] - p_hi_cum
                best_g = int(np.argmax(gaps))
                if p4_hi <= TWOPI + 1e-9 and gaps[best_g] > 1e-9:
                    cand_lo = float(p_lo_o[best_g + 1])
                    cand_hi = float(p_hi_cum[best_g]) + TWOPI
                    if cand_hi <= TWOPI + 1e-9 and cand_hi - cand_lo < new_p4_hi - new_p4_lo - 1e-9:
                        new_p4_lo, new_p4_hi = cand_lo, cand_hi
        else:
            new_p4_lo, new_p4_hi = p4_lo, p4_hi
        if new_t4_lo > t4_lo + 1e-12 or new_t4_hi < t4_hi - 1e-12 or new_p4_lo > p4_lo + 1e-12 or new_p4_hi < p4_hi - 1e-12:
            lo[b_idx, 6], hi[b_idx, 6] = new_t4_lo, new_t4_hi
            lo[b_idx, 7], hi[b_idx, 7] = new_p4_lo, new_p4_hi
            valid[b_idx, 3] = V4_rs.any(axis=0)
            tm = 0.5 * (new_t4_lo + new_t4_hi)
            pm = 0.5 * (new_p4_lo + new_p4_hi)
            wt4 = 0.5 * (new_t4_hi - new_t4_lo)
            wp4 = 0.5 * (new_p4_hi - new_p4_lo)
            c_wp4 = math.cos(min(wp4, math.pi))
            glo4 = math.cos(tm) * math.cos(new_t4_lo) + c_wp4 * math.sin(tm) * math.sin(new_t4_lo)
            ghi4 = math.cos(tm) * math.cos(new_t4_hi) + c_wp4 * math.sin(tm) * math.sin(new_t4_hi)
            gmin4 = min(glo4, ghi4)
            dc_mid4 = math.acos(max(-1.0, min(1.0, gmin4))) if gmin4 >= 0.0 else _dc_f(wt4, float(max_sin(new_t4_lo, new_t4_hi)) * wp4)
            dc_sp4 = math.pi - new_t4_lo
            if dc_sp4 < dc_mid4:
                Dc[b_idx, 3] = dc_sp4
                t_m[b_idx, 3] = math.pi - 1e-12
                psi_m[b_idx, 3] = 0.0
            else:
                Dc[b_idx, 3] = dc_mid4
                t_m[b_idx, 3] = tm
                psi_m[b_idx, 3] = pm
            M0[b_idx, 3] = rot(np.array([t_m[b_idx, 3]]), np.array([psi_m[b_idx, 3]]), np.zeros(1))[0]
            c3 = M0[b_idx, 3, :, 2]
            for p_idx, (i, j) in enumerate(pairs_ij):
                if j == 3:
                    dm_pairs[b_idx, p_idx] = math.acos(max(-1.0, min(1.0, float((M0[b_idx, i, :, 2] * c3).sum()))))


def prune_exact_spin(F, sinR, pairs_ij, t_m, psi_m, Dc, M0, dm_pairs, valid_g3, lo=None, hi=None, G3=None):
    """Two-stage factored exact midpoint spin refinement (M=216 -> M=648) with zero table-rounding slack."""
    n = len(t_m)
    alive = np.ones(n, dtype=bool)
    valid = valid_g3.copy()
    max_dc = Dc.max(axis=1)
    V0 = F.V0
    B0 = np.roll(V0, -1, axis=0)
    U0 = B0 - (V0 * B0).sum(-1, keepdims=True) * V0
    U0 /= np.linalg.norm(U0, axis=-1, keepdims=True)
    star_cache = {}
    for K in (1, 3):
        if K > 1:
            run_mask = alive & (Dc[:, :3].max(axis=1) < math.radians(0.85))
            if not run_mask.any():
                break
            valid = np.repeat(valid, K, axis=2)
        else:
            run_mask = alive
        M = valid.shape[2]
        hphi = T120 / M
        wphi = 0.5 * hphi
        phi_grid = (np.arange(M) + 0.5) * hphi
        D = Dc + sinR * wphi
        compat_map_ex = {}
        for b_idx in np.nonzero(run_mask)[0]:
            tm_orig = t_m[b_idx].copy() if (K == 1 and star_cache is not None) else None
            pm_orig = psi_m[b_idx].copy() if (K == 1 and star_cache is not None) else None
            dc_orig = Dc[b_idx].copy() if (K == 1 and star_cache is not None) else None
            for i in range(4):
                tm = t_m[b_idx, i]
                if tm >= 2 * F.R:
                    continue
                u_idx = np.nonzero(valid[b_idx, i])[0]
                if not len(u_idx):
                    alive[b_idx] = False
                    break
                pen = penetration(F, np.full(len(u_idx), tm),
                                  np.full(len(u_idx), psi_m[b_idx, i]), phi_grid[u_idx])
                keep_u = pen <= D[b_idx, i] + EPS
                valid[b_idx, i, u_idx] = keep_u
                if not keep_u.any():
                    alive[b_idx] = False
                    break
            if not alive[b_idx]:
                continue
            compat = []
            for p_idx, (i, j) in enumerate(pairs_ij):
                dm = dm_pairs[b_idx, p_idx]
                if dm >= 2 * F.R:
                    continue
                u_idx = np.nonzero(valid[b_idx, i])[0]
                v_idx = np.nonzero(valid[b_idx, j])[0]
                if not len(u_idx) or not len(v_idx):
                    alive[b_idx] = False
                    break
                G = M0[b_idx, i].T @ M0[b_idx, j]
                b0_rad = math.atan2(G[1, 2], G[0, 2])
                s0_rad = math.atan2(G[2, 1], -G[2, 0])
                beta_u = b0_rad - phi_grid[u_idx]
                sig_v = s0_rad + phi_grid[v_idx]
                cb, sb = np.cos(beta_u), np.sin(beta_u)
                Rzb_T = np.zeros((len(u_idx), 3, 3))
                Rzb_T[:, 0, 0] = cb; Rzb_T[:, 0, 1] = sb
                Rzb_T[:, 1, 0] = -sb; Rzb_T[:, 1, 1] = cb
                Rzb_T[:, 2, 2] = 1.0
                N_A = np.einsum("bmk,ek->bem", Rzb_T, F.N0)
                V_A = np.einsum("bmk,vk->bvm", Rzb_T, V0)
                U_A = np.einsum("bmk,vk->bvm", Rzb_T, U0)
                M_ds = rot(np.full(len(v_idx), dm), np.zeros(len(v_idx)), sig_v)
                V_B = np.einsum("smk,vk->svm", M_ds, V0)
                U_B = np.einsum("smk,vk->svm", M_ds, U0)
                N_B = np.einsum("smk,ek->sem", M_ds, F.N0)
                sin_thresh = math.sin(min(D[b_idx, i] + D[b_idx, j] + EPS, 0.5 * math.pi))
                C_cand = np.ones((len(u_idx), len(v_idx)), dtype=bool)
                if K == 3 and star_cache is not None and ("pair", b_idx, p_idx) in star_cache:
                    u_m216, v_m216, C_p216, tm_i0, pm_i0, dc_i0, tm_j0, pm_j0, dc_j0 = star_cache[("pair", b_idx, p_idx)]
                    if t_m[b_idx, i] == tm_i0 and psi_m[b_idx, i] == pm_i0 and Dc[b_idx, i] == dc_i0 and t_m[b_idx, j] == tm_j0 and psi_m[b_idx, j] == pm_j0 and Dc[b_idx, j] == dc_j0:
                        ui_p = u_m216[u_idx // 3]
                        vi_p = v_m216[v_idx // 3]
                        C_cand = (ui_p >= 0)[:, None] & (vi_p >= 0)[None, :] & C_p216[np.maximum(ui_p, 0)[:, None], np.maximum(vi_p, 0)[None, :]]
                    elif G3 is not None and M in (G3.M, 3 * G3.M) and dm < G3.dmax:
                        sc_m = M // G3.M
                        b0_m = b0_rad % T120
                        s0_m = s0_rad % T120
                        k_g = min(max(int(math.floor((dm - G3.dmin) / G3.hd)), 0), G3.nd - 1)
                        dd_g = abs(dm - (G3.dmin + (k_g + 0.5) * G3.hd))
                        b0_g = int(round(b0_m / G3.hphi))
                        db_g = abs(b0_m - b0_g * G3.hphi)
                        s0_g = int(round(s0_m / G3.hphi))
                        ds_g = abs(s0_m - s0_g * G3.hphi)
                        th_g = Dc[b_idx, i] + Dc[b_idx, j] + 2.0 * sinR * G3.wphi + dd_g + sinR * (db_g + ds_g) + EPS
                        u_tg = (b0_g - 1 - (u_idx // sc_m)) % G3.M
                        v_tg = (s0_g + (v_idx // sc_m)) % G3.M
                        C_cand = G3.P[k_g, u_tg[:, None], v_tg[None, :]] <= th_g
                elif G3 is not None and M in (G3.M, 3 * G3.M) and dm < G3.dmax:
                    sc_m = M // G3.M
                    b0_m = b0_rad % T120
                    s0_m = s0_rad % T120
                    k_g = min(max(int(math.floor((dm - G3.dmin) / G3.hd)), 0), G3.nd - 1)
                    dd_g = abs(dm - (G3.dmin + (k_g + 0.5) * G3.hd))
                    b0_g = int(round(b0_m / G3.hphi))
                    db_g = abs(b0_m - b0_g * G3.hphi)
                    s0_g = int(round(s0_m / G3.hphi))
                    ds_g = abs(s0_m - s0_g * G3.hphi)
                    th_g = Dc[b_idx, i] + Dc[b_idx, j] + 2.0 * sinR * G3.wphi + dd_g + sinR * (db_g + ds_g) + EPS
                    u_tg = (b0_g - 1 - (u_idx // sc_m)) % G3.M
                    v_tg = (s0_g + (v_idx // sc_m)) % G3.M
                    C_cand = G3.P[k_g, u_tg[:, None], v_tg[None, :]] <= th_g
                u_ii, v_jj = np.nonzero(C_cand)
                C_sub = np.zeros((len(u_idx), len(v_idx)), dtype=bool)
                if len(u_ii):
                    na_s, ua_s, va_s = N_A[u_ii], U_A[u_ii], V_A[u_ii]
                    nb_s, ub_s, vb_s = N_B[v_jj], U_B[v_jj], V_B[v_jj]
                    h1_s = _maxmin_fast(np.einsum("nkm,nem->nek", na_s, vb_s),
                                        np.einsum("nkm,nem->nek", na_s, ub_s), F.L)
                    m1 = h1_s <= sin_thresh
                    if m1.any():
                        idx1 = np.nonzero(m1)[0]
                        h2_s = _maxmin_fast(np.einsum("nkm,nem->nek", nb_s[idx1], va_s[idx1]),
                                            np.einsum("nkm,nem->nek", nb_s[idx1], ua_s[idx1]), F.L)
                        idx12 = idx1[h2_s <= sin_thresh]
                        C_sub[u_ii[idx12], v_jj[idx12]] = True
                C_m = C_sub & valid[b_idx, i, u_idx][:, None] & valid[b_idx, j, v_idx][None, :]
                vi = C_m.any(axis=1)
                vj = C_m.any(axis=0)
                valid[b_idx, i, u_idx] = vi
                valid[b_idx, j, v_idx] = vj
                if not (vi.any() and vj.any()):
                    alive[b_idx] = False
                    break
                compat.append((i, j, u_idx, v_idx, C_m))
                if K == 1 and star_cache is not None:
                    u_mp = np.full(216, -1, dtype=np.int32)
                    u_mp[u_idx] = np.arange(len(u_idx), dtype=np.int32)
                    v_mp = np.full(216, -1, dtype=np.int32)
                    v_mp[v_idx] = np.arange(len(v_idx), dtype=np.int32)
                    star_cache[("pair", b_idx, p_idx)] = (u_mp, v_mp, C_m, tm_orig[i], pm_orig[i], dc_orig[i], tm_orig[j], pm_orig[j], dc_orig[j])
            if not alive[b_idx]:
                continue
            for _ in range(2):
                for i, j, u_idx, v_idx, C_sub in compat:
                    vi = valid[b_idx, i, u_idx]
                    vj = valid[b_idx, j, v_idx]
                    C_m = C_sub & vi[:, None] & vj[None, :]
                    valid[b_idx, i, u_idx] = C_m.any(axis=1)
                    valid[b_idx, j, v_idx] = C_m.any(axis=0)
            if not valid[b_idx].any(axis=1).all():
                alive[b_idx] = False
                continue
            if True:
                cmap = {}
                for i, j, u_idx, v_idx, C_sub in compat:
                    if i < 3 and j < 3:
                        mi = valid[b_idx, i, u_idx]
                        mj = valid[b_idx, j, v_idx]
                        cmap[(i, j)] = C_sub[np.ix_(mi, mj)]
                if len(cmap) == 3:
                    compat_map_ex[b_idx] = cmap
        if lo is not None and alive.any():
            _exact_star_t4(F, sinR, pairs_ij, lo, hi, t_m, psi_m, Dc, M0, dm_pairs, valid, alive, G3=G3, compat_map=compat_map_ex, star_cache=star_cache)
            max_dc = Dc.max(axis=1)
    return alive


class SpinGrid:
    """Precomputed 3-DOF penetration grid P(d_k, beta_b, sigma_s) on [1.3*r, 2*R] x [0, 120 deg)^2."""

    def __init__(self, F, nd, M, dmin_mult=1.3, cache_dir=None):
        self.R, self.r = F.R, F.r
        self.sinR = math.sin(self.R)
        self.dmin, self.dmax = dmin_mult * self.r, 2 * self.R
        self.nd, self.M = nd, M
        self.hd = (self.dmax - self.dmin) / nd
        self.hphi = T120 / M
        self.wphi = 0.5 * self.hphi
        self.arM = np.arange(M)
        deg = round(math.degrees(F.theta), 4)
        fn = os.path.join(cache_dir, f"grid2_{deg}_{nd}_{M}_{dmin_mult}.npz") if cache_dir else None
        if fn and os.path.exists(fn):
            data = np.load(fn)
            self.P = data["P"]
            self.P_min_s = data["P_min_s"]
            return
        ar = (self.arM + 0.5) * self.hphi
        cb, sb = np.cos(ar), np.sin(ar)
        Rzb_T = np.zeros((M, 3, 3))
        Rzb_T[:, 0, 0] = cb; Rzb_T[:, 0, 1] = sb
        Rzb_T[:, 1, 0] = -sb; Rzb_T[:, 1, 1] = cb
        Rzb_T[:, 2, 2] = 1.0
        V0 = F.V0
        B0 = np.roll(V0, -1, axis=0)
        U0 = B0 - (V0 * B0).sum(-1, keepdims=True) * V0
        U0 /= np.linalg.norm(U0, axis=-1, keepdims=True)
        N_A = np.einsum("bmk,ek->bem", Rzb_T, F.N0)
        V_A = np.einsum("bmk,vk->bvm", Rzb_T, V0)
        U_A = np.einsum("bmk,vk->bvm", Rzb_T, U0)
        self.P = np.empty((nd, M, M), dtype=np.float32)
        zM = np.zeros(M)
        for k in range(nd):
            d_val = self.dmin + (k + 0.5) * self.hd
            M_ds = rot(np.full(M, d_val), zM, ar)
            V_B = np.einsum("smk,vk->svm", M_ds, V0)
            U_B = np.einsum("smk,vk->svm", M_ds, U0)
            N_B = np.einsum("smk,ek->sem", M_ds, F.N0)
            h1 = _maxmin_fast(np.einsum("bkm,sem->bsek", N_A, V_B),
                              np.einsum("bkm,sem->bsek", N_A, U_B), F.L)
            h2 = _maxmin_fast(np.einsum("skm,bem->bsek", N_B, V_A),
                              np.einsum("skm,bem->bsek", N_B, U_A), F.L)
            pen = np.arcsin(np.clip(np.maximum(h1, h2), -1.0, 1.0))
            # Subtract 1e-7 before float32 cast so float32 rounding never overestimates P
            self.P[k] = (pen - 1e-7).astype(np.float32)
        self.P_min_s = self.P.min(axis=2) - self.sinR * self.wphi
        if fn:
            os.makedirs(cache_dir, exist_ok=True)
            np.savez(fn, P=self.P, P_min_s=self.P_min_s)

    def _le(self, k, u, v, thresh):
        if not G1_HITS:
            return self.P[k, u, v] <= thresh
        from scipy.ndimage import maximum_filter
        K, U, V, T = np.broadcast_arrays(k, u, v, thresh)
        if not hasattr(self, "_dil"):
            self._dil = {}
            self._Rm = (self.P <= 0.5 * self.hd + 2 * self.sinR * self.wphi).astype(np.uint8)
        rd = np.ceil(T / self.hd).astype(int)
        fac = math.pi / math.sin(self.dmin) if G1_PROVED else 1.0 / self.sinR
        rb = np.minimum(np.ceil(T * fac / self.hphi).astype(int), self.M // 2)
        out = np.zeros(K.shape, dtype=bool)
        for a, b in set(zip(rd.ravel().tolist(), rb.ravel().tolist())):
            if (a, b) not in self._dil:
                self._dil[(a, b)] = maximum_filter(self._Rm, size=(2 * a + 1, 2 * b + 1, 2 * b + 1),
                                                   mode=("nearest", "wrap", "wrap")).astype(bool)
            m = (rd == a) & (rb == b)
            out[m] = self._dil[(a, b)][K[m], U[m], V[m]]
        return out

    def prune_with_valid(self, t_m, psi_m, Dc, M0, dm_pairs, pairs_ij, init_valid=None, lo=None, hi=None, skip_star_below_rad=0.0):
        """Return (alive_mask, valid_spins) after incremental pair filtering and AC-3."""
        n = len(t_m)
        M = self.M
        D = Dc + self.sinR * self.wphi
        valid = np.ones((n, 4, M), dtype=bool) if init_valid is None else init_valid.copy()
        alive = valid.any(axis=2).all(axis=1)
        for i in range(4):
            sub = np.nonzero(alive & (t_m[:, i] < self.dmax))[0]
            if len(sub):
                tm = t_m[sub, i]
                k = np.clip(np.floor((tm - self.dmin) / self.hd).astype(int), 0, self.nd - 1)
                dd = np.abs(tm - (self.dmin + (k + 0.5) * self.hd))
                bm = np.mod(psi_m[sub, i], T120)
                b = np.clip(np.floor(bm / self.hphi).astype(int), 0, M - 1)
                db = np.abs(bm - (b + 0.5) * self.hphi)
                thresh = (D[sub, i] + dd + self.sinR * db + EPS)[:, None]
                v_i = valid[sub, i, :] & (self._le(k[:, None], b[:, None], self.arM[None, :], thresh))
                valid[sub, i, :] = v_i
                alive[sub] &= v_i.any(axis=1)
        if not alive.any():
            return alive, valid

        compat = []
        for p_idx, (i, j) in enumerate(pairs_ij):
            sub = np.nonzero(alive & (dm_pairs[:, p_idx] < self.dmax))[0]
            if not len(sub):
                continue
            G = np.einsum("nki,nkj->nij", M0[sub, i], M0[sub, j])
            b0_rad = np.mod(np.arctan2(G[:, 1, 2], G[:, 0, 2]), T120)
            s0_rad = np.mod(np.arctan2(G[:, 2, 1], -G[:, 2, 0]), T120)
            dms = dm_pairs[sub, p_idx]
            k = np.clip(np.floor((dms - self.dmin) / self.hd).astype(int), 0, self.nd - 1)
            dd = np.abs(dms - (self.dmin + (k + 0.5) * self.hd))
            b0 = np.rint(b0_rad / self.hphi).astype(int)
            db = np.abs(b0_rad - b0 * self.hphi)
            s0 = np.rint(s0_rad / self.hphi).astype(int)
            ds = np.abs(s0_rad - s0 * self.hphi)
            thresh = (D[sub, i] + D[sub, j] + dd + self.sinR * (db + ds) + EPS)[:, None, None]
            if init_valid is not None:
                for idx_in_sub, b_idx in enumerate(sub):
                    u_act = np.nonzero(valid[b_idx, i])[0]
                    v_act = np.nonzero(valid[b_idx, j])[0]
                    if not len(u_act) or not len(v_act):
                        alive[b_idx] = False
                        continue
                    u_tab = (b0[idx_in_sub] - 1 - u_act) % M
                    v_tab = (s0[idx_in_sub] + v_act) % M
                    C_m = self._le(k[idx_in_sub], u_tab[:, None], v_tab[None, :], thresh[idx_in_sub, 0, 0])
                    vi = C_m.any(axis=1)
                    vj = C_m.any(axis=0)
                    valid[b_idx, i, u_act] = vi
                    valid[b_idx, j, v_act] = vj
                    if not (vi.any() and vj.any()):
                        alive[b_idx] = False
                    else:
                        compat.append((b_idx, i, j, u_act, v_act, C_m))
            else:
                u_idx = (b0[:, None] - 1 - self.arM[None, :]) % M
                v_idx = (s0[:, None] + self.arM[None, :]) % M
                C_sub = self._le(k[:, None, None], u_idx[:, :, None], v_idx[:, None, :], thresh)
                C_masked = C_sub & valid[sub, i, :, None] & valid[sub, j, None, :]
                vi = C_masked.any(axis=2)
                vj = C_masked.any(axis=1)
                valid[sub, i, :] = vi
                valid[sub, j, :] = vj
                ok_p = vi.any(axis=1) & vj.any(axis=1)
                alive[sub[~ok_p]] = False
                if not alive.any():
                    return alive, valid
                compat.append((i, j, sub, C_masked))

        if init_valid is not None:
            for _ in range(2):
                for b_idx, i, j, u_act, v_act, C_m in compat:
                    if not alive[b_idx]:
                        continue
                    vi = valid[b_idx, i, u_act]
                    vj = valid[b_idx, j, v_act]
                    C_act = C_m & vi[:, None] & vj[None, :]
                    vi2 = C_act.any(axis=1)
                    vj2 = C_act.any(axis=0)
                    valid[b_idx, i, u_act] = vi2
                    valid[b_idx, j, v_act] = vj2
                    if not (vi2.any() and vj2.any()):
                        alive[b_idx] = False
        else:
            for _ in range(2):
                for i, j, sub, C_sub in compat:
                    act = alive[sub]
                    if not act.any():
                        continue
                    s_act = sub[act]
                    C_act = C_sub[act] & valid[s_act, i, :, None] & valid[s_act, j, None, :]
                    vi = C_act.any(axis=2)
                    vj = C_act.any(axis=1)
                    valid[s_act, i, :] = vi
                    valid[s_act, j, :] = vj
                    ok_p = vi.any(axis=1) & vj.any(axis=1)
                    alive[s_act[~ok_p]] = False
                    if not alive.any():
                        return alive, valid
        if init_valid is not None and lo is not None and alive.any():
            self._star_prune_t4(alive, valid, compat, lo, hi, t_m, psi_m, Dc, M0, dm_pairs, pairs_ij, skip_below_rad=skip_star_below_rad)
        return alive, valid

    def _star_prune_t4(self, alive, valid, compat, lo, hi, t_m, psi_m, Dc, M0, dm_pairs, pairs_ij, kt=6, kpsi=24, skip_below_rad=0.0):
        M = self.M
        compat_map = {}
        for b_idx, i, j, u_act_ij, v_act_ij, C_m in compat:
            if j < 3 and alive[b_idx]:
                vi_m = valid[b_idx, i, u_act_ij]
                vj_m = valid[b_idx, j, v_act_ij]
                if vi_m.any() and vj_m.any():
                    compat_map.setdefault(b_idx, {})[(i, j)] = C_m[np.ix_(vi_m, vj_m)]

        for b_idx in np.nonzero(alive)[0]:
            dc123_max = float(Dc[b_idx, :3].max())
            if skip_below_rad > 0.0 and dc123_max < skip_below_rad:
                continue
            if Dc[b_idx, 3] <= (0.0 if (M == 216 and dc123_max < math.radians(6.0)) else 1.05 * dc123_max):
                continue
            u_acts = [np.nonzero(valid[b_idx, i])[0] for i in range(3)]
            if any(len(u) == 0 for u in u_acts):
                alive[b_idx] = False
                continue
            t4_lo, t4_hi = lo[b_idx, 6], hi[b_idx, 6]
            p4_lo, p4_hi = lo[b_idx, 7], hi[b_idx, 7]
            fine_g3 = (M == 216 and dc123_max < math.radians(2.8))
            kt_eff = 6 if fine_g3 else 4
            kpsi_eff = 20 if fine_g3 else 16
            target_rad = max((0.25 if fine_g3 else 0.60) * dc123_max, math.radians(0.05 if fine_g3 else 0.30))
            nt = max(1, min(kt_eff, int(math.ceil((t4_hi - t4_lo) / (1.5 * target_rad)))))
            np_ = max(1, min(kpsi_eff, int(math.ceil(0.5 * (p4_hi - p4_lo) * max(float(max_sin(t4_lo, t4_hi)), math.sin(math.radians(1.5))) / target_rad))))
            if nt == 1 and np_ == 1 and not (M == 216 and dc123_max < math.radians(6.0)):
                continue
            t_edges = np.linspace(t4_lo, t4_hi, nt + 1)
            p_edges = np.linspace(p4_lo, p4_hi, np_ + 1)
            tt_lo, pp_lo = np.meshgrid(t_edges[:-1], p_edges[:-1], indexing="ij")
            tt_hi, pp_hi = np.meshgrid(t_edges[1:], p_edges[1:], indexing="ij")
            tt_lo, tt_hi = tt_lo.ravel(), tt_hi.ravel()
            pp_lo, pp_hi = pp_lo.ravel(), pp_hi.ravel()
            Q = len(tt_lo)
            tt_m = 0.5 * (tt_lo + tt_hi)
            pp_m = 0.5 * (pp_lo + pp_hi)
            wt = 0.5 * (tt_hi - tt_lo)
            wp = 0.5 * (pp_hi - pp_lo)
            c_wp = np.cos(np.minimum(wp, math.pi))
            g_lo = np.cos(tt_m) * np.cos(tt_lo) + c_wp * np.sin(tt_m) * np.sin(tt_lo)
            g_hi = np.cos(tt_m) * np.cos(tt_hi) + c_wp * np.sin(tt_m) * np.sin(tt_hi)
            g_min = np.minimum(g_lo, g_hi)
            Dc_q = np.where(g_min >= 0.0, np.arccos(np.clip(g_min, -1.0, 1.0)), _dc_np(wt, max_sin(tt_lo, tt_hi) * wp))
            Dc_sp = math.pi - tt_lo
            use_sp = Dc_sp < Dc_q
            Dc_q = np.where(use_sp, Dc_sp, Dc_q)
            tt_m_eff = np.where(use_sp, math.pi - 1e-12, tt_m)
            pp_m_eff = np.where(use_sp, 0.0, pp_m)
            rep_mask = np.ones(Q, dtype=bool)
            sp_rows = []
            for r in range(nt):
                if use_sp[r * np_]:
                    rep_mask[r * np_ + 1 : (r + 1) * np_] = False
                    sp_rows.append(r)
            M0_q = rot(tt_m_eff, pp_m_eff, np.zeros(Q))
            C_q = M0_q[:, :, 2]
            D_q = Dc_q + self.sinR * self.wphi
            C123 = M0[b_idx, :3, :, 2]
            Dc123 = Dc[b_idx, :3]
            D123 = Dc123 + self.sinR * self.wphi
            t1_lo = lo[b_idx, 0]

            q_ok = rep_mask.copy()
            dms = np.empty((3, Q))
            for i in range(3):
                d = np.arccos(np.clip(C_q @ C123[i], -1.0, 1.0))
                dms[i] = d
                q_ok &= (d + Dc123[i] + Dc_q + EPS >= t1_lo)
                if i == 0:
                    q_ok &= (d - Dc123[0] - Dc_q - EPS <= tt_hi)
            if not q_ok.any():
                alive[b_idx] = False
                continue

            q_idx = np.nonzero(q_ok)[0]
            V4_qs = np.ones((len(q_idx), M), dtype=bool)
            if nt == 1 and np_ == 1:
                V4_qs &= valid[b_idx, 3][None, :]
            else:
                sp_mask_q = use_sp[q_idx]
                if sp_mask_q.any():
                    V4_qs[sp_mask_q] &= valid[b_idx, 3][None, :]
            C_qi_list = [None, None, None]
            order_i = sorted(range(3), key=lambda ii: len(u_acts[ii]))
            empty = False
            for i in order_i:
                u_act = u_acts[i]
                dm_iq = dms[i, q_idx]
                if (dm_iq >= self.dmax).all():
                    C_qi_list[i] = np.ones((len(q_idx), len(u_act), M), dtype=bool)
                    continue
                G_rel = np.einsum("ki,qkj->qij", M0[b_idx, i], M0_q[q_idx])
                b0_rad = np.mod(np.arctan2(G_rel[:, 1, 2], G_rel[:, 0, 2]), T120)
                s0_rad = np.mod(np.arctan2(G_rel[:, 2, 1], -G_rel[:, 2, 0]), T120)
                k = np.clip(np.floor((dm_iq - self.dmin) / self.hd).astype(int), 0, self.nd - 1)
                dd = np.abs(dm_iq - (self.dmin + (k + 0.5) * self.hd))
                b0 = np.rint(b0_rad / self.hphi).astype(int)
                db = np.abs(b0_rad - b0 * self.hphi)
                s0 = np.rint(s0_rad / self.hphi).astype(int)
                ds = np.abs(s0_rad - s0 * self.hphi)
                thresh = (D123[i] + D_q[q_idx] + dd + self.sinR * (db + ds) + EPS)[:, None, None]
                u_tab = (b0[:, None] - 1 - u_act[None, :]) % M
                v_tab = (s0[:, None] + self.arM[None, :]) % M
                C_qi = (self.P[k[:, None, None], u_tab[:, :, None], v_tab[:, None, :]] <= thresh) | (dm_iq >= self.dmax)[:, None, None]
                C_qi_list[i] = C_qi
                V4_qs &= C_qi.any(axis=1)
                alive_q = V4_qs.any(axis=1)
                if not alive_q.any():
                    empty = True
                    break
                if not alive_q.all():
                    q_idx = q_idx[alive_q]
                    V4_qs = V4_qs[alive_q]
                    for prev_i in order_i:
                        if C_qi_list[prev_i] is not None:
                            C_qi_list[prev_i] = C_qi_list[prev_i][alive_q]
                        if prev_i == i:
                            break
            if empty:
                alive[b_idx] = False
                continue

            U_q = [(C_qi_list[i] & V4_qs[:, None, :]).any(axis=2) for i in range(3)]
            if b_idx in compat_map:
                cmap = compat_map[b_idx]
                for _ in range(2):
                    for (i, j), C_ij in cmap.items():
                        M_ij = C_ij[None, :, :] & U_q[i][:, :, None] & U_q[j][:, None, :]
                        U_q[i] = M_ij.any(axis=2)
                        U_q[j] = M_ij.any(axis=1)
                    for i in range(3):
                        V4_qs &= (C_qi_list[i] & U_q[i][:, :, None]).any(axis=1)
                    for i in range(3):
                        U_q[i] &= (C_qi_list[i] & V4_qs[:, None, :]).any(axis=2)
            alive_qs = V4_qs.any(axis=1) & U_q[0].any(axis=1) & U_q[1].any(axis=1) & U_q[2].any(axis=1)
            if not alive_qs.any():
                alive[b_idx] = False
                continue
            q_surv = q_idx[alive_qs]
            V4_surv = V4_qs[alive_qs].copy()
            U_surv = [U_q[i][alive_qs].copy() for i in range(3)]
            if M == 216 and dc123_max < math.radians(6.0) and len(q_surv) <= 32:
                M0_q_s = M0_q[q_surv]
                D_q_s = D_q[q_surv]
                S_list = [None, None, None]
                tti_lo_l, tti_hi_l, ppi_lo_l, ppi_hi_l = [None] * 3, [None] * 3, [None] * 3, [None] * 3
                s_idx_l, u_orig_l, C_su_q_l = [None] * 3, [None] * 3, [None] * 3
                M0_i_l, Di_l, u_su_l = [None] * 3, [None] * 3, [None] * 3
                v4_act = np.nonzero(V4_surv.any(axis=0))[0]
                if len(v4_act) == 0:
                    alive[b_idx] = False
                    continue
                V4_surv = V4_surv[:, v4_act]
                for i in order_i:
                    ti_lo, ti_hi = lo[b_idx, 2 * i], hi[b_idx, 2 * i]
                    pi_lo, pi_hi = lo[b_idx, 2 * i + 1], hi[b_idx, 2 * i + 1]
                    ns_t = 4 if (ti_hi - ti_lo) > math.radians(2.2) else (3 if (ti_hi - ti_lo) > math.radians(0.6) else 1)
                    ns_p = 3 if (pi_hi - pi_lo) * max_sin(ti_lo, ti_hi) > math.radians(2.2) else (2 if (pi_hi - pi_lo) * max_sin(ti_lo, ti_hi) > math.radians(0.9) else 1)
                    if ns_t == 1 and ns_p == 1:
                        continue
                    ti_e = np.linspace(ti_lo, ti_hi, ns_t + 1)
                    pi_e = np.linspace(pi_lo, pi_hi, ns_p + 1)
                    tti_lo, ppi_lo = np.meshgrid(ti_e[:-1], pi_e[:-1], indexing="ij")
                    tti_hi, ppi_hi = np.meshgrid(ti_e[1:], pi_e[1:], indexing="ij")
                    tti_lo, tti_hi = tti_lo.ravel(), tti_hi.ravel()
                    ppi_lo, ppi_hi = ppi_lo.ravel(), ppi_hi.ravel()
                    tti_lo_l[i], tti_hi_l[i], ppi_lo_l[i], ppi_hi_l[i] = tti_lo, tti_hi, ppi_lo, ppi_hi
                    tti_m = 0.5 * (tti_lo + tti_hi)
                    ppi_m = 0.5 * (ppi_lo + ppi_hi)
                    wti = 0.5 * (tti_hi - tti_lo)
                    wpi = 0.5 * (ppi_hi - ppi_lo)
                    c_wpi = np.cos(np.minimum(wpi, math.pi))
                    g_mini = np.minimum(
                        np.cos(tti_m) * np.cos(tti_lo) + c_wpi * np.sin(tti_m) * np.sin(tti_lo),
                        np.cos(tti_m) * np.cos(tti_hi) + c_wpi * np.sin(tti_m) * np.sin(tti_hi),
                    )
                    Dci = np.where(g_mini >= 0.0, np.arccos(np.clip(g_mini, -1.0, 1.0)), _dc_np(wti, max_sin(tti_lo, tti_hi) * wpi))
                    Di = Dci + self.sinR * self.wphi
                    M0_i = rot(tti_m, ppi_m, np.zeros(len(tti_m)))
                    M0_i_l[i], Di_l[i] = M0_i, Di
                    u_act_mask = U_surv[i].any(axis=0)
                    u_act = u_acts[i][u_act_mask]
                    if len(u_act) == 0:
                        V4_surv[:] = False
                        break
                    k0 = np.clip(np.floor((tti_m - self.dmin) / self.hd).astype(int), 0, self.nd - 1)
                    dd0 = np.abs(tti_m - (self.dmin + (k0 + 0.5) * self.hd))
                    bm0 = np.mod(ppi_m, T120)
                    b0_0 = np.clip(np.floor(bm0 / self.hphi).astype(int), 0, M - 1)
                    db0 = np.abs(bm0 - (b0_0 + 0.5) * self.hphi)
                    thresh0 = (Di + dd0 + self.sinR * db0 + EPS)[:, None]
                    valid_su = (self.P[k0[:, None], b0_0[:, None], u_act[None, :]] <= thresh0) | (tti_m >= self.dmax)[:, None]
                    s_idx, uu_idx = np.nonzero(valid_su)
                    if len(s_idx) == 0:
                        V4_surv[:] = False
                        break
                    u_su = u_act[uu_idx]
                    u_su_l[i] = u_su
                    G_rel = np.einsum("ski,qkj->sqij", M0_i, M0_q_s)
                    dm_sq = np.arccos(np.clip(G_rel[:, :, 2, 2], -1.0, 1.0))
                    b0_rad = np.mod(np.arctan2(G_rel[:, :, 1, 2], G_rel[:, :, 0, 2]), T120)
                    s0_rad = np.mod(np.arctan2(G_rel[:, :, 2, 1], -G_rel[:, :, 2, 0]), T120)
                    k = np.clip(np.floor((dm_sq - self.dmin) / self.hd).astype(int), 0, self.nd - 1)
                    dd = np.abs(dm_sq - (self.dmin + (k + 0.5) * self.hd))
                    b0 = np.rint(b0_rad / self.hphi).astype(int)
                    db = np.abs(b0_rad - b0 * self.hphi)
                    s0 = np.rint(s0_rad / self.hphi).astype(int)
                    ds = np.abs(s0_rad - s0 * self.hphi)
                    thresh = Di[:, None] + D_q_s[None, :] + dd + self.sinR * (db + ds) + EPS
                    u_tab = (b0[s_idx, :] - 1 - u_su[:, None]) % M
                    v_tab = (s0[s_idx, :, None] + v4_act[None, None, :]) % M
                    C_su_q = (self.P[k[s_idx, :, None], u_tab[:, :, None], v_tab] <= thresh[s_idx, :, None]) | (dm_sq[s_idx, :, None] >= self.dmax)
                    u_orig_idx = np.nonzero(u_act_mask)[0][uu_idx]
                    C_su_q &= U_surv[i][:, u_orig_idx].T[:, :, None] & V4_surv[None, :, :]
                    V4_surv &= C_su_q.any(axis=0)
                    if not V4_surv.any():
                        break
                    s_idx_l[i] = s_idx
                    u_orig_l[i] = u_orig_idx
                    C_su_q_l[i] = C_su_q
                    S_list[i] = True
                keep_s = V4_surv.any(axis=1)
                if not keep_s.any():
                    alive[b_idx] = False
                    continue
                if M == 216 and dc123_max < math.radians(6.0) and len(q_surv) <= 24 and all(S_list):
                    su_q_l = [None, None, None]
                    su_act_l = [None, None, None]
                    for i in range(3):
                        C_su_q_l[i] &= V4_surv[None, :, :]
                        su_q = C_su_q_l[i].any(axis=2)
                        su_act = np.nonzero(su_q.any(axis=1))[0]
                        if len(su_act) == 0:
                            V4_surv[:] = False
                            break
                        su_q_l[i] = su_q
                        su_act_l[i] = su_act
                    if V4_surv.any() and all(x is not None and len(x) <= 160 for x in su_act_l):
                        C_pair = {}
                        for ii, jj in ((0, 1), (0, 2), (1, 2)):
                            sa_i, sa_j = su_act_l[ii], su_act_l[jj]
                            si_a, sj_a = s_idx_l[ii][sa_i], s_idx_l[jj][sa_j]
                            ui_a, uj_a = u_su_l[ii][sa_i], u_su_l[jj][sa_j]
                            G_ij = np.einsum("aki,bkj->abij", M0_i_l[ii], M0_i_l[jj])
                            dm_ij = np.arccos(np.clip(G_ij[:, :, 2, 2], -1.0, 1.0))
                            b0_ij = np.mod(np.arctan2(G_ij[:, :, 1, 2], G_ij[:, :, 0, 2]), T120)
                            s0_ij = np.mod(np.arctan2(G_ij[:, :, 2, 1], -G_ij[:, :, 2, 0]), T120)
                            k_ij = np.clip(np.floor((dm_ij - self.dmin) / self.hd).astype(int), 0, self.nd - 1)
                            dd_ij = np.abs(dm_ij - (self.dmin + (k_ij + 0.5) * self.hd))
                            b_ij = np.rint(b0_ij / self.hphi).astype(int)
                            db_ij = np.abs(b0_ij - b_ij * self.hphi)
                            s_ij = np.rint(s0_ij / self.hphi).astype(int)
                            ds_ij = np.abs(s0_ij - s_ij * self.hphi)
                            th_ij = Di_l[ii][:, None] + Di_l[jj][None, :] + dd_ij + self.sinR * (db_ij + ds_ij) + EPS
                            ut_ij = (b_ij[si_a[:, None], sj_a[None, :]] - 1 - ui_a[:, None]) % M
                            vt_ij = (s_ij[si_a[:, None], sj_a[None, :]] + uj_a[None, :]) % M
                            k_sub = k_ij[si_a[:, None], sj_a[None, :]]
                            th_sub = th_ij[si_a[:, None], sj_a[None, :]]
                            dm_sub = dm_ij[si_a[:, None], sj_a[None, :]]
                            c_t1 = dm_sub + Di_l[ii][si_a][:, None] + Di_l[jj][sj_a][None, :] - 2 * self.sinR * self.wphi + EPS >= lo[b_idx, 0]
                            C_pair[(ii, jj)] = c_t1 & ((self.P[k_sub, ut_ij, vt_ij] <= th_sub) | (dm_sub >= self.dmax))
                        sub_q = [su_q_l[i][su_act_l[i]] for i in range(3)]
                        for _ in range(2):
                            for (ii, jj), Cp in C_pair.items():
                                M_p = Cp[:, :, None] & sub_q[ii][:, None, :] & sub_q[jj][None, :, :]
                                sub_q[ii] = M_p.any(axis=1)
                                sub_q[jj] = M_p.any(axis=0)
                            for i in range(3):
                                sa_i = su_act_l[i]
                                C_su_q_l[i][sa_i] &= sub_q[i][:, :, None] & V4_surv[None, :, :]
                                V4_surv &= C_su_q_l[i][sa_i].any(axis=0)
                            for i in range(3):
                                sa_i = su_act_l[i]
                                C_su_q_l[i][sa_i] &= V4_surv[None, :, :]
                                sub_q[i] = C_su_q_l[i][sa_i].any(axis=2)
                    keep_s = V4_surv.any(axis=1)
                    if not keep_s.any():
                        alive[b_idx] = False
                        continue
                for i in range(3):
                    if not S_list[i]:
                        continue
                    C_i = C_su_q_l[i][:, keep_s, :] & V4_surv[None, keep_s, :]
                    su_alive = C_i.any(axis=(1, 2))
                    if not su_alive.any():
                        alive[b_idx] = False
                        break
                    s_surv = s_idx_l[i][su_alive]
                    ti_lo, ti_hi = lo[b_idx, 2 * i], hi[b_idx, 2 * i]
                    pi_lo, pi_hi = lo[b_idx, 2 * i + 1], hi[b_idx, 2 * i + 1]
                    new_ti_lo, new_ti_hi = float(tti_lo_l[i][s_surv].min()), float(tti_hi_l[i][s_surv].max())
                    new_pi_lo, new_pi_hi = float(ppi_lo_l[i][s_surv].min()), float(ppi_hi_l[i][s_surv].max())
                    if new_ti_lo > ti_lo + 1e-12 or new_ti_hi < ti_hi - 1e-12 or new_pi_lo > pi_lo + 1e-12 or new_pi_hi < pi_hi - 1e-12:
                        lo[b_idx, 2 * i], hi[b_idx, 2 * i] = new_ti_lo, new_ti_hi
                        lo[b_idx, 2 * i + 1], hi[b_idx, 2 * i + 1] = new_pi_lo, new_pi_hi
                        tmi = 0.5 * (new_ti_lo + new_ti_hi)
                        pmi = 0.5 * (new_pi_lo + new_pi_hi)
                        wti_n = 0.5 * (new_ti_hi - new_ti_lo)
                        wpi_n = 0.5 * (new_pi_hi - new_pi_lo)
                        cwpi_n = math.cos(min(wpi_n, math.pi))
                        gmini_n = min(
                            math.cos(tmi) * math.cos(new_ti_lo) + cwpi_n * math.sin(tmi) * math.sin(new_ti_lo),
                            math.cos(tmi) * math.cos(new_ti_hi) + cwpi_n * math.sin(tmi) * math.sin(new_ti_hi),
                        )
                        Dc[b_idx, i] = math.acos(max(-1.0, min(1.0, gmini_n))) if gmini_n >= 0.0 else _dc_f(wti_n, float(max_sin(new_ti_lo, new_ti_hi)) * wpi_n)
                        t_m[b_idx, i] = tmi
                        psi_m[b_idx, i] = pmi
                        M0[b_idx, i] = rot(np.array([tmi]), np.array([pmi]), np.zeros(1))[0]
                    U_surv[i][:] = False
                    su_q = C_i.any(axis=2)
                    for su_k, uo in enumerate(u_orig_l[i]):
                        U_surv[i][keep_s, uo] |= su_q[su_k]
                if not alive[b_idx]:
                    continue
                q_surv = q_surv[keep_s]
                U_surv = [U_surv[i][keep_s] for i in range(3)]
                V4_full = np.zeros((int(keep_s.sum()), M), dtype=bool)
                V4_full[:, v4_act] = V4_surv[keep_s]
                V4_surv = V4_full

            for i in range(3):
                valid[b_idx, i, u_acts[i]] = U_surv[i].any(axis=0)
            if sp_rows:
                q_mask_full = np.zeros(Q, dtype=bool)
                q_mask_full[q_surv] = True
                for r in sp_rows:
                    if q_mask_full[r * np_]:
                        q_mask_full[r * np_ : (r + 1) * np_] = True
                q_surv = np.nonzero(q_mask_full)[0]
            new_t4_lo, new_t4_hi = float(tt_lo[q_surv].min()), float(tt_hi[q_surv].max())
            if not (new_t4_hi >= math.pi - 1e-9 and use_sp[q_surv].any()):
                p_lo_s, p_hi_s = pp_lo[q_surv], pp_hi[q_surv]
                new_p4_lo, new_p4_hi = float(p_lo_s.min()), float(p_hi_s.max())
                if new_p4_hi - new_p4_lo > math.pi and len(p_lo_s) >= 2:
                    ord_p = np.argsort(p_lo_s)
                    p_lo_o, p_hi_o = p_lo_s[ord_p], p_hi_s[ord_p]
                    p_hi_cum = np.maximum.accumulate(p_hi_o[:-1])
                    gaps = p_lo_o[1:] - p_hi_cum
                    best_g = int(np.argmax(gaps))
                    if gaps[best_g] > 1e-9:
                        cand_lo = float(p_lo_o[best_g + 1])
                        cand_hi = float(p_hi_cum[best_g]) + TWOPI
                        if cand_hi - cand_lo < new_p4_hi - new_p4_lo - 1e-9:
                            new_p4_lo, new_p4_hi = cand_lo, cand_hi
            else:
                new_p4_lo, new_p4_hi = p4_lo, p4_hi
            if new_t4_lo > t4_lo + 1e-12 or new_t4_hi < t4_hi - 1e-12 or new_p4_lo > p4_lo + 1e-12 or new_p4_hi < p4_hi - 1e-12:
                lo[b_idx, 6], hi[b_idx, 6] = new_t4_lo, new_t4_hi
                lo[b_idx, 7], hi[b_idx, 7] = new_p4_lo, new_p4_hi
                if len(q_surv) == 1:
                    q0 = q_surv[0]
                    Dc[b_idx, 3] = Dc_q[q0]
                    t_m[b_idx, 3] = tt_m_eff[q0]
                    psi_m[b_idx, 3] = pp_m_eff[q0]
                    M0[b_idx, 3] = M0_q[q0]
                    valid[b_idx, 3] = V4_surv[0]
                else:
                    tm = 0.5 * (new_t4_lo + new_t4_hi)
                    pm = 0.5 * (new_p4_lo + new_p4_hi)
                    wt4 = 0.5 * (new_t4_hi - new_t4_lo)
                    wp4 = 0.5 * (new_p4_hi - new_p4_lo)
                    c_wp4 = math.cos(min(wp4, math.pi))
                    glo4 = math.cos(tm) * math.cos(new_t4_lo) + c_wp4 * math.sin(tm) * math.sin(new_t4_lo)
                    ghi4 = math.cos(tm) * math.cos(new_t4_hi) + c_wp4 * math.sin(tm) * math.sin(new_t4_hi)
                    gmin4 = min(glo4, ghi4)
                    dc_mid4 = math.acos(max(-1.0, min(1.0, gmin4))) if gmin4 >= 0.0 else _dc_f(wt4, float(max_sin(new_t4_lo, new_t4_hi)) * wp4)
                    dc_sp4 = math.pi - new_t4_lo
                    if dc_sp4 < dc_mid4:
                        Dc[b_idx, 3] = dc_sp4
                        t_m[b_idx, 3] = math.pi - 1e-12
                        psi_m[b_idx, 3] = 0.0
                    else:
                        Dc[b_idx, 3] = dc_mid4
                        t_m[b_idx, 3] = tm
                        psi_m[b_idx, 3] = pm
                    M0[b_idx, 3] = rot(np.array([t_m[b_idx, 3]]), np.array([psi_m[b_idx, 3]]), np.zeros(1))[0]
                    valid[b_idx, 3, :] = V4_surv.any(axis=0)
                c3 = M0[b_idx, 3, :, 2]
                for p_idx, (i, j) in enumerate(pairs_ij):
                    if j == 3:
                        dm_pairs[b_idx, p_idx] = math.acos(max(-1.0, min(1.0, float((M0[b_idx, i, :, 2] * c3).sum()))))

    def prune(self, t_m, psi_m, Dc, M0, dm_pairs, pairs_ij):
        return self.prune_with_valid(t_m, psi_m, Dc, M0, dm_pairs, pairs_ij)[0]


class FarBnB:
    """8-D centre branch-and-bound with spin decoupling and CSP domain propagation."""

    def __init__(self, theta_deg, cache_dir=None, g2_thresh_deg=6.5, g3_thresh_deg=5.8, exact_thresh_deg=1.35):
        self.theta_deg = theta_deg
        self.theta = math.radians(theta_deg)
        self.F = Full(self.theta)
        self.R, self.r = self.F.R, self.F.r
        self.sinR = math.sin(self.R)
        self.g2_thresh = math.radians(g2_thresh_deg)
        self.g3_thresh = math.radians(g3_thresh_deg)
        self.exact_thresh = math.radians(exact_thresh_deg)
        self.pairs_ij = [(i, j) for i in range(4) for j in range(i + 1, 4)]
        self.G1 = SpinGrid(self.F, nd=140, M=36, dmin_mult=1.3, cache_dir=cache_dir)
        self.G2 = SpinGrid(self.F, nd=240, M=108, dmin_mult=1.3, cache_dir=cache_dir)
        self.G3 = SpinGrid(self.F, nd=320, M=216, dmin_mult=1.3, cache_dir=cache_dir) if theta_deg <= 99.5 else None
        G = self.G2
        margin = 0.5 * G.hd + G.sinR * G.wphi + EPS
        forb_le_k = np.logical_and.accumulate(G.P_min_s > margin, axis=0)
        self.psi_min_tab = np.zeros(G.nd)
        for k in range(G.nd):
            c = 0
            while c < G.M // 2 and forb_le_k[k, c] and forb_le_k[k, G.M - 1 - c]:
                c += 1
            self.psi_min_tab[k] = c * G.hphi
        self.d_min_tab = np.full(G.M, 2 * self.r)
        for b in range(G.M):
            c = 0
            while c < G.nd and forb_le_k[c, b]:
                c += 1
            if c > 0:
                self.d_min_tab[b] = max(2 * self.r, G.dmin + c * G.hd)

    def psi_min_at(self, t_hi):
        k = np.clip(np.floor((t_hi - self.G2.dmin) / self.G2.hd).astype(int), -1, self.G2.nd - 1)
        return np.where(k >= 0, self.psi_min_tab[np.maximum(k, 0)], 0.0)

    def initial(self):
        r = self.r
        lo = np.array([2 * r, 0.0, 2 * r, 0.0, 2 * r, 0.0, 2 * r, 0.0])[None]
        hi = np.array([math.pi / 2, math.pi / 3, math.pi - r, TWOPI,
                       math.pi - r, TWOPI, math.pi, TWOPI])[None]
        return lo, hi

    def filter_and_tighten(self, lo, hi):
        # Leaf recording (optional): if self._leaflog is a list, append (input_row_index, reason)
        # for every box this call kills. Reasons: 'tighten' (ordering / triangle-inequality /
        # forbidden azimuth arcs / 4-corner quasiconvex pair bounds empty the box), 'pairdist'
        # (t1 upper / t4 lower bound from centre distances), 'G1', 'G2', 'G3', 'exact' (AC-3 spin
        # domain wipe-out on that table / exact midpoint refinement).
        log = getattr(self, "_leaflog", None)
        ix = np.arange(len(lo))
        for _ in range(2):
            lo[:, 2] = np.maximum(lo[:, 2], lo[:, 0])
            lo[:, 4] = np.maximum(lo[:, 4], lo[:, 0])
            lo[:, 6] = np.maximum(lo[:, 6], np.maximum(lo[:, 2], lo[:, 4]))
            hi[:, 0] = np.minimum(hi[:, 0], np.minimum(hi[:, 2], hi[:, 4]))
            hi[:, 2] = np.minimum(hi[:, 2], hi[:, 6])
            hi[:, 4] = np.minimum(hi[:, 4], hi[:, 6])

            t1_lo = lo[:, 0]
            hi[:, 2] = np.minimum(hi[:, 2], np.pi - 0.5 * t1_lo + EPS)
            hi[:, 4] = np.minimum(hi[:, 4], np.pi - 0.5 * t1_lo + EPS)
            for i, j in self.pairs_ij:
                hi[:, 2 * i] = np.minimum(hi[:, 2 * i], TWOPI - t1_lo - lo[:, 2 * j] + EPS)
                hi[:, 2 * j] = np.minimum(hi[:, 2 * j], TWOPI - t1_lo - lo[:, 2 * i] + EPS)
                hi[:, 0]     = np.minimum(hi[:, 0],     TWOPI - lo[:, 2 * i] - lo[:, 2 * j] + EPS)

            lo[:, 5] = np.maximum(lo[:, 5], lo[:, 3])
            hi[:, 3] = np.minimum(hi[:, 3], hi[:, 5])

            for i in range(4):
                pmin = self.psi_min_at(hi[:, 2 * i])
                has_p = pmin > 0
                if not has_p.any():
                    continue
                xlo, xhi = lo[:, 2 * i + 1], hi[:, 2 * i + 1]
                for m_idx in (0, 1, 2, 3):
                    center = m_idx * T120
                    fa, fb = center - pmin, center + pmin
                    kill = has_p & (xlo > fa) & (xhi < fb)
                    xlo = np.where(kill, xhi + 1.0, xlo)
                    clip_l = has_p & (xlo > fa) & (xlo < fb) & (xhi >= fb)
                    xlo = np.where(clip_l, fb, xlo)
                    clip_r = has_p & (xhi > fa) & (xhi < fb) & (xlo <= fa)
                    xhi = np.where(clip_r, fa, xhi)
                lo[:, 2 * i + 1], hi[:, 2 * i + 1] = xlo, xhi

            b1_hi = np.clip(np.floor(hi[:, 1] / self.G2.hphi).astype(int), 0, self.G2.M // 2 - 1)
            lo[:, 0] = np.maximum(lo[:, 0], self.d_min_tab[b1_hi] - EPS)

            ok = (lo <= hi).all(axis=1)
            if not ok.any():
                if log is not None:
                    log.extend((int(i), "tighten") for i in ix)
                return lo[:0], hi[:0]
            cos_t1 = np.cos(np.clip(lo[:, 0], 0.0, 0.5 * math.pi))
            for i, j in self.pairs_ij:
                ti_lo, ti_hi = lo[:, 2 * i], hi[:, 2 * i]
                tj_lo, tj_hi = lo[:, 2 * j], hi[:, 2 * j]
                ci_lo, ci_hi = np.cos(ti_lo), np.cos(ti_hi)
                si_lo, si_hi = np.sin(ti_lo), np.sin(ti_hi)
                cj_lo, cj_hi = np.cos(tj_lo), np.cos(tj_hi)
                sj_lo, sj_hi = np.sin(tj_lo), np.sin(tj_hi)

                # 1. Exact 4-corner upper bound c_ub on cos(psi_i - psi_j):
                if i == 0:
                    n00, n01 = ci_lo * (1.0 - cj_lo), ci_lo * (1.0 - cj_hi)
                    n10, n11 = ci_hi * (1.0 - cj_lo), ci_hi * (1.0 - cj_hi)
                else:
                    n00, n01 = cos_t1 - ci_lo * cj_lo, cos_t1 - ci_lo * cj_hi
                    n10, n11 = cos_t1 - ci_hi * cj_lo, cos_t1 - ci_hi * cj_hi
                c00 = (n00 + EPS) / np.maximum(si_lo * sj_lo, 1e-12)
                c01 = (n01 + EPS) / np.maximum(si_lo * sj_hi, 1e-12)
                c10 = (n10 + EPS) / np.maximum(si_hi * sj_lo, 1e-12)
                c11 = (n11 + EPS) / np.maximum(si_hi * sj_hi, 1e-12)
                c_ub = np.maximum(np.maximum(c00, c01), np.maximum(c10, c11))
                alpha = np.arccos(np.clip(c_ub, -1.0, 1.0)) - EPS
                for a_idx, b_idx in ((2 * i + 1, 2 * j + 1), (2 * j + 1, 2 * i + 1)):
                    xlo, xhi = lo[:, a_idx], hi[:, a_idx]
                    ylo, yhi = lo[:, b_idx], hi[:, b_idx]
                    valid_arc = ok & (alpha > 0) & (yhi - ylo < 2 * alpha)
                    if not valid_arc.any():
                        continue
                    for k_shift in (-1, 0, 1):
                        fa = yhi - alpha + k_shift * TWOPI
                        fb = ylo + alpha + k_shift * TWOPI
                        kill = valid_arc & (xlo > fa) & (xhi < fb)
                        xlo = np.where(kill, xhi + 1.0, xlo)
                        clip_l = valid_arc & (xlo > fa) & (xlo < fb) & (xhi >= fb)
                        xlo = np.where(clip_l, fb, xlo)
                        clip_r = valid_arc & (xhi > fa) & (xhi < fb) & (xlo <= fa)
                        xhi = np.where(clip_r, fa, xhi)
                    lo[:, a_idx], hi[:, a_idx] = xlo, xhi

                # 2. Quasiconvex 4-corner feasibility + 4-edge t-interval tightening:
                c_min = min_cos_diff(lo[:, 2 * i + 1], hi[:, 2 * i + 1],
                                     lo[:, 2 * j + 1], hi[:, 2 * j + 1])
                f00 = n00 - c_min * si_lo * sj_lo + EPS
                f01 = n01 - c_min * si_lo * sj_hi + EPS
                f10 = n10 - c_min * si_hi * sj_lo + EPS
                f11 = n11 - c_min * si_hi * sj_hi + EPS
                alive_p = (
                    ok
                    & (lo[:, 2 * i + 1] <= hi[:, 2 * i + 1])
                    & (lo[:, 2 * j + 1] <= hi[:, 2 * j + 1])
                    & ((f00 >= 0.0) | (f01 >= 0.0) | (f10 >= 0.0) | (f11 >= 0.0))
                )
                lo[:, 0] = np.where(alive_p | ~ok, lo[:, 0], hi[:, 0] + 1.0)
                ok &= alive_p
                if not ok.any():
                    break

                m_jlo = ok & (f00 < 0.0) & (f10 < 0.0)
                if m_jlo.any():
                    idx = np.nonzero(m_jlo)[0]
                    rhs0 = ci_lo[idx] if i == 0 else cos_t1[idx]
                    rhs1 = ci_hi[idx] if i == 0 else cos_t1[idx]
                    r0 = np.where(f01[idx] >= 0.0, _root_up(rhs0, ci_lo[idx], c_min[idx] * si_lo[idx], tj_lo[idx]), tj_hi[idx])
                    r1 = np.where(f11[idx] >= 0.0, _root_up(rhs1, ci_hi[idx], c_min[idx] * si_hi[idx], tj_lo[idx]), tj_hi[idx])
                    lo[idx, 2 * j] = np.maximum(lo[idx, 2 * j], np.minimum(r0, r1))

                m_jhi = ok & (f01 < 0.0) & (f11 < 0.0)
                if m_jhi.any():
                    idx = np.nonzero(m_jhi)[0]
                    rhs0 = ci_lo[idx] if i == 0 else cos_t1[idx]
                    rhs1 = ci_hi[idx] if i == 0 else cos_t1[idx]
                    r0 = np.where(f00[idx] >= 0.0, _root_dn(rhs0, ci_lo[idx], c_min[idx] * si_lo[idx], tj_hi[idx]), tj_lo[idx])
                    r1 = np.where(f10[idx] >= 0.0, _root_dn(rhs1, ci_hi[idx], c_min[idx] * si_hi[idx], tj_hi[idx]), tj_lo[idx])
                    hi[idx, 2 * j] = np.minimum(hi[idx, 2 * j], np.maximum(r0, r1))

                if i > 0:
                    m_ilo = ok & (f00 < 0.0) & (f01 < 0.0)
                    if m_ilo.any():
                        idx = np.nonzero(m_ilo)[0]
                        r0 = np.where(f10[idx] >= 0.0, _root_up(cos_t1[idx], cj_lo[idx], c_min[idx] * sj_lo[idx], ti_lo[idx]), ti_hi[idx])
                        r1 = np.where(f11[idx] >= 0.0, _root_up(cos_t1[idx], cj_hi[idx], c_min[idx] * sj_hi[idx], ti_lo[idx]), ti_hi[idx])
                        lo[idx, 2 * i] = np.maximum(lo[idx, 2 * i], np.minimum(r0, r1))

                    m_ihi = ok & (f10 < 0.0) & (f11 < 0.0)
                    if m_ihi.any():
                        idx = np.nonzero(m_ihi)[0]
                        r0 = np.where(f00[idx] >= 0.0, _root_dn(cos_t1[idx], cj_lo[idx], c_min[idx] * sj_lo[idx], ti_hi[idx]), ti_lo[idx])
                        r1 = np.where(f01[idx] >= 0.0, _root_dn(cos_t1[idx], cj_hi[idx], c_min[idx] * sj_hi[idx], ti_hi[idx]), ti_lo[idx])
                        hi[idx, 2 * i] = np.minimum(hi[idx, 2 * i], np.maximum(r0, r1))
                else:
                    m_1hi = ok & (f10 < 0.0) & (f11 < 0.0)
                    if m_1hi.any():
                        idx = np.nonzero(m_1hi)[0]
                        z = np.zeros(len(idx))
                        r0 = np.where(f00[idx] >= 0.0, _root_dn(z, 1.0 - cj_lo[idx], -c_min[idx] * sj_lo[idx], ti_hi[idx]), ti_lo[idx])
                        r1 = np.where(f01[idx] >= 0.0, _root_dn(z, 1.0 - cj_hi[idx], -c_min[idx] * sj_hi[idx], ti_hi[idx]), ti_lo[idx])
                        hi[idx, 0] = np.minimum(hi[idx, 0], np.maximum(r0, r1))

        lo[:, 2] = np.maximum(lo[:, 2], lo[:, 0])
        lo[:, 4] = np.maximum(lo[:, 4], lo[:, 0])
        lo[:, 6] = np.maximum(lo[:, 6], np.maximum(lo[:, 2], lo[:, 4]))
        hi[:, 0] = np.minimum(hi[:, 0], np.minimum(hi[:, 2], hi[:, 4]))
        hi[:, 2] = np.minimum(hi[:, 2], hi[:, 6])
        hi[:, 4] = np.minimum(hi[:, 4], hi[:, 6])
        lo[:, 5] = np.maximum(lo[:, 5], lo[:, 3])
        hi[:, 3] = np.minimum(hi[:, 3], hi[:, 5])

        ok = (lo <= hi).all(axis=1)
        if log is not None:
            log.extend((int(i), "tighten") for i in ix[~ok])
        lo, hi, ix = lo[ok], hi[ok], ix[ok]
        if not len(lo):
            return lo, hi

        mid = 0.5 * (lo + hi)
        w = 0.5 * (hi - lo)
        t_lo, t_hi = lo[:, 0::2], hi[:, 0::2]
        t_m, psi_m = mid[:, 0::2].copy(), mid[:, 1::2].copy()
        wt, wpsi = w[:, 0::2], w[:, 1::2]
        Sc = max_sin(t_lo, t_hi)
        c_wpsi = np.cos(np.minimum(wpsi, math.pi))
        s_tm = np.sin(t_m)
        c_tm = np.cos(t_m)
        g_lo = c_tm * np.cos(t_lo) + c_wpsi * s_tm * np.sin(t_lo)
        g_hi = c_tm * np.cos(t_hi) + c_wpsi * s_tm * np.sin(t_hi)
        g_min = np.minimum(g_lo, g_hi)
        Dc_mid = np.where(g_min >= 0.0, np.arccos(np.clip(g_min, -1.0, 1.0)), _dc_np(wt, Sc * wpsi))
        Dc_sp = math.pi - t_lo
        use_sp = Dc_sp < Dc_mid
        Dc = np.where(use_sp, Dc_sp, Dc_mid)
        t_m = np.where(use_sp, math.pi - 1e-12, t_m)
        psi_m = np.where(use_sp, 0.0, psi_m)
        M0 = rot(t_m, psi_m, np.zeros_like(t_m))
        C = M0[..., :, 2]

        dm_pairs = np.empty((len(lo), 6))
        t1_ub = hi[:, 0].copy()
        t4_lb = lo[:, 6].copy()
        for p_idx, (i, j) in enumerate(self.pairs_ij):
            d = np.arccos(np.clip((C[:, i] * C[:, j]).sum(-1), -1, 1))
            dm_pairs[:, p_idx] = d
            t1_ub = np.minimum(t1_ub, d + Dc[:, i] + Dc[:, j] + EPS)
            if i == 0:
                t4_lb = np.maximum(t4_lb, d - Dc[:, 0] - Dc[:, j] - EPS)
        lo[:, 6] = t4_lb
        ok = (lo[:, 0] <= t1_ub) & (lo[:, 6] <= hi[:, 6])
        if not ok.all():
            if log is not None:
                log.extend((int(i), "pairdist") for i in ix[~ok])
            lo, hi, t_m, psi_m, Dc, M0, dm_pairs, t1_ub, ix = (
                x[ok] for x in (lo, hi, t_m, psi_m, Dc, M0, dm_pairs, t1_ub, ix)
            )
        if not len(lo):
            return lo, hi

        alive, valid1 = self.G1.prune_with_valid(t_m, psi_m, Dc, M0, dm_pairs, self.pairs_ij)
        if not alive.all():
            if log is not None:
                log.extend((int(i), "G1") for i in ix[~alive])
            lo, hi, t_m, psi_m, Dc, M0, dm_pairs, t1_ub, valid1, ix = (
                x[alive] for x in (lo, hi, t_m, psi_m, Dc, M0, dm_pairs, t1_ub, valid1, ix)
            )
        if not len(lo):
            return lo, hi

        max_dc123 = Dc[:, :3].max(axis=1)
        small_dc = np.nonzero(max_dc123 < self.g2_thresh)[0]
        if len(small_dc):
            lo_s, hi_s = lo[small_dc], hi[small_dc]
            tm_s, pm_s, Dc_s = t_m[small_dc], psi_m[small_dc], Dc[small_dc]
            M0_s, dmp_s = M0[small_dc], dm_pairs[small_dc]
            alive2, valid2 = self.G2.prune_with_valid(
                tm_s, pm_s, Dc_s, M0_s, dmp_s, self.pairs_ij,
                init_valid=np.repeat(valid1[small_dc], 3, axis=2),
                lo=lo_s, hi=hi_s,
                skip_star_below_rad=(self.g3_thresh if self.G3 is not None else 0.0)
            )
            reason = np.full(len(small_dc), "G2", dtype=object)
            lo[small_dc], hi[small_dc] = lo_s, hi_s
            t_m[small_dc], psi_m[small_dc], Dc[small_dc] = tm_s, pm_s, Dc_s
            M0[small_dc], dm_pairs[small_dc] = M0_s, dmp_s
            if self.G3 is not None:
                sub3 = np.nonzero(alive2 & (max_dc123[small_dc] < self.g3_thresh))[0]
                if len(sub3):
                    idx3 = small_dc[sub3]
                    lo_3, hi_3 = lo[idx3], hi[idx3]
                    tm_3, pm_3, Dc_3 = t_m[idx3], psi_m[idx3], Dc[idx3]
                    M0_3, dmp_3 = M0[idx3], dm_pairs[idx3]
                    alive3, valid3 = self.G3.prune_with_valid(
                        tm_3, pm_3, Dc_3, M0_3, dmp_3, self.pairs_ij,
                        init_valid=np.repeat(valid2[sub3], 2, axis=2),
                        lo=lo_3, hi=hi_3
                    )
                    lo[idx3], hi[idx3] = lo_3, hi_3
                    t_m[idx3], psi_m[idx3], Dc[idx3] = tm_3, pm_3, Dc_3
                    M0[idx3], dm_pairs[idx3] = M0_3, dmp_3
                    if self.exact_thresh > 0:
                        u_max3 = valid3[:, :3].sum(axis=2).max(axis=1)
                        sub_ex = np.nonzero(alive3 & ((Dc[idx3, :3].max(axis=1) < self.exact_thresh) | ((Dc[idx3, :3].max(axis=1) < math.radians(1.75)) & (u_max3 <= 16))))[0]
                        if len(sub_ex):
                            idx_ex = idx3[sub_ex]
                            lo_ex, hi_ex = lo[idx_ex], hi[idx_ex]
                            tm_ex, pm_ex, Dc_ex = t_m[idx_ex], psi_m[idx_ex], Dc[idx_ex]
                            M0_ex, dmp_ex = M0[idx_ex], dm_pairs[idx_ex]
                            alive_ex = prune_exact_spin(
                                self.F, self.sinR, self.pairs_ij,
                                tm_ex, pm_ex, Dc_ex,
                                M0_ex, dmp_ex, valid3[sub_ex], lo=lo_ex, hi=hi_ex, G3=self.G3
                            )
                            lo[idx_ex], hi[idx_ex] = lo_ex, hi_ex
                            t_m[idx_ex], psi_m[idx_ex], Dc[idx_ex] = tm_ex, pm_ex, Dc_ex
                            M0[idx_ex], dm_pairs[idx_ex] = M0_ex, dmp_ex
                            alive3[sub_ex] = alive_ex
                            r3 = np.full(len(sub3), "G3", dtype=object); r3[sub_ex[~alive_ex]] = "exact"
                        else:
                            r3 = np.full(len(sub3), "G3", dtype=object)
                    else:
                        r3 = np.full(len(sub3), "G3", dtype=object)
                    reason[sub3] = r3
                    alive2[sub3] = alive3
            elif self.exact_thresh > 0:
                sub_ex = np.nonzero(alive2 & (Dc[small_dc, :3].max(axis=1) < self.exact_thresh))[0]
                if len(sub_ex):
                    idx_ex = small_dc[sub_ex]
                    alive2[sub_ex] = prune_exact_spin(
                        self.F, self.sinR, self.pairs_ij,
                        t_m[idx_ex], psi_m[idx_ex], Dc[idx_ex],
                        M0[idx_ex], dm_pairs[idx_ex], valid2[sub_ex]
                    )
                    reason[sub_ex] = "exact" 
            keep = np.ones(len(lo), dtype=bool)
            keep[small_dc] = alive2
            if log is not None:
                log.extend((int(ix[small_dc[q]]), reason[q]) for q in np.nonzero(~alive2)[0])
            lo, hi, t1_ub, ix = lo[keep], hi[keep], t1_ub[keep], ix[keep]

        hi[:, 0] = np.minimum(hi[:, 0], t1_ub)
        return lo, hi

    def size(self, lo, hi, minsize=math.radians(0.05)):
        w = hi - lo
        sc = np.empty_like(w)
        sc[:, 0::2] = w[:, 0::2]
        sc[:, 1::2] = w[:, 1::2] * max_sin(lo[:, 0::2], hi[:, 0::2])
        sc[:, 7] = np.where(hi[:, 6] >= math.pi - 1e-9, 0.0, sc[:, 7])
        max_eq = sc[:, :6].max(axis=1)
        mask = max_eq >= minsize
        sc[mask, 6:8] *= 0.25
        return sc


_WORKER_B = None


def _init_worker(deg, cache_dir):
    global _WORKER_B
    _WORKER_B = FarBnB(deg, cache_dir=cache_dir)


def _inside_collar(lo, hi, collar_rad):
    """True for boxes completely contained in the l_inf ball of radius collar_rad around C_SYM[:7] (psi_4 is degenerate at South Pole)."""
    return (np.maximum(np.abs(lo[:, :7] - C_SYM[:7]), np.abs(hi[:, :7] - C_SYM[:7])).max(axis=1) <= collar_rad)


def _clip_collar_straddle(lo, hi, collar_rad):
    """For boxes where 6 of 7 coords lie inside C_SYM[:7] +/- collar_rad and the 7th straddles one boundary,
    peel off the interior collar slice and clip the 7th coordinate to the exterior of the collar."""
    if collar_rad <= 0 or not len(lo):
        return 0
    c = C_SYM[:7]
    in_k = (lo[:, :7] >= c - collar_rad) & (hi[:, :7] <= c + collar_rad)
    ov_k = (lo[:, :7] <= c + collar_rad) & (hi[:, :7] >= c - collar_rad)
    one_out = ov_k.all(axis=1) & (in_k.sum(axis=1) == 6)
    if not one_out.any():
        return 0
    n_peeled = 0
    for k in range(7):
        m = one_out & (~in_k[:, k])
        if not m.any():
            continue
        c_lo, c_hi = c[k] - collar_rad, c[k] + collar_rad
        clip_hi = m & (lo[:, k] < c_lo) & (hi[:, k] > c_lo) & (hi[:, k] <= c_hi)
        clip_lo = m & (lo[:, k] >= c_lo) & (lo[:, k] < c_hi) & (hi[:, k] > c_hi)
        if clip_hi.any():
            hi[clip_hi, k] = c_lo
            n_peeled += int(clip_hi.sum())
        if clip_lo.any():
            lo[clip_lo, k] = c_hi
            n_peeled += int(clip_lo.sum())
    return n_peeled


def _bfs_chunk(args):
    lo, hi = args
    return _WORKER_B.filter_and_tighten(lo, hi)


def _run_shard(args):
    if len(args) == 7:
        lo0, hi0, d0, deadline, minsize_deg, collar_deg, slice_sec = args
        if isinstance(d0, np.ndarray):
            stack = []
            for d_val in np.unique(d0):
                m_d = np.nonzero(d0 == d_val)[0]
                for k in range(0, len(m_d), 8):
                    idx_k = m_d[k:k+8]
                    stack.append((lo0[idx_k], hi0[idx_k], int(d_val)))
        else:
            stack = [(lo0[k:k+8], hi0[k:k+8], int(d0)) for k in range(0, len(lo0), 8)]
        stop_t = min(deadline, time.time() + slice_sec) if slice_sec > 0 else deadline
        return_stack = True
    else:
        lo0, hi0, d0, deadline, minsize_deg, collar_deg = args
        stack = [(lo0[k:k+8], hi0[k:k+8], int(d0)) for k in range(0, len(lo0), 8)]
        stop_t = deadline
        return_stack = False
    B = _WORKER_B
    minsize = math.radians(minsize_deg)
    collar_rad = math.radians(collar_deg)
    proc = 0
    surv = 0
    in_collar = 0
    while stack:
        lo, hi, dep = stack.pop()
        if len(lo) > 64:
            stack.append((lo[64:], hi[64:], dep))
            lo, hi = lo[:64], hi[:64]
        proc += len(lo)
        if collar_rad > 0:
            in_collar += _clip_collar_straddle(lo, hi, collar_rad)
        lo, hi = B.filter_and_tighten(lo, hi)
        if not len(lo):
            continue
        if collar_rad > 0:
            ic = _inside_collar(lo, hi, collar_rad)
            if ic.any():
                in_collar += int(ic.sum())
                lo, hi = lo[~ic], hi[~ic]
                if not len(lo):
                    continue
        sc = B.size(lo, hi)
        big = sc.max(1)
        small = big < minsize
        surv += int(small.sum())
        lo, hi, sc = lo[~small], hi[~small], sc[~small]
        if len(lo):
            k = sc.argmax(1)
            idx = np.arange(len(lo))
            m = 0.5 * (lo[idx, k] + hi[idx, k])
            lo2, hi2 = lo.copy(), hi.copy()
            hi[idx, k] = m
            lo2[idx, k] = m
            stack.append((np.concatenate([lo, lo2]), np.concatenate([hi, hi2]), dep + 1))
        if time.time() > stop_t:
            break
    pending = sum(len(x[0]) for x in stack)
    rem_weight = sum(len(x[0]) * (0.5 ** x[2]) for x in stack)
    if return_stack:
        if stack:
            lo_r = np.concatenate([x[0] for x in stack])
            hi_r = np.concatenate([x[1] for x in stack])
            dep_r = np.concatenate([np.full(len(x[0]), x[2], dtype=int) for x in stack])
        else:
            lo_r, hi_r, dep_r = lo0[:0], hi0[:0], np.empty(0, dtype=int)
        return proc, pending, surv, in_collar, rem_weight, lo_r, hi_r, dep_r
    return proc, pending, surv, in_collar, rem_weight


def check_control_98(cache_dir=None, minsize_deg=0.05):
    """Verify that at theta = 98.0 deg < theta*, the canonical K_{2,3} packing C_SYM survives to minsize."""
    t0 = time.time()
    B = FarBnB(98.0, cache_dir=cache_dir)
    lo, hi = B.initial()
    minsize = math.radians(minsize_deg)
    for step in range(90):
        lo, hi = B.filter_and_tighten(lo, hi)
        has = ((lo <= C_SYM + 1e-12) & (C_SYM - 1e-12 <= hi)).all(axis=1)
        if not has.any():
            return {"theta_deg": 98.0, "passed": False, "lost_at_step": step,
                    "elapsed_s": round(time.time() - t0, 2)}
        lo, hi = lo[has], hi[has]
        sc = B.size(lo, hi)
        max_sc_deg = float(math.degrees(sc.max()))
        if sc.max() < minsize:
            return {"theta_deg": 98.0, "passed": True, "steps": step,
                    "final_max_size_deg": round(max_sc_deg, 5),
                    "surviving_boxes_containing_c_sym": int(len(lo)),
                    "elapsed_s": round(time.time() - t0, 2)}
        k = sc.argmax(1)
        idx = np.arange(len(lo))
        m = 0.5 * (lo[idx, k] + hi[idx, k])
        lo2, hi2 = lo.copy(), hi.copy()
        hi[idx, k] = m
        lo2[idx, k] = m
        lo, hi = np.concatenate([lo, lo2]), np.concatenate([hi, hi2])
    return {"theta_deg": 98.0, "passed": False, "steps": 90,
            "elapsed_s": round(time.time() - t0, 2)}


def solve_angle(theta_deg, max_sec=60.0, workers=8, minsize_deg=0.05, collar_deg=0.0, cache_dir=None, ckpt_path=None):
    t_init = time.time()
    B = FarBnB(theta_deg, cache_dir=cache_dir)
    grid_sec = time.time() - t_init
    t0 = time.time()
    lo, hi = B.initial()
    minsize = math.radians(minsize_deg)
    collar_rad = math.radians(collar_deg)
    proc_bfs = 0
    surv_bfs = 0
    collar_bfs = 0
    d_bfs = 0
    bfs_depth = 16 if theta_deg <= 101.0 else 12
    pool = ProcessPoolExecutor(max_workers=workers, initializer=_init_worker, initargs=(theta_deg, cache_dir)) if workers > 1 else None
    resumed = False
    tot_proc = 0
    tot_surv = 0
    tot_collar = 0
    dep_init = None
    if ckpt_path and os.path.exists(ckpt_path):
        with np.load(ckpt_path) as ck:
            lo, hi, dep_init = ck["lo"].copy(), ck["hi"].copy(), ck["dep"].copy()
            tot_proc = int(ck["tot_proc"])
            tot_surv = int(ck["tot_surv"])
            tot_collar = int(ck["tot_collar"])
        resumed = True
        print(f"  [resumed from {ckpt_path}: {len(lo)} pending boxes, {tot_proc} processed]", flush=True)
    try:
      for depth in range(0 if resumed else bfs_depth):
        proc_bfs += len(lo)
        if pool is not None and len(lo) >= 1024:
            n_ch = min(workers * 4, max(1, len(lo) // 256))
            chunks = [(lo[i::n_ch].copy(), hi[i::n_ch].copy()) for i in range(n_ch)]
            res_c = list(pool.map(_bfs_chunk, chunks))
            lo_c = [r[0] for r in res_c if len(r[0])]
            hi_c = [r[1] for r in res_c if len(r[1])]
            lo = np.concatenate(lo_c) if lo_c else lo[:0]
            hi = np.concatenate(hi_c) if hi_c else hi[:0]
        elif len(lo) > 4000:
            lo_c, hi_c = [], []
            for c in range(0, len(lo), 4000):
                l, h = B.filter_and_tighten(lo[c:c + 4000], hi[c:c + 4000])
                if len(l):
                    lo_c.append(l); hi_c.append(h)
            lo = np.concatenate(lo_c) if lo_c else lo[:0]
            hi = np.concatenate(hi_c) if hi_c else hi[:0]
        else:
            lo, hi = B.filter_and_tighten(lo, hi)
        if not len(lo):
            break
        if collar_rad > 0:
            ic = _inside_collar(lo, hi, collar_rad)
            if ic.any():
                collar_bfs += int(ic.sum())
                lo, hi = lo[~ic], hi[~ic]
                if not len(lo):
                    break
        sc = B.size(lo, hi)
        big = sc.max(1)
        small = big < minsize
        surv_bfs += int(small.sum())
        lo, hi, sc = lo[~small], hi[~small], sc[~small]
        if not len(lo):
            break
        k = sc.argmax(1)
        idx = np.arange(len(lo))
        m = 0.5 * (lo[idx, k] + hi[idx, k])
        lo2, hi2 = lo.copy(), hi.copy()
        hi[idx, k] = m
        lo2[idx, k] = m
        lo, hi = np.concatenate([lo, lo2]), np.concatenate([hi, hi2])
        d_bfs = depth + 1

      if not len(lo) or workers <= 1:
        if len(lo):
            p, pend, s, col, rem = _init_single_and_run(
                B, lo, hi, d_bfs, t0 + max_sec, minsize_deg, collar_deg
            )
            proc_bfs += p
            surv_bfs += s
            collar_bfs += col
        else:
            pend, rem = 0, 0.0
        search_sec = time.time() - t0
        out = {
            "theta_deg": theta_deg,
            "complete": pend == 0 and surv_bfs == 0,
            "boxes_processed": int(proc_bfs),
            "boxes_pending": int(pend),
            "survivors": int(surv_bfs),
            "completed_tree_pct": round(100.0 * (1.0 - rem), 5),
            "grid_build_s": round(grid_sec, 2),
            "search_s": round(search_sec, 2),
            "workers": 1,
        }
        if collar_deg > 0:
            out["collar_deg"] = collar_deg
            out["collar_boxes"] = int(collar_bfs)
        return out

      n_shards = min(workers * 2, len(lo))
      deadline = t0 + max_sec
      slice_sec = 25.0 if max_sec >= 60.0 else 0.0
      if not resumed:
          tot_proc = proc_bfs
          tot_surv = surv_bfs
          tot_collar = collar_bfs
          dep_init = np.full(len(lo), d_bfs, dtype=int)
      ord_d = np.argsort(dep_init); lo, hi, dep_init = lo[ord_d], hi[ord_d], dep_init[ord_d]
      shards = [(lo[i::n_shards].copy(), hi[i::n_shards].copy(), dep_init[i::n_shards].copy(), deadline, minsize_deg, collar_deg, slice_sec)
              for i in range(n_shards)]
      tot_pend = 0
      tot_rem = 0.0
      wave = 0
      lo_rem, hi_rem, dep_rem = lo, hi, dep_init
      tot_pend = len(lo_rem)
      tot_rem = float(np.ldexp(1.0, -dep_rem).sum())
      while len(lo_rem):
          wave += 1
          d_min = int(dep_rem.min())
          m_min = dep_rem == d_min
          n_min = int(m_min.sum())
          if d_min <= 64 and n_min >= 128 and len(lo_rem) <= 800000:
              idx_min = np.nonzero(m_min)[0]
              if len(idx_min) > 36864:
                  idx_do = idx_min[:36864]
                  m_do = np.zeros(len(lo_rem), dtype=bool)
                  m_do[idx_do] = True
                  n_min = len(idx_do)
              else:
                  m_do = m_min
              l_sh, h_sh = lo_rem[m_do].copy(), hi_rem[m_do].copy()
              if collar_rad > 0:
                  tot_collar += _clip_collar_straddle(l_sh, h_sh, collar_rad)
              l_oth, h_oth, d_oth = lo_rem[~m_do], hi_rem[~m_do], dep_rem[~m_do]
              n_ch = min(workers * 2, max(1, len(l_sh) // 32))
              chunks = [(l_sh[i::n_ch].copy(), h_sh[i::n_ch].copy()) for i in range(n_ch)]
              res_c = list(pool.map(_bfs_chunk, chunks))
              tot_proc += n_min
              l_s = np.concatenate([r[0] for r in res_c if len(r[0])]) if any(len(r[0]) for r in res_c) else l_sh[:0]
              h_s = np.concatenate([r[1] for r in res_c if len(r[1])]) if any(len(r[1]) for r in res_c) else h_sh[:0]
              n_surv_d = len(l_s)
              if len(l_s) and collar_rad > 0:
                  tot_collar += _clip_collar_straddle(l_s, h_s, collar_rad)
                  ic = _inside_collar(l_s, h_s, collar_rad)
                  if ic.any():
                      tot_collar += int(ic.sum())
                      l_s, h_s = l_s[~ic], h_s[~ic]
              if len(l_s):
                  sc = B.size(l_s, h_s)
                  small = sc.max(1) < minsize
                  if small.any():
                      tot_surv += int(small.sum())
                      l_s, h_s, sc = l_s[~small], h_s[~small], sc[~small]
              if len(l_s):
                  k = sc.argmax(1)
                  idx = np.arange(len(l_s))
                  m = 0.5 * (l_s[idx, k] + h_s[idx, k])
                  l_s2, h_s2 = l_s.copy(), h_s.copy()
                  h_s[idx, k] = m
                  l_s2[idx, k] = m
                  l_ch = np.concatenate([l_s, l_s2])
                  h_ch = np.concatenate([h_s, h_s2])
                  d_ch = np.full(len(l_ch), d_min + 1, dtype=int)
                  lo_rem = np.concatenate([l_oth, l_ch])
                  hi_rem = np.concatenate([h_oth, h_ch])
                  dep_rem = np.concatenate([d_oth, d_ch])
              else:
                  lo_rem, hi_rem, dep_rem = l_oth, h_oth, d_oth
              if not len(lo_rem):
                  tot_pend = 0
                  tot_rem = 0.0
                  if ckpt_path and os.path.exists(ckpt_path):
                      os.remove(ckpt_path)
                  break
              tot_pend = len(lo_rem)
              tot_rem = float(np.ldexp(1.0, -dep_rem).sum())
              if ckpt_path:
                  np.savez(ckpt_path, lo=lo_rem, hi=hi_rem, dep=dep_rem, tot_proc=tot_proc, tot_surv=tot_surv, tot_collar=tot_collar)
              print(f"  [wave {wave} (bfs dep={d_min}: {n_min}->{n_surv_d}): {time.time()-t0:.1f}s, proc={tot_proc}, pend={tot_pend}, surv={tot_surv}, tree={100.0*(1.0-tot_rem):.5f}%]", flush=True)
              if time.time() >= deadline:
                  break
              continue
          ord_r = np.argsort(dep_rem); lo_rem, hi_rem, dep_rem = lo_rem[ord_r], hi_rem[ord_r], dep_rem[ord_r]
          n_sh = min(workers * 2, len(lo_rem))
          shards = [(lo_rem[i::n_sh].copy(), hi_rem[i::n_sh].copy(), dep_rem[i::n_sh].copy(), deadline, minsize_deg, collar_deg, slice_sec)
                    for i in range(n_sh)]
          res = list(pool.map(_run_shard, shards))
          tot_proc += sum(r[0] for r in res)
          tot_surv += sum(r[2] for r in res)
          tot_collar += sum(r[3] for r in res)
          rem_lo = [r[5] for r in res if len(r[5])]
          if not rem_lo:
              tot_pend = 0
              tot_rem = 0.0
              if ckpt_path and os.path.exists(ckpt_path):
                  os.remove(ckpt_path)
              break
          lo_rem = np.concatenate(rem_lo)
          hi_rem = np.concatenate([r[6] for r in res if len(r[6])])
          dep_rem = np.concatenate([r[7] for r in res if len(r[7])])
          tot_pend = len(lo_rem)
          tot_rem = float(np.ldexp(1.0, -dep_rem).sum())
          if ckpt_path:
              np.savez(ckpt_path, lo=lo_rem, hi=hi_rem, dep=dep_rem, tot_proc=tot_proc, tot_surv=tot_surv, tot_collar=tot_collar)
          print(f"  [wave {wave} (dfs d_min={int(dep_rem.min())}): {time.time()-t0:.1f}s, proc={tot_proc}, pend={tot_pend}, surv={tot_surv}, tree={100.0*(1.0-tot_rem):.5f}%]", flush=True)
          if time.time() >= deadline:
              break
    finally:
      if pool is not None:
        pool.shutdown()
    search_sec = time.time() - t0
    out = {
        "theta_deg": theta_deg,
        "complete": tot_pend == 0 and tot_surv == 0,
        "boxes_processed": int(tot_proc),
        "boxes_pending": int(tot_pend),
        "survivors": int(tot_surv),
        "completed_tree_pct": round(100.0 * (1.0 - tot_rem), 5),
        "grid_build_s": round(grid_sec, 2),
        "search_s": round(search_sec, 2),
        "workers": workers,
    }
    if collar_deg > 0:
        out["collar_deg"] = collar_deg
        out["collar_boxes"] = int(tot_collar)
    return out


def _init_single_and_run(B, lo, hi, d0, deadline, minsize_deg, collar_deg):
    global _WORKER_B
    _WORKER_B = B
    return _run_shard((lo, hi, d0, deadline, minsize_deg, collar_deg))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--angles", type=float, nargs="+", default=[104.0, 102.0, 100.0, 98.5])
    ap.add_argument("--max-sec", type=float, default=180.0)
    ap.add_argument("--collar-deg", type=float, default=0.0)
    ap.add_argument("--workers", type=int, default=min(24, os.cpu_count() or 8))
    ap.add_argument("--cache-dir", type=str, default=None)
    ap.add_argument("--ckpt-dir", type=str, default=None)
    _ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    _DEF_OUT = os.path.join(_ROOT, "results", "n5_far.json") if os.path.basename(os.path.dirname(os.path.abspath(__file__))) == "python" else "results/n5_far.json"
    ap.add_argument("--out", type=str, default=_DEF_OUT)
    args = ap.parse_args()

    ctrl = check_control_98(cache_dir=args.cache_dir)
    print(f"[control 98.0 deg] {ctrl}", flush=True)
    assert ctrl["passed"], f"Control 98.0 failed: {ctrl}"

    runs = []
    for deg in args.angles:
        ck_p = os.path.join(args.ckpt_dir, f"ckpt_{deg:.4f}_c{args.collar_deg:.1f}.npz") if args.ckpt_dir else None
        r = solve_angle(deg, max_sec=args.max_sec, workers=args.workers,
                        collar_deg=args.collar_deg, cache_dir=args.cache_dir, ckpt_path=ck_p)
        print(f"[theta={deg} deg] {r}", flush=True)
        runs.append(r)

    out_data = {
        "method": "8-D centre B&B with geodesic parallel-transport spin grids (M1=36, M2=108, M3=216, hierarchical domain passing + correlated South-Pole star sub-cell intersection + factored exact midpoint spin refinement M=648), exact endpoint/South-Pole cap bounds, and 4-corner/4-edge quasiconvex CSP propagation",
        "theta_star_deg": THETA_STAR_DEG,
        "minsize_deg": 0.05,
        "eps": EPS,
        "control_98_0": ctrl,
        "runs": runs,
    }
    if args.out:
        os.makedirs(os.path.dirname(args.out) or ".", exist_ok=True)
        with open(args.out, "w") as f:
            json.dump(out_data, f, indent=2)
