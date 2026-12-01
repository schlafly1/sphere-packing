# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""n6_far.py -- standalone N=6 far-region branch-and-bound (FullFarBnBN6 + prune_exact_spin_n6 + parallel solver).
Depends only on spheretri, n5_bnb, n5_stage, n5_far in this directory."""

# ===== from test_far_bnb_n6.py =====
import os, sys
import sys, time, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import spheretri as st
from n5_bnb import geom, rot, max_sin
from n5_stage import Full, EPS
from n5_far import SpinGrid, T120, TWOPI, min_cos_diff

class FarBnBN6:
    """10-D Center Box + SpinGrid AC-3 Branch-and-Bound for N=6."""
    def __init__(self, theta_deg, nd=96, M=32):
        self.theta_deg = theta_deg
        self.theta = math.radians(theta_deg)
        self.F = Full(self.theta)
        self.R, self.r = self.F.R, self.F.r
        self.sinR = math.sin(self.R)
        self.d6_max = math.pi / 2.0 # Tammes N=6 is 90 deg
        self.SG = SpinGrid(self.F, nd=nd, M=M)
        self.pairs_ij = [(i, j) for i in range(5) for j in range(i + 1, 5)]

    def initial_boxes(self):
        """Initial 10-D box for (t1, psi1, t2, psi2, ..., t5, psi5) with symmetry breaking:
        1. Pair (T0, T1) achieves minimum pairwise center distance d_min = t1 in [2r, pi/2], psi1 in [0, pi/3].
        2. T5 is chosen among {T1..T5} to maximize max(d(c0, ck), d(c1, ck)), giving t1 <= t2 <= t3 <= t4 <= t5
           and d(c1, ck) <= t5.
        3. Triangle inequality from South Pole: t1 + t4 + t5 <= 2*pi => t4 <= pi - t1/2.
        """
        r2 = 2 * self.r
        if r2 > self.d6_max + EPS:
            return np.zeros((0, 10)), np.zeros((0, 10))
        lo = np.zeros((1, 10))
        hi = np.zeros((1, 10))
        lo[0, 0::2] = r2
        hi[0, 0] = self.d6_max
        hi[0, 2::2] = math.pi
        lo[0, 1::2] = 0.0
        hi[0, 1] = math.pi / 3.0
        hi[0, 3::2] = TWOPI
        return lo, hi

    def filter_and_tighten(self, lo, hi):
        if not len(lo):
            return lo, hi
        lo = lo.copy()
        hi = hi.copy()

        # 1. Propagate ordering t1 <= t2 <= t3 <= t4 <= t5
        for k in range(4):
            lo[:, 2*(k+1)] = np.maximum(lo[:, 2*(k+1)], lo[:, 2*k])
        for k in range(3, -1, -1):
            hi[:, 2*k] = np.minimum(hi[:, 2*k], hi[:, 2*(k+1)])

        # Triangle inequality from South Pole: t4 <= pi - t1/2
        hi[:, 6] = np.minimum(hi[:, 6], math.pi - 0.5 * lo[:, 0] + EPS)
        for k in range(2, -1, -1):
            hi[:, 2*k] = np.minimum(hi[:, 2*k], hi[:, 2*(k+1)])

        alive = (lo <= hi + 1e-12).all(axis=1)
        if not alive.any():
            return lo[:0], hi[:0]
        lo, hi = lo[alive], hi[alive]
        n = len(lo)

        # 2. Exact 4-corner center-distance feasibility: d(c_i, c_j) >= t1_lo
        cos_t1_lo = np.cos(np.maximum(lo[:, 0], 2 * self.r) - EPS)
        alive = np.ones(n, dtype=bool)
        for i, j in self.pairs_ij:
            ti_lo, ti_hi = lo[:, 2*i], hi[:, 2*i]
            tj_lo, tj_hi = lo[:, 2*j], hi[:, 2*j]
            pi_lo, pi_hi = lo[:, 2*i+1], hi[:, 2*i+1]
            pj_lo, pj_hi = lo[:, 2*j+1], hi[:, 2*j+1]
            c_min = min_cos_diff(pi_lo, pi_hi, pj_lo, pj_hi)
            g00 = np.cos(ti_lo)*np.cos(tj_lo) + np.sin(ti_lo)*np.sin(tj_lo)*c_min
            g01 = np.cos(ti_lo)*np.cos(tj_hi) + np.sin(ti_lo)*np.sin(tj_hi)*c_min
            g10 = np.cos(ti_hi)*np.cos(tj_lo) + np.sin(ti_hi)*np.sin(tj_lo)*c_min
            g11 = np.cos(ti_hi)*np.cos(tj_hi) + np.sin(ti_hi)*np.sin(tj_hi)*c_min
            g_min = np.minimum(np.minimum(g00, g01), np.minimum(g10, g11))
            alive &= (g_min <= cos_t1_lo + 1e-12)
            if not alive.any():
                return lo[:0], hi[:0]

        lo, hi = lo[alive], hi[alive]
        n = len(lo)

        # 3. Geodesic parallel-transport center radii Dc and SpinGrid AC-3 pruning
        t_lo = lo[:, 0::2]; t_hi = hi[:, 0::2]
        p_lo = lo[:, 1::2]; p_hi = hi[:, 1::2]
        t_m = 0.5 * (t_lo + t_hi)
        p_m = 0.5 * (p_lo + p_hi)
        wt = 0.5 * (t_hi - t_lo)
        wp = 0.5 * (p_hi - p_lo)
        c_wp = np.cos(np.minimum(wp, math.pi))
        g_lo = np.cos(t_m) * np.cos(t_lo) + c_wp * np.sin(t_m) * np.sin(t_lo)
        g_hi = np.cos(t_m) * np.cos(t_hi) + c_wp * np.sin(t_m) * np.sin(t_hi)
        g_min = np.minimum(g_lo, g_hi)
        Dc = np.where(g_min >= 0.0, np.arccos(np.clip(g_min, -1.0, 1.0)), np.hypot(wt, max_sin(t_lo, t_hi) * wp))
        Dc_sp = math.pi - t_lo
        use_sp = Dc_sp < Dc
        Dc = np.where(use_sp, Dc_sp, Dc)
        t_m_eff = np.where(use_sp, math.pi - 1e-12, t_m)
        p_m_eff = np.where(use_sp, 0.0, p_m)

        M0 = rot(t_m_eff.ravel(), p_m_eff.ravel(), np.zeros(n * 5)).reshape(n, 5, 3, 3)
        C = M0[:, :, :, 2] # (n, 5, 3)

        dm_pairs = np.empty((n, 10))
        alive = np.ones(n, dtype=bool)
        t1_lo = lo[:, 0]
        for p_idx, (i, j) in enumerate(self.pairs_ij):
            d = np.arccos(np.clip((C[:, i] * C[:, j]).sum(axis=-1), -1.0, 1.0))
            dm_pairs[:, p_idx] = d
            alive &= (d + Dc[:, i] + Dc[:, j] + EPS >= t1_lo)
        if not alive.any():
            return lo[:0], hi[:0]

        lo, hi, t_m_eff, p_m_eff, Dc, M0, dm_pairs = [
            x[alive] for x in (lo, hi, t_m_eff, p_m_eff, Dc, M0, dm_pairs)
        ]
        n = len(lo)

        SG = self.SG
        M = SG.M
        D = Dc + SG.sinR * SG.wphi
        valid = np.ones((n, 5, M), dtype=bool)
        alive = np.ones(n, dtype=bool)
        for i in range(5):
            sub = np.nonzero(alive & (t_m_eff[:, i] < SG.dmax))[0]
            if len(sub):
                tm = t_m_eff[sub, i]
                k = np.clip(np.floor((tm - SG.dmin) / SG.hd).astype(int), 0, SG.nd - 1)
                dd = np.abs(tm - (SG.dmin + (k + 0.5) * SG.hd))
                bm = np.mod(p_m_eff[sub, i], T120)
                b = np.clip(np.floor(bm / SG.hphi).astype(int), 0, M - 1)
                db = np.abs(bm - (b + 0.5) * SG.hphi)
                thresh = (D[sub, i] + dd + SG.sinR * db + EPS)[:, None]
                v_i = valid[sub, i, :] & (SG.P[k, b, :] <= thresh)
                valid[sub, i, :] = v_i
                alive[sub] &= v_i.any(axis=1)
        if not alive.any():
            return lo[:0], hi[:0]

        compat = []
        for p_idx, (i, j) in enumerate(self.pairs_ij):
            sub = np.nonzero(alive & (dm_pairs[:, p_idx] < SG.dmax))[0]
            if not len(sub):
                continue
            G = np.einsum("nki,nkj->nij", M0[sub, i], M0[sub, j])
            b0_rad = np.mod(np.arctan2(G[:, 1, 2], G[:, 0, 2]), T120)
            s0_rad = np.mod(np.arctan2(G[:, 2, 1], -G[:, 2, 0]), T120)
            dms = dm_pairs[sub, p_idx]
            k = np.clip(np.floor((dms - SG.dmin) / SG.hd).astype(int), 0, SG.nd - 1)
            dd = np.abs(dms - (SG.dmin + (k + 0.5) * SG.hd))
            b0 = np.rint(b0_rad / SG.hphi).astype(int)
            db = np.abs(b0_rad - b0 * SG.hphi)
            s0 = np.rint(s0_rad / SG.hphi).astype(int)
            ds = np.abs(s0_rad - s0 * SG.hphi)
            thresh = (D[sub, i] + D[sub, j] + dd + SG.sinR * (db + ds) + EPS)[:, None, None]
            u_idx = (b0[:, None] - 1 - SG.arM[None, :]) % M
            v_idx = (s0[:, None] + SG.arM[None, :]) % M
            C_sub = SG.P[k[:, None, None], u_idx[:, :, None], v_idx[:, None, :]] <= thresh
            C_masked = C_sub & valid[sub, i, :, None] & valid[sub, j, None, :]
            vi = C_masked.any(axis=2)
            vj = C_masked.any(axis=1)
            valid[sub, i, :] = vi
            valid[sub, j, :] = vj
            ok_p = vi.any(axis=1) & vj.any(axis=1)
            alive[sub[~ok_p]] = False
            if not alive.any():
                return lo[:0], hi[:0]
            compat.append((i, j, sub, C_masked))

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
                    return lo[:0], hi[:0]

        return lo[alive], hi[alive]

    def size(self, lo, hi):
        t_lo = lo[:, 0::2]; t_hi = hi[:, 0::2]
        p_lo = lo[:, 1::2]; p_hi = hi[:, 1::2]
        sc = np.empty_like(lo)
        sc[:, 0::2] = t_hi - t_lo
        sc[:, 1::2] = (p_hi - p_lo) * max_sin(t_lo, t_hi)
        return sc

def test_bfs_n6(th_deg, max_depth=16):
    t0 = time.time()
    B = FarBnBN6(th_deg, nd=96, M=32)
    lo, hi = B.initial_boxes()
    counts = []
    for d in range(max_depth):
        lo, hi = B.filter_and_tighten(lo, hi)
        counts.append(len(lo))
        if len(lo) == 0 or len(lo) > 50000:
            break
        sc = B.size(lo, hi)
        k = sc.argmax(axis=1)
        idx = np.arange(len(lo))
        m = 0.5 * (lo[idx, k] + hi[idx, k])
        lo2, hi2 = lo.copy(), hi.copy()
        hi[idx, k] = m
        lo2[idx, k] = m
        lo, hi = np.concatenate([lo, lo2]), np.concatenate([hi, hi2])
    print(f"N=6 theta={th_deg:7.3f} deg: BFS counts (depth 0..{len(counts)-1}) = {counts} ({time.time()-t0:.2f}s)")

class FarBnBN6Tight(FarBnBN6):
    def filter_and_tighten(self, lo, hi):
        if not len(lo):
            return lo, hi
        lo = lo.copy()
        hi = hi.copy()
        # Additional symmetry breaking from n5_far.py:
        # Pick T5 to maximize max(d(c0, ck), d(c1, ck)):
        # And order psi2 <= psi3 <= psi4? Wait: since t1 <= t2 <= t3 <= t4 <= t5 are ALREADY ordered by colatitude t_k,
        # we cannot ALSO sort psi2 <= psi3 unless t2 == t3!
        # WAIT: in n5_far.py, why could we order psi2 <= psi3?
        # Because in n5_far.py, T2 and T3 were NOT ordered by t2 <= t3! Only t1 <= t2, t3 <= t4!
        # Let's check: if we do NOT order t2, t3, t4, we can order psi2 <= psi3 <= psi4, OR if we order t1 <= t2 <= t3 <= t4 <= t5,
        # we can STILL contract azimuth intervals [psi_j_lo, psi_j_hi] against T1 (whose psi1 is in [0, pi/3]) and against each other!
        from n5_far import _root_up, _root_dn
        for _ in range(2):
            for k in range(4):
                lo[:, 2*(k+1)] = np.maximum(lo[:, 2*(k+1)], lo[:, 2*k])
            for k in range(3, -1, -1):
                hi[:, 2*k] = np.minimum(hi[:, 2*k], hi[:, 2*(k+1)])
            hi[:, 6] = np.minimum(hi[:, 6], math.pi - 0.5 * lo[:, 0] + EPS)
            for k in range(2, -1, -1):
                hi[:, 2*k] = np.minimum(hi[:, 2*k], hi[:, 2*(k+1)])
            alive = (lo <= hi + 1e-12).all(axis=1)
            if not alive.any():
                return lo[:0], hi[:0]
            lo, hi = lo[alive], hi[alive]
            n = len(lo)

            # Azimuth clipping! For each pair (i, j), cos(psi_i - psi_j) <= c_ub where
            # c_ub = max_{a,b in {0,1}} (cos(t1_lo) - cos(ti_a)cos(tj_b)) / (sin(ti_a)sin(tj_b))
            cos_t1_lo = np.cos(np.maximum(lo[:, 0], 2 * self.r) - EPS)
            for i, j in self.pairs_ij:
                ti0, ti1 = lo[:, 2*i], hi[:, 2*i]
                tj0, tj1 = lo[:, 2*j], hi[:, 2*j]
                pi0, pi1 = lo[:, 2*i+1], hi[:, 2*i+1]
                pj0, pj1 = lo[:, 2*j+1], hi[:, 2*j+1]
                # 4 corners of (ti, tj)
                sti0, sti1 = np.maximum(np.sin(ti0), 1e-12), np.maximum(np.sin(ti1), 1e-12)
                stj0, stj1 = np.maximum(np.sin(tj0), 1e-12), np.maximum(np.sin(tj1), 1e-12)
                cti0, cti1 = np.cos(ti0), np.cos(ti1)
                ctj0, ctj1 = np.cos(tj0), np.cos(tj1)
                u00 = (cos_t1_lo - cti0*ctj0) / (sti0*stj0)
                u01 = (cos_t1_lo - cti0*ctj1) / (sti0*stj1)
                u10 = (cos_t1_lo - cti1*ctj0) / (sti1*stj0)
                u11 = (cos_t1_lo - cti1*ctj1) / (sti1*stj1)
                c_ub = np.maximum(np.maximum(u00, u01), np.maximum(u10, u11))
                # If c_ub < 1, then |psi_j - psi_i| >= delta = arccos(c_ub) (mod 2*pi)
                # Whenever [pj0, pj1] overlaps the forbidden open interval (pi1 - delta, pi0 + delta) + 2*pi*m:
                mask_ub = (c_ub < 1.0 - 1e-9)
                if mask_ub.any():
                    delta = np.arccos(np.clip(c_ub, -1.0, 1.0))
                    # Check m in (-1, 0, 1) for forbidden arc (f_lo, f_hi) = (pi1 - delta + 2*pi*m, pi0 + delta + 2*pi*m)
                    for m_shift in (-TWOPI, 0.0, TWOPI):
                        f_lo = pi1 - delta + m_shift + EPS
                        f_hi = pi0 + delta + m_shift - EPS
                        valid_arc = mask_ub & (f_lo < f_hi)
                        # If [pj0, pj1] is completely inside (f_lo, f_hi), kill box
                        kill = valid_arc & (pj0 >= f_lo) & (pj1 <= f_hi)
                        if kill.any():
                            hi[kill, 0] = -1.0
                        # Clip left endpoint pj0 if pj0 in (f_lo, f_hi) and pj1 > f_hi
                        clip_l = valid_arc & (pj0 >= f_lo) & (pj0 < f_hi) & (pj1 > f_hi)
                        pj0 = np.where(clip_l, f_hi, pj0)
                        # Clip right endpoint pj1 if pj1 in (f_lo, f_hi) and pj0 < f_lo
                        clip_r = valid_arc & (pj1 > f_lo) & (pj1 <= f_hi) & (pj0 < f_lo)
                        pj1 = np.where(clip_r, f_lo, pj1)
                    lo[:, 2*j+1], hi[:, 2*j+1] = pj0, pj1

        return super().filter_and_tighten(lo, hi)


# ===== from test_far_bnb_n6_star.py =====
import os, sys
import sys, time, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from n5_bnb import geom, rot, max_sin
from n5_stage import Full, EPS
from n5_far import SpinGrid, T120, TWOPI, min_cos_diff, _root_up, _root_dn
pass

# Also compute the canonical 10-D center coordinates of all D3-antiprism packings at theta*(6)
# so we can test excluding the certified collar box [-delta, delta] around the D3 optimum!
def get_d3_canonical_centers():
    t0 = 1.02786333159460372821; phi0 = 0.45425144156607855495; gam0 = 5.36843728638275658644
    def rz(a): return np.array([[math.cos(a), -math.sin(a), 0], [math.sin(a), math.cos(a), 0], [0, 0, 1]])
    def ry(a): return np.array([[math.cos(a), 0, math.sin(a)], [0, 1, 0], [-math.sin(a), 0, math.cos(a)]])
    C2 = rz(gam0/2) @ np.diag([1.0, -1.0, -1.0]) @ rz(-gam0/2)
    R_0 = [rz(2*math.pi*m/3) @ ry(t0) @ rz(phi0) for m in range(3)] + [rz(2*math.pi*m/3) @ C2 @ ry(t0) @ rz(phi0) for m in range(3)]
    # T0 is at R_0[0], so in T0's body frame (where T0 is at North Pole with phi0=0),
    # the relative rotations are Q_k = R_0[0].T @ R_0[k] for k=1..5, plus D3 symmetries of T0 (Rz(2*pi*m/3) and reflection)!
    centers_list = []
    for sym_m in range(3):
        Rz_m = np.array([[math.cos(2*math.pi*sym_m/3), -math.sin(2*math.pi*sym_m/3), 0],
                         [math.sin(2*math.pi*sym_m/3),  math.cos(2*math.pi*sym_m/3), 0],
                         [0, 0, 1]])
        for refl in [1.0, -1.0]:
            Ref = np.diag([1.0, refl, 1.0])
            c_pts = []
            for k in range(1, 6):
                Q = Rz_m @ Ref @ (R_0[0].T @ R_0[k])
                c = Q[:, 2]
                t_k = math.acos(max(-1.0, min(1.0, c[2])))
                p_k = math.atan2(c[1], c[0]) % TWOPI
                c_pts.append((t_k, p_k))
            # Sort by t_k:
            c_pts.sort(key=lambda x: x[0])
            if c_pts[0][1] <= math.pi / 3.0 + 1e-6:
                vec = np.array([val for pt in c_pts for val in pt])
                centers_list.append(vec)
    return centers_list

C_STAR_LIST = get_d3_canonical_centers()

class FarBnBN6Star(FarBnBN6Tight):
    def __init__(self, theta_deg, nd=96, M=32, use_star=True):
        super().__init__(theta_deg, nd=nd, M=M)
        self.use_star = use_star

    def size(self, lo, hi, minsize=math.radians(0.05)):
        sc = super().size(lo, hi)
        # Prioritize branching on 6-D prefix (T1, T2, T3), just like n5_far.py!
        sc[:, 9] = np.where(hi[:, 8] >= math.pi - 1e-9, 0.0, sc[:, 9])
        max_eq = sc[:, :6].max(axis=1)
        mask = max_eq >= minsize
        sc[mask, 6:10] *= 0.25
        return sc

    def _eval_subgrid(self, t_lo, t_hi, p_lo, p_hi, target_rad, kt_max=4, kp_max=8):
        nt = max(1, min(kt_max, int(math.ceil((t_hi - t_lo) / (1.5 * target_rad)))))
        np_ = max(1, min(kp_max, int(math.ceil(0.5 * (p_hi - p_lo) * max(float(max_sin(t_lo, t_hi)), math.sin(math.radians(1.5))) / target_rad))))
        t_edges = np.linspace(t_lo, t_hi, nt + 1)
        p_edges = np.linspace(p_lo, p_hi, np_ + 1)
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
        Dc_q = np.where(g_min >= 0.0, np.arccos(np.clip(g_min, -1.0, 1.0)), np.hypot(wt, max_sin(tt_lo, tt_hi) * wp))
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
        D_q = Dc_q + self.SG.sinR * self.SG.wphi
        return nt, np_, tt_lo, tt_hi, pp_lo, pp_hi, tt_m_eff, pp_m_eff, Dc_q, D_q, M0_q, C_q, rep_mask, sp_rows, use_sp

    def _filter_star_candidates(self, q_ok, tt_lo, tt_hi, pp_lo, pp_hi, tt_m_eff, pp_m_eff, Dc_q, D_q, M0_q, C_q, use_sp,
                                b_idx, lo, hi, Dc, M0, valid, u_acts, is_t5=False):
        SG = self.SG
        M = SG.M
        C123 = M0[b_idx, :3, :, 2]
        Dc123 = Dc[b_idx, :3]
        D123 = Dc123 + SG.sinR * SG.wphi
        t1_lo = lo[b_idx, 0]
        t5_hi = hi[b_idx, 8]
        Q = len(tt_lo)
        dms = np.empty((3, Q))
        for i in range(3):
            d = np.arccos(np.clip(C_q @ C123[i], -1.0, 1.0))
            dms[i] = d
            q_ok &= (d + Dc123[i] + Dc_q + EPS >= t1_lo)
            # Also d(c1, ck) <= t5_hi by choice of T5!
            if i == 0:
                if is_t5:
                    q_ok &= (d - Dc123[0] - Dc_q - EPS <= tt_hi)
                else:
                    q_ok &= (d - Dc123[0] - Dc_q - EPS <= t5_hi)
        if not q_ok.any():
            return None

        q_idx = np.nonzero(q_ok)[0]
        k_tri = 4 if is_t5 else 3
        Vq = np.ones((len(q_idx), M), dtype=bool)
        Vq &= valid[b_idx, k_tri][None, :]

        # Unary check against T0:
        tm_q = tt_m_eff[q_idx]
        sub0 = np.nonzero(tm_q < SG.dmax)[0]
        if len(sub0):
            tm_s = tm_q[sub0]
            k0 = np.clip(np.floor((tm_s - SG.dmin) / SG.hd).astype(int), 0, SG.nd - 1)
            dd0 = np.abs(tm_s - (SG.dmin + (k0 + 0.5) * SG.hd))
            bm0 = np.mod(pp_m_eff[q_idx[sub0]], T120)
            b0 = np.clip(np.floor(bm0 / SG.hphi).astype(int), 0, M - 1)
            db0 = np.abs(bm0 - (b0 + 0.5) * SG.hphi)
            thresh0 = (D_q[q_idx[sub0]] + dd0 + SG.sinR * db0 + EPS)[:, None]
            Vq[sub0] &= (SG.P[k0, b0, :] <= thresh0)
            alive_q = Vq.any(axis=1)
            if not alive_q.any():
                return None
            q_idx = q_idx[alive_q]
            Vq = Vq[alive_q]

        # Binary check against T1, T2, T3:
        C_qi_list = [None, None, None]
        order_i = sorted(range(3), key=lambda ii: len(u_acts[ii]))
        for i in order_i:
            u_act = u_acts[i]
            dm_iq = dms[i, q_idx]
            if (dm_iq >= SG.dmax).all():
                C_qi_list[i] = np.ones((len(q_idx), len(u_act), M), dtype=bool)
                continue
            G_rel = np.einsum("ki,qkj->qij", M0[b_idx, i], M0_q[q_idx])
            b0_rad = np.mod(np.arctan2(G_rel[:, 1, 2], G_rel[:, 0, 2]), T120)
            s0_rad = np.mod(np.arctan2(G_rel[:, 2, 1], -G_rel[:, 2, 0]), T120)
            k = np.clip(np.floor((dm_iq - SG.dmin) / SG.hd).astype(int), 0, SG.nd - 1)
            dd = np.abs(dm_iq - (SG.dmin + (k + 0.5) * SG.hd))
            b0 = np.rint(b0_rad / SG.hphi).astype(int)
            db = np.abs(b0_rad - b0 * SG.hphi)
            s0 = np.rint(s0_rad / SG.hphi).astype(int)
            ds = np.abs(s0_rad - s0 * SG.hphi)
            thresh = (D123[i] + D_q[q_idx] + dd + SG.sinR * (db + ds) + EPS)[:, None, None]
            u_tab = (b0[:, None] - 1 - u_act[None, :]) % M
            v_tab = (s0[:, None] + SG.arM[None, :]) % M
            C_qi = (SG.P[k[:, None, None], u_tab[:, :, None], v_tab[:, None, :]] <= thresh) | (dm_iq >= SG.dmax)[:, None, None]
            C_qi_list[i] = C_qi
            Vq &= C_qi.any(axis=1)
            alive_q = Vq.any(axis=1)
            if not alive_q.any():
                return None
            if not alive_q.all():
                q_idx = q_idx[alive_q]
                Vq = Vq[alive_q]
                for prev_i in order_i:
                    if C_qi_list[prev_i] is not None:
                        C_qi_list[prev_i] = C_qi_list[prev_i][alive_q]
                    if prev_i == i:
                        break

        # Support on T1, T2, T3:
        U_q = [(C_qi_list[i] & Vq[:, None, :]).any(axis=2) for i in range(3)]
        return q_idx, Vq, U_q

    def filter_and_tighten(self, lo, hi):
        lo, hi = super().filter_and_tighten(lo, hi)
        if not len(lo) or not self.use_star:
            return lo, hi

        # Also add 4-edge colatitude root tightening on (t_i, t_j) before the star pruner!
        cos_t1_lo = np.cos(np.maximum(lo[:, 0], 2 * self.r) - EPS)
        for i, j in self.pairs_ij:
            ti0, ti1 = lo[:, 2*i], hi[:, 2*i]
            tj0, tj1 = lo[:, 2*j], hi[:, 2*j]
            c_min = min_cos_diff(lo[:, 2*i+1], hi[:, 2*i+1], lo[:, 2*j+1], hi[:, 2*j+1])
            f00 = cos_t1_lo - (np.cos(ti0)*np.cos(tj0) + c_min*np.sin(ti0)*np.sin(tj0))
            f01 = cos_t1_lo - (np.cos(ti0)*np.cos(tj1) + c_min*np.sin(ti0)*np.sin(tj1))
            f10 = cos_t1_lo - (np.cos(ti1)*np.cos(tj0) + c_min*np.sin(ti1)*np.sin(tj0))
            f11 = cos_t1_lo - (np.cos(ti1)*np.cos(tj1) + c_min*np.sin(ti1)*np.sin(tj1))
            # If top edge of ti (ti0) is infeasible for both tj0 and tj1 (f00 < 0 and f01 < 0), push ti0 up:
            m_ti0 = (f00 < -1e-12) & (f01 < -1e-12) & ((f10 >= -1e-12) | (f11 >= -1e-12))
            if m_ti0.any():
                r0 = np.where(f10 >= -1e-12, _root_up(cos_t1_lo, np.cos(tj0), c_min*np.sin(tj0), ti0), math.pi)
                r1 = np.where(f11 >= -1e-12, _root_up(cos_t1_lo, np.cos(tj1), c_min*np.sin(tj1), ti0), math.pi)
                lo[:, 2*i] = np.where(m_ti0, np.maximum(ti0, np.minimum(r0, r1)), ti0)
            # If bottom edge of tj (tj0) is infeasible for both ti0 and ti1 (f00 < 0 and f10 < 0), push tj0 up:
            m_tj0 = (f00 < -1e-12) & (f10 < -1e-12) & ((f01 >= -1e-12) | (f11 >= -1e-12))
            if m_tj0.any():
                r0 = np.where(f01 >= -1e-12, _root_up(cos_t1_lo, np.cos(ti0), c_min*np.sin(ti0), tj0), math.pi)
                r1 = np.where(f11 >= -1e-12, _root_up(cos_t1_lo, np.cos(ti1), c_min*np.sin(ti1), tj0), math.pi)
                lo[:, 2*j] = np.where(m_tj0, np.maximum(tj0, np.minimum(r0, r1)), tj0)

        # Recompute midpoint frames & SpinGrid domains on surviving boxes, then run 2-triangle (T4, T5) star pruner!
        n = len(lo)
        t_lo = lo[:, 0::2]; t_hi = hi[:, 0::2]
        p_lo = lo[:, 1::2]; p_hi = hi[:, 1::2]
        t_m = 0.5 * (t_lo + t_hi)
        p_m = 0.5 * (p_lo + p_hi)
        wt = 0.5 * (t_hi - t_lo)
        wp = 0.5 * (p_hi - p_lo)
        c_wp = np.cos(np.minimum(wp, math.pi))
        g_lo = np.cos(t_m) * np.cos(t_lo) + c_wp * np.sin(t_m) * np.sin(t_lo)
        g_hi = np.cos(t_m) * np.cos(t_hi) + c_wp * np.sin(t_m) * np.sin(t_hi)
        g_min = np.minimum(g_lo, g_hi)
        Dc = np.where(g_min >= 0.0, np.arccos(np.clip(g_min, -1.0, 1.0)), np.hypot(wt, max_sin(t_lo, t_hi) * wp))
        Dc_sp = math.pi - t_lo
        use_sp = Dc_sp < Dc
        Dc = np.where(use_sp, Dc_sp, Dc)
        t_m_eff = np.where(use_sp, math.pi - 1e-12, t_m)
        p_m_eff = np.where(use_sp, 0.0, p_m)
        M0 = rot(t_m_eff.ravel(), p_m_eff.ravel(), np.zeros(n * 5)).reshape(n, 5, 3, 3)

        # Quick SpinGrid pass to get valid[b_idx, i, :] for i=0..4:
        SG = self.SG
        M = SG.M
        D = Dc + SG.sinR * SG.wphi
        valid = np.ones((n, 5, M), dtype=bool)
        alive = np.ones(n, dtype=bool)
        for i in range(5):
            sub = np.nonzero(alive & (t_m_eff[:, i] < SG.dmax))[0]
            if len(sub):
                tm = t_m_eff[sub, i]
                k = np.clip(np.floor((tm - SG.dmin) / SG.hd).astype(int), 0, SG.nd - 1)
                dd = np.abs(tm - (SG.dmin + (k + 0.5) * SG.hd))
                bm = np.mod(p_m_eff[sub, i], T120)
                b = np.clip(np.floor(bm / SG.hphi).astype(int), 0, M - 1)
                db = np.abs(bm - (b + 0.5) * SG.hphi)
                thresh = (D[sub, i] + dd + SG.sinR * db + EPS)[:, None]
                valid[sub, i, :] &= (SG.P[k, b, :] <= thresh)
                alive[sub] &= valid[sub, i, :].any(axis=1)

        C = M0[:, :, :, 2]
        for i, j in self.pairs_ij:
            d = np.arccos(np.clip((C[:, i] * C[:, j]).sum(axis=-1), -1.0, 1.0))
            sub = np.nonzero(alive & (d < SG.dmax))[0]
            if not len(sub): continue
            G = np.einsum("nki,nkj->nij", M0[sub, i], M0[sub, j])
            b0_rad = np.mod(np.arctan2(G[:, 1, 2], G[:, 0, 2]), T120)
            s0_rad = np.mod(np.arctan2(G[:, 2, 1], -G[:, 2, 0]), T120)
            dms = d[sub]
            k = np.clip(np.floor((dms - SG.dmin) / SG.hd).astype(int), 0, SG.nd - 1)
            dd = np.abs(dms - (SG.dmin + (k + 0.5) * SG.hd))
            b0 = np.rint(b0_rad / SG.hphi).astype(int)
            db = np.abs(b0_rad - b0 * SG.hphi)
            s0 = np.rint(s0_rad / SG.hphi).astype(int)
            ds = np.abs(s0_rad - s0 * SG.hphi)
            thresh = (D[sub, i] + D[sub, j] + dd + SG.sinR * (db + ds) + EPS)[:, None, None]
            u_idx = (b0[:, None] - 1 - SG.arM[None, :]) % M
            v_idx = (s0[:, None] + SG.arM[None, :]) % M
            C_sub = SG.P[k[:, None, None], u_idx[:, :, None], v_idx[:, None, :]] <= thresh
            C_m = C_sub & valid[sub, i, :, None] & valid[sub, j, None, :]
            valid[sub, i, :] = C_m.any(axis=2)
            valid[sub, j, :] = C_m.any(axis=1)
            alive[sub] &= valid[sub, i, :].any(axis=1) & valid[sub, j, :].any(axis=1)

        # Now apply 2-Triangle (T4, T5) Star + Edge Pruner on surviving boxes!
        for b_idx in np.nonzero(alive)[0]:
            dc123_max = float(Dc[b_idx, :3].max())
            if dc123_max > math.radians(18.0) or max(Dc[b_idx, 3], Dc[b_idx, 4]) <= 1.15 * dc123_max:
                continue
            u_acts = [np.nonzero(valid[b_idx, i])[0] for i in range(3)]
            if any(len(u) == 0 for u in u_acts):
                alive[b_idx] = False
                continue
            target_rad = max(0.65 * dc123_max, math.radians(2.0))
            g4 = self._eval_subgrid(lo[b_idx, 6], hi[b_idx, 6], lo[b_idx, 7], hi[b_idx, 7], target_rad)
            g5 = self._eval_subgrid(lo[b_idx, 8], hi[b_idx, 8], lo[b_idx, 9], hi[b_idx, 9], target_rad)
            nt4, np4, t4_lo_g, t4_hi_g, p4_lo_g, p4_hi_g, tm4, pm4, Dc4, D4, M04, C4, rep4, sp4, usp4 = g4
            nt5, np5, t5_lo_g, t5_hi_g, p5_lo_g, p5_hi_g, tm5, pm5, Dc5, D5, M05, C5, rep5, sp5, usp5 = g5
            if nt4 == 1 and np4 == 1 and nt5 == 1 and np5 == 1:
                continue

            res4 = self._filter_star_candidates(rep4.copy(), t4_lo_g, t4_hi_g, p4_lo_g, p4_hi_g, tm4, pm4, Dc4, D4, M04, C4, usp4,
                                                b_idx, lo, hi, Dc, M0, valid, u_acts, is_t5=False)
            if res4 is None:
                alive[b_idx] = False
                continue
            res5 = self._filter_star_candidates(rep5.copy(), t5_lo_g, t5_hi_g, p5_lo_g, p5_hi_g, tm5, pm5, Dc5, D5, M05, C5, usp5,
                                                b_idx, lo, hi, Dc, M0, valid, u_acts, is_t5=True)
            if res5 is None:
                alive[b_idx] = False
                continue

            q4_idx, V4_q, U4_q = res4
            q5_idx, V5_q, U5_q = res5

            # Pairwise Edge Pruning between S4 (q4_idx) and S5 (q5_idx)!
            # 1) Colatitude ordering t4 <= t5: t4_lo_g[q4] <= t5_hi_g[q5]
            # 2) Center distance: d(C4[q4], C5[q5]) + Dc4[q4] + Dc5[q5] >= t1_lo
            # 3) Common spin support on T1, T2, T3: for each i in 0..2, (U4_q[i][a] & U5_q[i][b]).any()
            t1_lo = lo[b_idx, 0]
            d45 = np.arccos(np.clip(C4[q4_idx] @ C5[q5_idx].T, -1.0, 1.0))
            E45 = (t4_lo_g[q4_idx, None] <= t5_hi_g[None, q5_idx] + EPS) & (d45 + Dc4[q4_idx, None] + Dc5[None, q5_idx] + EPS >= t1_lo)
            for i in range(3):
                # (len(q4), len(u_i)) @ (len(u_i), len(q5)) > 0
                E45 &= (U4_q[i].astype(np.int16) @ U5_q[i].T.astype(np.int16)) > 0
            if not E45.any():
                alive[b_idx] = False
                continue

            # Also check SpinGrid compatibility on pairs (q4, q5) where E45 is True and d45 < SG.dmax!
            pairs_a, pairs_b = np.nonzero(E45 & (d45 < SG.dmax))
            if len(pairs_a):
                qa = q4_idx[pairs_a]
                qb = q5_idx[pairs_b]
                G_45 = np.einsum("pki,pkj->pij", M04[qa], M05[qb])
                b0_rad = np.mod(np.arctan2(G_45[:, 1, 2], G_45[:, 0, 2]), T120)
                s0_rad = np.mod(np.arctan2(G_45[:, 2, 1], -G_45[:, 2, 0]), T120)
                dms = d45[pairs_a, pairs_b]
                k = np.clip(np.floor((dms - SG.dmin) / SG.hd).astype(int), 0, SG.nd - 1)
                dd = np.abs(dms - (SG.dmin + (k + 0.5) * SG.hd))
                b0 = np.rint(b0_rad / SG.hphi).astype(int)
                db = np.abs(b0_rad - b0 * SG.hphi)
                s0 = np.rint(s0_rad / SG.hphi).astype(int)
                ds = np.abs(s0_rad - s0 * SG.hphi)
                thresh = (D4[qa] + D5[qb] + dd + SG.sinR * (db + ds) + EPS)[:, None, None]
                u_tab = (b0[:, None] - 1 - SG.arM[None, :]) % M
                v_tab = (s0[:, None] + SG.arM[None, :]) % M
                C_45 = SG.P[k[:, None, None], u_tab[:, :, None], v_tab[:, None, :]] <= thresh
                ok_pair = (C_45 & V4_q[pairs_a, :, None] & V5_q[pairs_b, None, :]).any(axis=(1, 2))
                E45[pairs_a[~ok_pair], pairs_b[~ok_pair]] = False
                if not E45.any():
                    alive[b_idx] = False
                    continue

            surv4 = E45.any(axis=1)
            surv5 = E45.any(axis=0)
            q4_s = q4_idx[surv4]
            q5_s = q5_idx[surv5]
            # Expand South Pole collapsed rows back to full psi range:
            s4_mask = np.zeros(len(t4_lo_g), dtype=bool)
            s4_mask[q4_s] = True
            for r in sp4:
                if s4_mask[r * np4]:
                    s4_mask[r * np4 : (r + 1) * np4] = True
            s5_mask = np.zeros(len(t5_lo_g), dtype=bool)
            s5_mask[q5_s] = True
            for r in sp5:
                if s5_mask[r * np5]:
                    s5_mask[r * np5 : (r + 1) * np5] = True

            # Shrink bounding boxes of T4 and T5!
            lo[b_idx, 6] = max(lo[b_idx, 6], float(t4_lo_g[s4_mask].min()))
            hi[b_idx, 6] = min(hi[b_idx, 6], float(t4_hi_g[s4_mask].max()))
            lo[b_idx, 7] = max(lo[b_idx, 7], float(p4_lo_g[s4_mask].min()))
            hi[b_idx, 7] = min(hi[b_idx, 7], float(p4_hi_g[s4_mask].max()))
            lo[b_idx, 8] = max(lo[b_idx, 8], float(t5_lo_g[s5_mask].min()))
            hi[b_idx, 8] = min(hi[b_idx, 8], float(t5_hi_g[s5_mask].max()))
            lo[b_idx, 9] = max(lo[b_idx, 9], float(p5_lo_g[s5_mask].min()))
            hi[b_idx, 9] = min(hi[b_idx, 9], float(p5_hi_g[s5_mask].max()))

        return lo[alive], hi[alive]

def run_comparison(th_deg, max_depth=18, collar_deg=3.0):
    collar_rad = math.radians(collar_deg)
    for name, use_star in [("Baseline (10-D Tight)", False), ("2-Tri (T4,T5) Star Pruner", True)]:
        t0 = time.time()
        B = FarBnBN6Star(th_deg, nd=96, M=32, use_star=use_star)
        lo, hi = B.initial_boxes()
        counts = []
        for d in range(max_depth):
            lo, hi = B.filter_and_tighten(lo, hi)
            # Exclude boxes strictly inside the certified collar box [-delta, delta] around D3 optimum:
            if len(lo) and collar_rad > 0:
                in_col = np.zeros(len(lo), dtype=bool)
                for c_vec in C_STAR_LIST:
                    # Check if box is within collar_rad of c_vec:
                    in_col |= (np.maximum(np.abs(lo - c_vec), np.abs(hi - c_vec)).max(axis=1) <= collar_rad)
                lo, hi = lo[~in_col], hi[~in_col]
            counts.append(len(lo))
            if len(lo) == 0 or len(lo) > 15000:
                break
            sc = B.size(lo, hi) if use_star else super(FarBnBN6Star, B).size(lo, hi)
            k = sc.argmax(axis=1)
            idx = np.arange(len(lo))
            m = 0.5 * (lo[idx, k] + hi[idx, k])
            lo2, hi2 = lo.copy(), hi.copy()
            hi[idx, k] = m
            lo2[idx, k] = m
            lo, hi = np.concatenate([lo, lo2]), np.concatenate([hi, hi2])
        print(f"  theta={th_deg:9.5f} deg | {name:25s} | depth {len(counts)-1:2d} | counts={counts} ({time.time()-t0:.2f}s)", flush=True)


# ===== from test_exact_spin_n6.py =====
import os, sys
import sys, time, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from n5_bnb import geom, rot, max_sin
from n5_stage import Full, EPS
from n5_far import T120, TWOPI, penetration, _maxmin_fast

def prune_exact_spin_n6(F, sinR, pairs_ij, t_m, psi_m, Dc, M0, dm_pairs, valid_g3, G3=None):
    """Two-stage factored exact midpoint spin refinement (M=216 -> M=648) for 5 triangles (T1..T5)
    with zero table-rounding slack (hd=0, db=0, ds=0)."""
    n = len(t_m)
    alive = np.ones(n, dtype=bool)
    valid = valid_g3.copy()
    V0 = F.V0
    B0 = np.roll(V0, -1, axis=0)
    U0 = B0 - (V0 * B0).sum(-1, keepdims=True) * V0
    U0 /= np.linalg.norm(U0, axis=-1, keepdims=True)
    pair_cache = {}
    for K in (1, 3):
        if K > 1:
            run_mask = alive & (Dc[:, :3].max(axis=1) < math.radians(1.0))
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
        for b_idx in np.nonzero(run_mask)[0]:
            for i in range(5):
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
                if K == 3 and (b_idx, p_idx) in pair_cache:
                    u_m216, v_m216, C_p216 = pair_cache[(b_idx, p_idx)]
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
                if K == 1:
                    u_mp = np.full(M, -1, dtype=np.int32)
                    u_mp[u_idx] = np.arange(len(u_idx), dtype=np.int32)
                    v_mp = np.full(M, -1, dtype=np.int32)
                    v_mp[v_idx] = np.arange(len(v_idx), dtype=np.int32)
                    pair_cache[(b_idx, p_idx)] = (u_mp, v_mp, C_m)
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
            # Also enforce path-consistency (triangles in the spin compatibility graph)!
            cmap = {}
            for i, j, u_idx, v_idx, C_sub in compat:
                vi = valid[b_idx, i, u_idx]
                vj = valid[b_idx, j, v_idx]
                if vi.any() and vj.any():
                    cmap[(i, j)] = C_sub[np.ix_(vi, vj)]
            # Check all 10 triples (i, j, k) in {0..4}:
            tri_ok = True
            for i in range(5):
                for j in range(i + 1, 5):
                    if (i, j) not in cmap: continue
                    for k in range(j + 1, 5):
                        if (i, k) in cmap and (j, k) in cmap:
                            Cij, Cik, Cjk = cmap[(i, j)], cmap[(i, k)], cmap[(j, k)]
                            # Filter Cij by whether there exists k compatible with both i and j:
                            Cij &= (Cik.astype(np.int16) @ Cjk.T.astype(np.int16)) > 0
                            if not Cij.any():
                                tri_ok = False
                                break
                    if not tri_ok: break
                if not tri_ok: break
            if not tri_ok:
                alive[b_idx] = False
    return alive, valid


# ===== from run_n6_full_benchmark.py =====
import os, sys
import sys, os, time, math, json
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from n5_bnb import geom, rot, max_sin
from n5_stage import Full, EPS
from n5_far import SpinGrid, T120, TWOPI, min_cos_diff, _root_up, _root_dn
pass

C_STAR_ARR = np.array(C_STAR_LIST) # (K, 10) canonical D3-antiprism center vectors

class FastSpinGridN6(SpinGrid):
    """SpinGrid with fast vectorized 5-triangle AC-3 domain propagation."""
    def prune_5tri(self, t_m, psi_m, Dc, M0, dm_pairs, pairs_ij, init_valid=None):
        n = len(t_m)
        M = self.M
        D = Dc + self.sinR * self.wphi
        valid = init_valid.copy() if init_valid is not None else np.ones((n, 5, M), dtype=bool)
        alive = np.ones(n, dtype=bool)
        for i in range(5):
            sub = np.nonzero(alive & (t_m[:, i] < self.dmax))[0]
            if len(sub):
                tm = t_m[sub, i]
                k = np.clip(np.floor((tm - self.dmin) / self.hd).astype(int), 0, self.nd - 1)
                dd = np.abs(tm - (self.dmin + (k + 0.5) * self.hd))
                bm = np.mod(psi_m[sub, i], T120)
                b = np.clip(np.floor(bm / self.hphi).astype(int), 0, M - 1)
                db = np.abs(bm - (b + 0.5) * self.hphi)
                thresh = (D[sub, i] + dd + self.sinR * db + EPS)[:, None]
                v_i = valid[sub, i, :] & (self.P[k, b, :] <= thresh)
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
            u_idx = (b0[:, None] - 1 - self.arM[None, :]) % M
            v_idx = (s0[:, None] + self.arM[None, :]) % M
            C_sub = self.P[k[:, None, None], u_idx[:, :, None], v_idx[:, None, :]] <= thresh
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
        return alive, valid


class FullFarBnBN6:
    def __init__(self, theta_deg, g2_thresh_deg=7.5, g3_thresh_deg=2.25, use_g3=True):
        self.theta_deg = theta_deg
        self.theta = math.radians(theta_deg)
        self.F = Full(self.theta)
        self.R, self.r = self.F.R, self.F.r
        self.sinR = math.sin(self.R)
        self.d6_max = math.pi / 2.0
        self.g2_thresh = math.radians(g2_thresh_deg)
        self.g3_thresh = math.radians(g3_thresh_deg) if use_g3 else 0.0
        self.pairs_ij = [(i, j) for i in range(5) for j in range(i + 1, 5)]
        self.G1 = FastSpinGridN6(self.F, nd=120, M=36, dmin_mult=1.3)
        self.G2 = FastSpinGridN6(self.F, nd=200, M=108, dmin_mult=1.3)
        self.G3 = FastSpinGridN6(self.F, nd=300, M=216, dmin_mult=1.3) if use_g3 else None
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

    def initial_boxes(self):
        r2 = 2 * self.r
        lo = np.zeros((1, 10))
        hi = np.zeros((1, 10))
        lo[0, 0::2] = r2
        hi[0, 0] = self.d6_max
        hi[0, 2:8:2] = math.pi - self.r
        hi[0, 8] = math.pi
        lo[0, 1::2] = 0.0
        hi[0, 1] = math.pi / 3.0
        hi[0, 3::2] = TWOPI
        return lo, hi

    def size(self, lo, hi, minsize=math.radians(0.05)):
        w = hi - lo
        sc = np.empty_like(w)
        sc[:, 0::2] = w[:, 0::2]
        sc[:, 1::2] = w[:, 1::2] * max_sin(lo[:, 0::2], hi[:, 0::2])
        sc[:, 9] = np.where(hi[:, 8] >= math.pi - 1e-9, 0.0, sc[:, 9])
        max_eq = sc[:, :6].max(axis=1)
        mask = max_eq >= minsize
        sc[mask, 6:10] *= 0.25
        return sc

    def _eval_subgrid(self, SG, t_lo, t_hi, p_lo, p_hi, target_rad, kt_max=4, kp_max=10):
        nt = max(1, min(kt_max, int(math.ceil((t_hi - t_lo) / (1.5 * target_rad)))))
        np_ = max(1, min(kp_max, int(math.ceil(0.5 * (p_hi - p_lo) * max(float(max_sin(t_lo, t_hi)), math.sin(math.radians(1.5))) / target_rad))))
        t_edges = np.linspace(t_lo, t_hi, nt + 1)
        p_edges = np.linspace(p_lo, p_hi, np_ + 1)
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
        Dc_q = np.where(g_min >= 0.0, np.arccos(np.clip(g_min, -1.0, 1.0)), np.hypot(wt, max_sin(tt_lo, tt_hi) * wp))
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
        D_q = Dc_q + SG.sinR * SG.wphi
        return nt, np_, tt_lo, tt_hi, pp_lo, pp_hi, tt_m_eff, pp_m_eff, Dc_q, D_q, M0_q, C_q, rep_mask, sp_rows, use_sp

    def _filter_star_candidates(self, SG, q_ok, tt_lo, tt_hi, pp_lo, pp_hi, tt_m_eff, pp_m_eff, Dc_q, D_q, M0_q, C_q,
                                b_idx, lo, hi, Dc, M0, valid, u_acts, is_t5=False):
        M = SG.M
        C123 = M0[b_idx, :3, :, 2]
        Dc123 = Dc[b_idx, :3]
        D123 = Dc123 + SG.sinR * SG.wphi
        t1_lo = lo[b_idx, 0]
        t5_hi = hi[b_idx, 8]
        Q = len(tt_lo)
        dms = np.empty((3, Q))
        for i in range(3):
            d = np.arccos(np.clip(C_q @ C123[i], -1.0, 1.0))
            dms[i] = d
            q_ok &= (d + Dc123[i] + Dc_q + EPS >= t1_lo)
            if i == 0:
                q_ok &= (d - Dc123[0] - Dc_q - EPS <= (tt_hi if is_t5 else t5_hi))
        if not q_ok.any():
            return None

        q_idx = np.nonzero(q_ok)[0]
        k_tri = 4 if is_t5 else 3
        Vq = np.repeat(valid[b_idx, k_tri][None, :], len(q_idx), axis=0)

        tm_q = tt_m_eff[q_idx]
        sub0 = np.nonzero(tm_q < SG.dmax)[0]
        if len(sub0):
            tm_s = tm_q[sub0]
            k0 = np.clip(np.floor((tm_s - SG.dmin) / SG.hd).astype(int), 0, SG.nd - 1)
            dd0 = np.abs(tm_s - (SG.dmin + (k0 + 0.5) * SG.hd))
            bm0 = np.mod(pp_m_eff[q_idx[sub0]], T120)
            b0 = np.clip(np.floor(bm0 / SG.hphi).astype(int), 0, M - 1)
            db0 = np.abs(bm0 - (b0 + 0.5) * SG.hphi)
            thresh0 = (D_q[q_idx[sub0]] + dd0 + SG.sinR * db0 + EPS)[:, None]
            Vq[sub0] &= (SG.P[k0, b0, :] <= thresh0)
            alive_q = Vq.any(axis=1)
            if not alive_q.any():
                return None
            q_idx = q_idx[alive_q]
            Vq = Vq[alive_q]

        C_qi_list = [None, None, None]
        order_i = sorted(range(3), key=lambda ii: len(u_acts[ii]))
        for i in order_i:
            u_act = u_acts[i]
            dm_iq = dms[i, q_idx]
            if (dm_iq >= SG.dmax).all():
                C_qi_list[i] = np.ones((len(q_idx), len(u_act), M), dtype=bool)
                continue
            G_rel = np.einsum("ki,qkj->qij", M0[b_idx, i], M0_q[q_idx])
            b0_rad = np.mod(np.arctan2(G_rel[:, 1, 2], G_rel[:, 0, 2]), T120)
            s0_rad = np.mod(np.arctan2(G_rel[:, 2, 1], -G_rel[:, 2, 0]), T120)
            k = np.clip(np.floor((dm_iq - SG.dmin) / SG.hd).astype(int), 0, SG.nd - 1)
            dd = np.abs(dm_iq - (SG.dmin + (k + 0.5) * SG.hd))
            b0 = np.rint(b0_rad / SG.hphi).astype(int)
            db = np.abs(b0_rad - b0 * SG.hphi)
            s0 = np.rint(s0_rad / SG.hphi).astype(int)
            ds = np.abs(s0_rad - s0 * SG.hphi)
            thresh = (D123[i] + D_q[q_idx] + dd + SG.sinR * (db + ds) + EPS)[:, None, None]
            u_tab = (b0[:, None] - 1 - u_act[None, :]) % M
            v_tab = (s0[:, None] + SG.arM[None, :]) % M
            C_qi = (SG.P[k[:, None, None], u_tab[:, :, None], v_tab[:, None, :]] <= thresh) | (dm_iq >= SG.dmax)[:, None, None]
            C_qi_list[i] = C_qi
            Vq &= C_qi.any(axis=1)
            alive_q = Vq.any(axis=1)
            if not alive_q.any():
                return None
            if not alive_q.all():
                q_idx = q_idx[alive_q]
                Vq = Vq[alive_q]
                for prev_i in order_i:
                    if C_qi_list[prev_i] is not None:
                        C_qi_list[prev_i] = C_qi_list[prev_i][alive_q]
                    if prev_i == i:
                        break

        U_q = [(C_qi_list[i] & Vq[:, None, :]).any(axis=2) for i in range(3)]
        return q_idx, Vq, U_q

    def _run_star_t4_t5(self, SG, alive, valid, lo, hi, Dc, M0, t_m=None, psi_m=None, dm_pairs=None):
        M = SG.M
        for b_idx in np.nonzero(alive)[0]:
            dc123_max = float(Dc[b_idx, :3].max())
            fine_g3 = (M >= 216 and dc123_max < math.radians(3.5))
            if dc123_max > math.radians(16.0):
                continue
            if not (M >= 216 and dc123_max < math.radians(6.0)) and max(Dc[b_idx, 3], Dc[b_idx, 4]) <= 1.05 * dc123_max:
                continue
            u_acts = [np.nonzero(valid[b_idx, i])[0] for i in range(3)]
            if any(len(u) == 0 for u in u_acts):
                alive[b_idx] = False
                continue
            kt_eff = 6 if fine_g3 else 4
            kp_eff = 20 if fine_g3 else 12
            target_rad = max((0.25 if fine_g3 else 0.55) * dc123_max, math.radians(0.05 if fine_g3 else 0.45))
            g4 = self._eval_subgrid(SG, lo[b_idx, 6], hi[b_idx, 6], lo[b_idx, 7], hi[b_idx, 7], target_rad, kt_max=kt_eff, kp_max=kp_eff)
            g5 = self._eval_subgrid(SG, lo[b_idx, 8], hi[b_idx, 8], lo[b_idx, 9], hi[b_idx, 9], target_rad, kt_max=kt_eff, kp_max=kp_eff)
            nt4, np4, t4_lo_g, t4_hi_g, p4_lo_g, p4_hi_g, tm4, pm4, Dc4, D4, M04, C4, rep4, sp4, usp4 = g4
            nt5, np5, t5_lo_g, t5_hi_g, p5_lo_g, p5_hi_g, tm5, pm5, Dc5, D5, M05, C5, rep5, sp5, usp5 = g5
            if nt4 == 1 and np4 == 1 and nt5 == 1 and np5 == 1 and not (M >= 216 and dc123_max < math.radians(6.0)):
                continue

            res4 = self._filter_star_candidates(SG, rep4.copy(), t4_lo_g, t4_hi_g, p4_lo_g, p4_hi_g, tm4, pm4, Dc4, D4, M04, C4,
                                                b_idx, lo, hi, Dc, M0, valid, u_acts, is_t5=False)
            if res4 is None:
                alive[b_idx] = False
                continue
            res5 = self._filter_star_candidates(SG, rep5.copy(), t5_lo_g, t5_hi_g, p5_lo_g, p5_hi_g, tm5, pm5, Dc5, D5, M05, C5,
                                                b_idx, lo, hi, Dc, M0, valid, u_acts, is_t5=True)
            if res5 is None:
                alive[b_idx] = False
                continue

            q4_idx, V4_q, U4_q = res4
            q5_idx, V5_q, U5_q = res5

            t1_lo = lo[b_idx, 0]
            d45 = np.arccos(np.clip(C4[q4_idx] @ C5[q5_idx].T, -1.0, 1.0))
            E45 = (t4_lo_g[q4_idx, None] <= t5_hi_g[None, q5_idx] + EPS) & (d45 + Dc4[q4_idx, None] + Dc5[None, q5_idx] + EPS >= t1_lo)
            for i in range(3):
                E45 &= (U4_q[i].astype(np.int16) @ U5_q[i].T.astype(np.int16)) > 0
            if not E45.any():
                alive[b_idx] = False
                continue

            pairs_a, pairs_b = np.nonzero(E45 & (d45 < SG.dmax))
            if len(pairs_a):
                qa = q4_idx[pairs_a]
                qb = q5_idx[pairs_b]
                G_45 = np.einsum("pki,pkj->pij", M04[qa], M05[qb])
                b0_rad = np.mod(np.arctan2(G_45[:, 1, 2], G_45[:, 0, 2]), T120)
                s0_rad = np.mod(np.arctan2(G_45[:, 2, 1], -G_45[:, 2, 0]), T120)
                dms = d45[pairs_a, pairs_b]
                k = np.clip(np.floor((dms - SG.dmin) / SG.hd).astype(int), 0, SG.nd - 1)
                dd = np.abs(dms - (SG.dmin + (k + 0.5) * SG.hd))
                b0 = np.rint(b0_rad / SG.hphi).astype(int)
                db = np.abs(b0_rad - b0 * SG.hphi)
                s0 = np.rint(s0_rad / SG.hphi).astype(int)
                ds = np.abs(s0_rad - s0 * SG.hphi)
                thresh = (D4[qa] + D5[qb] + dd + SG.sinR * (db + ds) + EPS)[:, None, None]
                u_tab = (b0[:, None] - 1 - SG.arM[None, :]) % M
                v_tab = (s0[:, None] + SG.arM[None, :]) % M
                C_45 = SG.P[k[:, None, None], u_tab[:, :, None], v_tab[:, None, :]] <= thresh
                ok_pair = (C_45 & V4_q[pairs_a, :, None] & V5_q[pairs_b, None, :]).any(axis=(1, 2))
                E45[pairs_a[~ok_pair], pairs_b[~ok_pair]] = False
                if not E45.any():
                    alive[b_idx] = False
                    continue

            surv4 = E45.any(axis=1)
            surv5 = E45.any(axis=0)
            q4_s = q4_idx[surv4]
            q5_s = q5_idx[surv5]
            s4_mask = np.zeros(len(t4_lo_g), dtype=bool)
            s4_mask[q4_s] = True
            for r in sp4:
                if s4_mask[r * np4]:
                    s4_mask[r * np4 : (r + 1) * np4] = True
            s5_mask = np.zeros(len(t5_lo_g), dtype=bool)
            s5_mask[q5_s] = True
            for r in sp5:
                if s5_mask[r * np5]:
                    s5_mask[r * np5 : (r + 1) * np5] = True

            new_t4_lo, new_t4_hi = max(lo[b_idx, 6], float(t4_lo_g[s4_mask].min())), min(hi[b_idx, 6], float(t4_hi_g[s4_mask].max()))
            new_p4_lo, new_p4_hi = max(lo[b_idx, 7], float(p4_lo_g[s4_mask].min())), min(hi[b_idx, 7], float(p4_hi_g[s4_mask].max()))
            new_t5_lo, new_t5_hi = max(lo[b_idx, 8], float(t5_lo_g[s5_mask].min())), min(hi[b_idx, 8], float(t5_hi_g[s5_mask].max()))
            new_p5_lo, new_p5_hi = max(lo[b_idx, 9], float(p5_lo_g[s5_mask].min())), min(hi[b_idx, 9], float(p5_hi_g[s5_mask].max()))
            lo[b_idx, 6], hi[b_idx, 6] = new_t4_lo, new_t4_hi
            lo[b_idx, 7], hi[b_idx, 7] = new_p4_lo, new_p4_hi
            lo[b_idx, 8], hi[b_idx, 8] = new_t5_lo, new_t5_hi
            lo[b_idx, 9], hi[b_idx, 9] = new_p5_lo, new_p5_hi
            valid[b_idx, 3] = V4_q[surv4].any(axis=0)
            valid[b_idx, 4] = V5_q[surv5].any(axis=0)
            for i in range(3):
                u_keep = (U4_q[i][surv4].T @ (E45[surv4][:, surv5].astype(np.int16) @ U5_q[i][surv5].astype(np.int16))).diagonal() > 0
                valid[b_idx, i, u_acts[i]] = u_keep
            if not valid[b_idx].any(axis=1).all():
                alive[b_idx] = False
                continue
            if t_m is not None and psi_m is not None and dm_pairs is not None:
                for idx_t, t_lo_n, t_hi_n, p_lo_n, p_hi_n in ((3, new_t4_lo, new_t4_hi, new_p4_lo, new_p4_hi),
                                                              (4, new_t5_lo, new_t5_hi, new_p5_lo, new_p5_hi)):
                    tm_n = 0.5 * (t_lo_n + t_hi_n)
                    pm_n = 0.5 * (p_lo_n + p_hi_n)
                    wt_n = 0.5 * (t_hi_n - t_lo_n)
                    wp_n = 0.5 * (p_hi_n - p_lo_n)
                    c_wp_n = math.cos(min(wp_n, math.pi))
                    glo_n = math.cos(tm_n) * math.cos(t_lo_n) + c_wp_n * math.sin(tm_n) * math.sin(t_lo_n)
                    ghi_n = math.cos(tm_n) * math.cos(t_hi_n) + c_wp_n * math.sin(tm_n) * math.sin(t_hi_n)
                    gmin_n = min(glo_n, ghi_n)
                    dc_mid_n = math.acos(max(-1.0, min(1.0, gmin_n))) if gmin_n >= 0.0 else math.hypot(wt_n, float(max_sin(t_lo_n, t_hi_n)) * wp_n)
                    dc_sp_n = math.pi - t_lo_n
                    if dc_sp_n < dc_mid_n:
                        Dc[b_idx, idx_t] = dc_sp_n
                        t_m[b_idx, idx_t] = math.pi - 1e-12
                        psi_m[b_idx, idx_t] = 0.0
                    else:
                        Dc[b_idx, idx_t] = dc_mid_n
                        t_m[b_idx, idx_t] = tm_n
                        psi_m[b_idx, idx_t] = pm_n
                    M0[b_idx, idx_t] = rot(np.array([t_m[b_idx, idx_t]]), np.array([psi_m[b_idx, idx_t]]), np.zeros(1))[0]
                for p_idx, (ii, jj) in enumerate(self.pairs_ij):
                    if jj >= 3:
                        dm_pairs[b_idx, p_idx] = math.acos(max(-1.0, min(1.0, float((M0[b_idx, ii, :, 2] * M0[b_idx, jj, :, 2]).sum()))))

    def filter_and_tighten(self, lo, hi):
        if not len(lo):
            return lo, hi
        lo = lo.copy()
        hi = hi.copy()

        # 1. Exact quasiconvex CSP interval contractions (2 passes, just like n5_far.py):
        for _ in range(2):
            for k in range(4):
                lo[:, 2*(k+1)] = np.maximum(lo[:, 2*(k+1)], lo[:, 2*k])
            for k in range(3, -1, -1):
                hi[:, 2*k] = np.minimum(hi[:, 2*k], hi[:, 2*(k+1)])

            t1_lo = lo[:, 0]
            for k in range(4):
                hi[:, 2*k] = np.minimum(hi[:, 2*k], math.pi - 0.5 * t1_lo + EPS)
            for i, j in self.pairs_ij:
                hi[:, 2 * i] = np.minimum(hi[:, 2 * i], TWOPI - t1_lo - lo[:, 2 * j] + EPS)
                hi[:, 2 * j] = np.minimum(hi[:, 2 * j], TWOPI - t1_lo - lo[:, 2 * i] + EPS)
                hi[:, 0]     = np.minimum(hi[:, 0],     TWOPI - lo[:, 2 * i] - lo[:, 2 * j] + EPS)

            # Unary forbidden azimuth arcs against T0:
            for i in range(5):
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
                return lo[:0], hi[:0]
            cos_t1 = np.cos(np.clip(lo[:, 0], 0.0, 0.5 * math.pi))
            for i, j in self.pairs_ij:
                ti_lo, ti_hi = lo[:, 2 * i], hi[:, 2 * i]
                tj_lo, tj_hi = lo[:, 2 * j], hi[:, 2 * j]
                ci_lo, ci_hi = np.cos(ti_lo), np.cos(ti_hi)
                si_lo, si_hi = np.sin(ti_lo), np.sin(ti_hi)
                cj_lo, cj_hi = np.cos(tj_lo), np.cos(tj_hi)
                sj_lo, sj_hi = np.sin(tj_lo), np.sin(tj_hi)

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

        for k in range(4):
            lo[:, 2*(k+1)] = np.maximum(lo[:, 2*(k+1)], lo[:, 2*k])
        for k in range(3, -1, -1):
            hi[:, 2*k] = np.minimum(hi[:, 2*k], hi[:, 2*(k+1)])

        ok = (lo <= hi).all(axis=1)
        lo, hi = lo[ok], hi[ok]
        if not len(lo):
            return lo, hi

        # 2. Geodesic parallel-transport center radii Dc & midpoint distance tightening:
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
        Dc_mid = np.where(g_min >= 0.0, np.arccos(np.clip(g_min, -1.0, 1.0)), np.hypot(wt, Sc * wpsi))
        Dc_sp = math.pi - t_lo
        use_sp = Dc_sp < Dc_mid
        Dc = np.where(use_sp, Dc_sp, Dc_mid)
        t_m = np.where(use_sp, math.pi - 1e-12, t_m)
        psi_m = np.where(use_sp, 0.0, psi_m)
        M0 = rot(t_m.ravel(), psi_m.ravel(), np.zeros(len(lo) * 5)).reshape(len(lo), 5, 3, 3)
        C = M0[:, :, :, 2]

        dm_pairs = np.empty((len(lo), 10))
        t1_ub = hi[:, 0].copy()
        t5_lb = lo[:, 8].copy()
        for p_idx, (i, j) in enumerate(self.pairs_ij):
            d = np.arccos(np.clip((C[:, i] * C[:, j]).sum(-1), -1.0, 1.0))
            dm_pairs[:, p_idx] = d
            t1_ub = np.minimum(t1_ub, d + Dc[:, i] + Dc[:, j] + EPS)
            if i == 0:
                t5_lb = np.maximum(t5_lb, d - Dc[:, 0] - Dc[:, j] - EPS)
        lo[:, 8] = t5_lb
        ok = (lo[:, 0] <= t1_ub) & (lo[:, 8] <= hi[:, 8])
        if not ok.all():
            lo, hi, t_m, psi_m, Dc, M0, dm_pairs, t1_ub = (
                x[ok] for x in (lo, hi, t_m, psi_m, Dc, M0, dm_pairs, t1_ub)
            )
        if not len(lo):
            return lo, hi

        # 3. Hierarchical SpinGrid G1(M=36) -> G2(M=108) + 2-Triangle (T4, T5) Star Pruner:
        alive, valid1 = self.G1.prune_5tri(t_m, psi_m, Dc, M0, dm_pairs, self.pairs_ij)
        if not alive.all():
            lo, hi, t_m, psi_m, Dc, M0, dm_pairs, t1_ub, valid1 = (
                x[alive] for x in (lo, hi, t_m, psi_m, Dc, M0, dm_pairs, t1_ub, valid1)
            )
        if not len(lo):
            return lo, hi

        max_dc123 = Dc[:, :3].max(axis=1)
        small_dc = np.nonzero(max_dc123 < self.g2_thresh)[0]
        big_dc = np.nonzero(max_dc123 >= self.g2_thresh)[0]

        # Run 2-triangle star pruner on G1 for big_dc boxes:
        if len(big_dc):
            alive_b = np.ones(len(big_dc), dtype=bool)
            lo_b, hi_b = lo[big_dc], hi[big_dc]
            self._run_star_t4_t5(self.G1, alive_b, valid1[big_dc], lo_b, hi_b, Dc[big_dc], M0[big_dc])
            lo[big_dc], hi[big_dc] = lo_b, hi_b
        else:
            alive_b = np.ones(0, dtype=bool)

        # Run G2 + 2-triangle star pruner on G2 for small_dc boxes:
        if len(small_dc):
            lo_s, hi_s = lo[small_dc], hi[small_dc]
            tm_s, pm_s, Dc_s = t_m[small_dc], psi_m[small_dc], Dc[small_dc]
            M0_s, dmp_s = M0[small_dc], dm_pairs[small_dc]
            alive2, valid2 = self.G2.prune_5tri(
                tm_s, pm_s, Dc_s, M0_s, dmp_s, self.pairs_ij,
                init_valid=np.repeat(valid1[small_dc], 3, axis=2)
            )
            if alive2.any():
                if self.G3 is not None and self.g3_thresh > 0:
                    sub3 = np.nonzero(alive2 & (Dc_s[:, :3].max(axis=1) < self.g3_thresh))[0]
                    sub2_only = np.nonzero(alive2 & (Dc_s[:, :3].max(axis=1) >= self.g3_thresh))[0]
                    if len(sub2_only):
                        a2 = np.ones(len(sub2_only), dtype=bool)
                        lo2, hi2 = lo_s[sub2_only], hi_s[sub2_only]
                        self._run_star_t4_t5(self.G2, a2, valid2[sub2_only], lo2, hi2, Dc_s[sub2_only], M0_s[sub2_only])
                        lo_s[sub2_only], hi_s[sub2_only] = lo2, hi2
                        alive2[sub2_only] = a2
                    if len(sub3):
                        pass
                        lo3, hi3 = lo_s[sub3], hi_s[sub3]
                        tm3, pm3, Dc3, M03, dmp3 = tm_s[sub3], pm_s[sub3], Dc_s[sub3], M0_s[sub3], dmp_s[sub3]
                        a3, valid3 = self.G3.prune_5tri(
                            tm3, pm3, Dc3, M03, dmp3, self.pairs_ij,
                            init_valid=np.repeat(valid2[sub3], 2, axis=2)
                        )
                        if a3.any():
                            self._run_star_t4_t5(self.G3, a3, valid3, lo3, hi3, Dc3, M03, t_m=tm3, psi_m=pm3, dm_pairs=dmp3)
                        if a3.any():
                            sub_ex = np.nonzero(a3 & (Dc3[:, :3].max(axis=1) < math.radians(1.6)))[0]
                            if len(sub_ex):
                                a_ex, _ = prune_exact_spin_n6(
                                    self.F, self.sinR, self.pairs_ij,
                                    tm3[sub_ex], pm3[sub_ex], Dc3[sub_ex], M03[sub_ex], dmp3[sub_ex],
                                    valid3[sub_ex], G3=self.G3
                                )
                                a3[sub_ex] = a_ex
                        # Optional 4th, finer SpinGrid (same SpinGrid class / bound formulas, finer
                        # (d, beta, sigma) discretisation => smaller dd, sinR*wphi, db, ds slack).
                        # Spin bins nest (M4 = 2*M3), so valid3 lifts to G4 by repetition.
                        G4 = getattr(self, "G4", None)
                        if G4 is not None and a3.any():
                            sub4 = np.nonzero(a3 & (Dc3[:, :3].max(axis=1) < self.g4_thresh))[0]
                            if len(sub4):
                                lo4, hi4 = lo3[sub4], hi3[sub4]
                                tm4, pm4, Dc4, M04, dmp4 = tm3[sub4], pm3[sub4], Dc3[sub4], M03[sub4], dmp3[sub4]
                                a4, valid4 = G4.prune_5tri(tm4, pm4, Dc4, M04, dmp4, self.pairs_ij,
                                                           init_valid=np.repeat(valid3[sub4], G4.M // self.G3.M, axis=2))
                                if a4.any():
                                    self._run_star_t4_t5(G4, a4, valid4, lo4, hi4, Dc4, M04, t_m=tm4, psi_m=pm4, dm_pairs=dmp4)
                                lo3[sub4], hi3[sub4] = lo4, hi4
                                a3[sub4] = a4
                        lo_s[sub3], hi_s[sub3] = lo3, hi3
                        alive2[sub3] = a3
                else:
                    self._run_star_t4_t5(self.G2, alive2, valid2, lo_s, hi_s, Dc_s, M0_s)
            lo[small_dc], hi[small_dc] = lo_s, hi_s
        else:
            alive2 = np.ones(0, dtype=bool)

        keep = np.ones(len(lo), dtype=bool)
        if len(big_dc):
            keep[big_dc] = alive_b
        if len(small_dc):
            keep[small_dc] = alive2
        lo, hi, t1_ub = lo[keep], hi[keep], t1_ub[keep]
        if len(lo):
            hi[:, 0] = np.minimum(hi[:, 0], t1_ub)
        return lo, hi


# ===== from run_n6_parallel_solve.py =====
import os, sys
import sys, os, time, math, json, multiprocessing as mp
from concurrent.futures import ProcessPoolExecutor
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

pass

# Build both permutations of (T3, T4) for the canonical D3 optimum q*(6):
c1 = C_STAR_ARR[0].copy()
c2 = c1.copy()
c2[4:6], c2[6:8] = c1[6:8].copy(), c1[4:6].copy()
C_REPS = np.stack([c1, c2], axis=0) # (2, 10)
T_REPS = C_REPS[:, 0::2] # (2, 5)
P_REPS = C_REPS[:, 1::2] # (2, 5)
CT_REPS = np.cos(T_REPS)
ST_REPS = np.sin(T_REPS)

def inside_geodesic_collar(lo, hi, collar_rad):
    """True for boxes where for at least one canonical representative r in {0, 1},
    all 5 triangle centers have max spherical distance <= collar_rad from C_REPS[r]."""
    if collar_rad <= 0 or not len(lo):
        return np.zeros(len(lo), dtype=bool)
    cos_col = math.cos(collar_rad) - 1e-12
    t_lo, t_hi = lo[:, 0::2], hi[:, 0::2]
    p_lo, p_hi = lo[:, 1::2], hi[:, 1::2]
    ct_lo, ct_hi = np.cos(t_lo), np.cos(t_hi)
    st_lo, st_hi = np.sin(t_lo), np.sin(t_hi)
    out = np.zeros(len(lo), dtype=bool)
    for r in range(len(C_REPS)):
        ctr = CT_REPS[r][None, :]
        str_ = ST_REPS[r][None, :]
        pr = P_REPS[r][None, :]
        c_pmin = np.minimum(np.cos(p_lo - pr), np.cos(p_hi - pr))
        no_pi = (p_hi - p_lo) < math.pi
        g_lo = ct_lo * ctr + st_lo * str_ * c_pmin
        g_hi = ct_hi * ctr + st_hi * str_ * c_pmin
        g_min = np.minimum(g_lo, g_hi)
        ok_r = (no_pi & (g_min >= cos_col)).all(axis=1)
        out |= ok_r
    return out

def clip_collar_straddle_n6(lo, hi, collar_rad):
    """For boxes where 9 of 10 coords lie inside the inscribed coordinate box of the
    geodesic collar around C_REPS[r] and the 10th straddles one boundary, clip the 10th."""
    if collar_rad <= 0 or not len(lo):
        return 0
    n_peeled = 0
    rt = collar_rad / math.sqrt(2.0)
    for r in range(len(C_REPS)):
        c = C_REPS[r]
        rad_vec = np.empty(10)
        rad_vec[0::2] = rt
        for k in range(5):
            st_max = math.sin(min(math.pi / 2.0, c[2*k])) if c[2*k] < math.pi / 2.0 else math.sin(max(0.05, c[2*k] - collar_rad))
            rad_vec[2*k + 1] = rt / max(st_max, 0.1)
        in_k = (lo >= c - rad_vec) & (hi <= c + rad_vec)
        ov_k = (lo <= c + rad_vec) & (hi >= c - rad_vec)
        one_out = ov_k.all(axis=1) & (in_k.sum(axis=1) == 9)
        if not one_out.any():
            continue
        for k in range(10):
            m = one_out & (~in_k[:, k])
            if not m.any():
                continue
            c_lo, c_hi = c[k] - rad_vec[k], c[k] + rad_vec[k]
            clip_hi = m & (lo[:, k] < c_lo) & (hi[:, k] > c_lo) & (hi[:, k] <= c_hi)
            clip_lo = m & (lo[:, k] >= c_lo) & (lo[:, k] < c_hi) & (hi[:, k] > c_hi)
            if clip_hi.any():
                hi[clip_hi, k] = c_lo
                n_peeled += int(clip_hi.sum())
            if clip_lo.any():
                lo[clip_lo, k] = c_hi
                n_peeled += int(clip_lo.sum())
    return n_peeled

_WORKER_B = None

def _bfs_chunk(args):
    lo, hi = args
    return _WORKER_B.filter_and_tighten(lo, hi)

def _solve_subtree_batch(args):
    """Solves a micro-batch of frontier boxes (from depth d0) to completion (or deadline)."""
    b_idx, lo0, hi0, d0, deadline, minsize_deg, collar_deg = args
    if time.time() > deadline:
        return b_idx, 0, len(lo0), 0, 0, {}, False
    B = _WORKER_B
    minsize = math.radians(minsize_deg)
    collar_rad = math.radians(collar_deg)
    # Split initial frontier boxes into children at d0 + 1:
    sc0 = B.size(lo0, hi0)
    k0 = sc0.argmax(axis=1)
    idx0 = np.arange(len(lo0))
    m0 = 0.5 * (lo0[idx0, k0] + hi0[idx0, k0])
    lo2, hi2 = lo0.copy(), hi0.copy()
    hi0[idx0, k0] = m0
    lo2[idx0, k0] = m0
    stack = [(np.concatenate([lo0, lo2]), np.concatenate([hi0, hi2]), int(d0 + 1))]
    proc = 0
    surv = 0
    in_collar = 0
    depth_hist = {}
    while stack:
        lo, hi, dep = stack.pop()
        if len(lo) > 64:
            stack.append((lo[64:], hi[64:], dep))
            lo, hi = lo[:64], hi[:64]
        n_in = len(lo)
        proc += n_in
        depth_hist[dep] = depth_hist.get(dep, 0) + n_in
        lo, hi = B.filter_and_tighten(lo, hi)
        if not len(lo):
            continue
        if collar_rad > 0:
            in_collar += clip_collar_straddle_n6(lo, hi, collar_rad)
            ic = inside_geodesic_collar(lo, hi, collar_rad)
            if ic.any():
                in_collar += int(ic.sum())
                lo, hi = lo[~ic], hi[~ic]
                if not len(lo):
                    continue
        sc = B.size(lo, hi)
        big = sc.max(axis=1)
        small = big < minsize
        if small.any():
            surv += int(small.sum())
            lo, hi, sc = lo[~small], hi[~small], sc[~small]
        if len(lo):
            k = sc.argmax(axis=1)
            idx = np.arange(len(lo))
            m = 0.5 * (lo[idx, k] + hi[idx, k])
            lo2, hi2 = lo.copy(), hi.copy()
            hi[idx, k] = m
            lo2[idx, k] = m
            stack.append((np.concatenate([lo, lo2]), np.concatenate([hi, hi2]), dep + 1))
        if time.time() > deadline:
            break
    pending = sum(len(x[0]) for x in stack)
    finished = (pending == 0)
    return b_idx, proc, pending, surv, in_collar, depth_hist, finished

def solve_n6_angle(theta_deg, max_bfs_depth=45, max_bfs_boxes=25000, max_sec=300.0, workers=8, collar_deg=3.0, minsize_deg=0.05, use_g3=True, batch_size=4, deadline_s=None):
    """max_sec only controls when BFS hands over to micro-batches (0.45*max_sec); batches run with
    no deadline unless deadline_s is given.  N6_CACHE_DIR caches the B&B object (SpinGrids) and the
    BFS frontier; N6_BATCH_CKPT (a path prefix) records finished batches so a rerun resumes."""
    global _WORKER_B
    t0 = time.time()
    B, from_cache = build_bnb_cached(theta_deg, use_g3=use_g3)
    _WORKER_B = B
    grid_s = time.time() - t0
    print(f"[theta={theta_deg!r}] Built SpinGrids (use_g3={use_g3}, cached={from_cache}, g3_thresh={math.degrees(B.g3_thresh):.3f} deg) in {grid_s:.2f}s", flush=True)
    cdir = os.environ.get("N6_CACHE_DIR", "")
    tag = f"{theta_deg!r}_c{collar_deg!r}_m{minsize_deg!r}_g3{int(use_g3)}_b{max_bfs_boxes}_s{max_sec!r}_v2"
    fr_path = os.path.join(cdir, f"frontier_n6_{tag}.npz") if cdir else ""

    t_search = time.time()
    lo, hi = B.initial_boxes()
    collar_rad = math.radians(collar_deg)
    minsize = math.radians(minsize_deg)

    ctx = mp.get_context("fork")
    pool = ProcessPoolExecutor(max_workers=workers, mp_context=ctx)
    bfs_counts = []
    bfs_processed = []
    tot_proc = 0
    tot_collar = 0
    tot_surv = 0
    max_active = 0
    d_cur = 0

    fr_loaded = False
    if fr_path and os.path.exists(fr_path):
        z = np.load(fr_path)
        lo, hi = z["lo"], z["hi"]
        d_cur = int(z["d_cur"]); tot_proc = int(z["tot_proc"]); tot_collar = int(z["tot_collar"]); tot_surv = int(z["tot_surv"])
        max_active = int(z["max_active"]); bfs_counts = [int(x) for x in z["bfs_counts"]]; bfs_processed = [int(x) for x in z["bfs_processed"]]
        fr_loaded = True
        print(f"  loaded cached BFS frontier {fr_path}: {len(lo)} boxes at d={d_cur}", flush=True)
    for d in (range(0) if fr_loaded else range(max_bfs_depth)):
        d_cur = d
        n_in = len(lo)
        tot_proc += n_in
        bfs_processed.append(n_in)
        if n_in <= 16:
            lo, hi = B.filter_and_tighten(lo, hi)
        else:
            n_chunks = min(workers * 4, max(1, (n_in + 7) // 8))
            chunks = [(lo[i::n_chunks], hi[i::n_chunks]) for i in range(n_chunks)]
            res_chunks = list(pool.map(_bfs_chunk, chunks))
            lo = np.concatenate([r[0] for r in res_chunks if len(r[0])]) if any(len(r[0]) for r in res_chunks) else lo[:0]
            hi = np.concatenate([r[1] for r in res_chunks if len(r[0])]) if any(len(r[0]) for r in res_chunks) else hi[:0]

        if len(lo) and collar_rad > 0:
            tot_collar += clip_collar_straddle_n6(lo, hi, collar_rad)
            ic = inside_geodesic_collar(lo, hi, collar_rad)
            if ic.any():
                tot_collar += int(ic.sum())
                lo, hi = lo[~ic], hi[~ic]

        if len(lo):
            sc = B.size(lo, hi)
            small = sc.max(axis=1) < minsize
            if small.any():
                tot_surv += int(small.sum())
                lo, hi, sc = lo[~small], hi[~small], sc[~small]

        n_surv = len(lo)
        bfs_counts.append(n_surv)
        if n_surv > max_active:
            max_active = n_surv
        elapsed = time.time() - t_search
        print(f"  [theta={theta_deg:9.5f}] BFS d={d:2d}: in={n_in:6d} -> surv={n_surv:6d} | tot_proc={tot_proc:8d} | collar={tot_collar:5d} | {elapsed:6.2f}s", flush=True)

        if n_surv == 0 or n_surv > max_bfs_boxes or elapsed > max_sec * 0.45:
            break

        k = sc.argmax(axis=1)
        idx = np.arange(len(lo))
        m = 0.5 * (lo[idx, k] + hi[idx, k])
        lo2, hi2 = lo.copy(), hi.copy()
        hi[idx, k] = m
        lo2[idx, k] = m
        lo, hi = np.concatenate([lo, lo2]), np.concatenate([hi, hi2])

    if fr_path and not fr_loaded:
        os.makedirs(cdir, exist_ok=True)
        np.savez(fr_path + ".tmp.npz", lo=lo, hi=hi, d_cur=d_cur, tot_proc=tot_proc, tot_collar=tot_collar, tot_surv=tot_surv,
                 max_active=max_active, bfs_counts=np.array(bfs_counts), bfs_processed=np.array(bfs_processed))
        os.replace(fr_path + ".tmp.npz", fr_path)
    bfs_proc_total = tot_proc
    n_frontier = len(lo)
    pending = 0
    completed_pct = 100.0
    depth_hist_total = {d: bfs_processed[d] for d in range(len(bfs_processed))}
    extrapolated_total = tot_proc
    extrapolated_se = 0.0
    n_batches_done = 0
    n_batches_total = 0
    batch_procs = []
    batch_collars = []
    depth_hist_completed_batches = {}

    if n_frontier > 0:
        deadline = float("inf") if deadline_s is None else t_search + deadline_s
        perm = np.random.default_rng(42).permutation(n_frontier)
        lo, hi = lo[perm], hi[perm]
        batches = []
        for b_i, start in enumerate(range(0, n_frontier, batch_size)):
            batches.append((b_i, lo[start:start+batch_size].copy(), hi[start:start+batch_size].copy(), d_cur, deadline, minsize_deg, collar_deg))
        n_batches_total = len(batches)
        print(f"  --> Switching from BFS at d={d_cur} (n_frontier={n_frontier:,}) to {n_batches_total:,} random-order micro-batches (batch_size={batch_size})...", flush=True)

        last_log = time.time()
        ckpt_path = os.environ.get("N6_FAR_CKPT", "")
        bck = os.environ.get("N6_BATCH_CKPT", "")
        bck_path = f"{bck}_{tag}_bs{batch_size}.jsonl" if bck else ""
        done_recs = {}
        if bck_path and os.path.exists(bck_path):
            with open(bck_path) as _bf:
                for line in _bf:
                    try:
                        rec = json.loads(line)
                    except Exception:
                        continue
                    if rec.get("fin") and rec.get("n_frontier") == n_frontier:
                        done_recs[int(rec["b"])] = rec
            print(f"  resuming: {len(done_recs)} finished batches read from {bck_path}", flush=True)
        bck_f = open(bck_path, "a") if bck_path else None
        def _replayed():
            for rec in done_recs.values():
                yield (rec["b"], rec["proc"], 0, rec["surv"], rec["col"], {int(k): v for k, v in rec["dhist"].items()}, True)
        futs = [pool.submit(_solve_subtree_batch, b) for b in batches if b[0] not in done_recs]
        import itertools
        for fut in itertools.chain(_replayed(), as_completed(futs)):
            b_idx, p_s, pend_s, surv_s, col_s, dhist_s, fin_s = fut if isinstance(fut, tuple) else fut.result()
            if bck_f is not None and not isinstance(fut, tuple) and fin_s:
                bck_f.write(json.dumps({"b": int(b_idx), "n_frontier": int(n_frontier), "proc": int(p_s), "surv": int(surv_s), "col": int(col_s), "dhist": {str(k): int(v) for k, v in dhist_s.items()}, "fin": True}) + "\n")
                bck_f.flush()
            tot_proc += p_s
            tot_surv += surv_s
            tot_collar += col_s
            for dk, dv in dhist_s.items():
                depth_hist_total[dk] = depth_hist_total.get(dk, 0) + dv
            if fin_s:
                n_batches_done += 1
                batch_procs.append(p_s)
                batch_collars.append(col_s)
                for dk, dv in dhist_s.items():
                    depth_hist_completed_batches[dk] = depth_hist_completed_batches.get(dk, 0) + dv
            else:
                pending += pend_s
            now = time.time()
            if now - last_log >= 15.0 or (n_batches_done == n_batches_total):
                last_log = now
                pct_b = 100.0 * n_batches_done / n_batches_total
                if n_batches_done >= 2:
                    arr_p = np.array(batch_procs, dtype=float)
                    mean_p = float(arr_p.mean())
                    est_rem_total = mean_p * n_batches_total
                    fpc = math.sqrt(max(0.0, 1.0 - n_batches_done / n_batches_total))
                    se_rem = float(arr_p.std(ddof=1)) / math.sqrt(n_batches_done) * n_batches_total * fpc
                    est_tot = bfs_proc_total + est_rem_total
                else:
                    est_tot, se_rem = float(tot_proc), 0.0
                if ckpt_path:
                    try:
                        with open(ckpt_path + ".tmp", "w") as _cf:
                            json.dump({"theta_deg": theta_deg, "collar_deg": collar_deg, "n_batches_done": n_batches_done,
                                       "n_batches_total": n_batches_total, "completed_pct": round(pct_b, 3),
                                       "boxes_processed": tot_proc, "est_total": int(round(est_tot)),
                                       "est_ci95": int(round(1.96*se_rem)), "collar_boxes": tot_collar,
                                       "survivors": tot_surv, "elapsed_s": round(now - t_search, 1)}, _cf, indent=2)
                        os.replace(ckpt_path + ".tmp", ckpt_path)
                    except Exception:
                        pass
                print(f"    [batches {n_batches_done:5d}/{n_batches_total:5d} ({pct_b:5.1f}%)] "
                      f"tot_proc={tot_proc:10,d} | est_total={est_tot:11,.0f} +/- {1.96*se_rem:9,.0f} (95% CI) | "
                      f"collar={tot_collar:7,d} | surv={tot_surv} | {now - t_search:6.1f}s", flush=True)

        if bck_f is not None:
            bck_f.close()
        completed_pct = 100.0 * n_batches_done / n_batches_total
        if n_batches_done == n_batches_total and pending == 0:
            extrapolated_total = tot_proc
            extrapolated_se = 0.0
        elif n_batches_done >= 2:
            arr_p = np.array(batch_procs, dtype=float)
            mean_p = float(arr_p.mean())
            fpc = math.sqrt(max(0.0, 1.0 - n_batches_done / n_batches_total))
            extrapolated_se = float(arr_p.std(ddof=1)) / math.sqrt(n_batches_done) * n_batches_total * fpc
            extrapolated_total = int(round(bfs_proc_total + mean_p * n_batches_total))

    pool.shutdown()
    total_s = time.time() - t_search
    # Also compute full extrapolated per-depth histogram if partially complete:
    scale_factor = (n_batches_total / n_batches_done) if (0 < n_batches_done < n_batches_total) else 1.0
    extrap_depth_hist = {str(d): int(bfs_processed[d]) for d in range(len(bfs_processed))}
    if n_batches_done > 0:
        for dk, dv in sorted(depth_hist_completed_batches.items()):
            extrap_depth_hist[str(dk)] = int(round(dv * scale_factor))

    res = {
        "theta_deg": theta_deg,
        "collar_deg": collar_deg,
        "use_g3": use_g3,
        "complete": (n_frontier == 0) or (n_batches_done == n_batches_total and pending == 0),
        "completed_frontier_pct": round(completed_pct, 4),
        "n_frontier_at_bfs_end": n_frontier,
        "bfs_end_depth": d_cur,
        "n_batches_done": n_batches_done,
        "n_batches_total": n_batches_total,
        "boxes_processed": tot_proc,
        "extrapolated_total_boxes": extrapolated_total,
        "extrapolated_se_boxes": round(extrapolated_se, 1),
        "extrapolated_ci95_lo": int(round(extrapolated_total - 1.96 * extrapolated_se)),
        "extrapolated_ci95_hi": int(round(extrapolated_total + 1.96 * extrapolated_se)),
        "survivors": tot_surv,
        "collar_boxes": tot_collar,
        "max_bfs_active": max_active,
        "bfs_surviving_counts": bfs_counts,
        "depth_processed_hist": {str(k): int(v) for k, v in sorted(depth_hist_total.items())},
        "extrapolated_depth_processed_hist": extrap_depth_hist,
        "grid_s": round(grid_s, 2),
        "search_s": round(total_s, 2),
        "workers": workers,
        "batch_size": batch_size,
        "minsize_deg": minsize_deg,
        "g2_thresh_deg": round(math.degrees(B.g2_thresh), 6),
        "g3_thresh_deg": round(math.degrees(B.g3_thresh), 6),
        "size_weights_t4_t5": [SIZE_W_T4, SIZE_W_T5],
        "spingrids": [[SG.nd, SG.M] for SG in (B.G1, B.G2, B.G3) if SG is not None],
        "max_bfs_boxes": max_bfs_boxes,
        "bfs_switch_sec": round(0.45 * max_sec, 2),
    }
    print(f"==> DONE theta={theta_deg}: complete={res['complete']} ({res['completed_frontier_pct']:.2f}%), "
          f"boxes_processed={tot_proc:,}, est_total={extrapolated_total:,} +/- {int(round(1.96*extrapolated_se)):,} (95% CI), "
          f"collar={tot_collar:,}, surv={tot_surv}, search_time={total_s:.2f}s (grid={grid_s:.2f}s)\n", flush=True)
    return res


# =====================================================================================
# Part 2 finishing patch (Oct 2026): fast star pruner, sound collar, SP-aware splitting,
# SpinGrid / frontier disk caching (N6_CACHE_DIR) and batch checkpointing (N6_BATCH_CKPT).
# =====================================================================================
B_BLK = 12

def _prep_spingrid_tables(SG):
    """Precompute exact auxiliary minima of SG.P used only for sound pre-screens."""
    SG.P_min_all = SG.P.min(axis=(1, 2))
    SG.P_max_all = SG.P.max(axis=(1, 2))
    sc = SG.M // B_BLK
    assert sc * B_BLK == SG.M
    SG.sc_blk = sc
    SG.blk_idx = np.arange(B_BLK, dtype=np.int64) * sc
    # Same values as min over rolls, computed incrementally (low memory, per d-slab).
    P_win = np.empty_like(SG.P)
    for k in range(SG.nd):
        Pk = SG.P[k]
        P_u = Pk.copy()
        for a in range(1, sc):
            np.minimum(P_u, np.roll(Pk, a, axis=0), out=P_u)          # min_a P[k, i-a, j]
        W = P_u.copy()
        for b in range(1, sc):
            np.minimum(W, np.roll(P_u, -b, axis=1), out=W)           # min_b P_u[k, i, j+b]
        P_win[k] = W
    SG.P_win = P_win

def _fast_filter_star_candidates(self, SG, q_ok, tt_lo, tt_hi, pp_lo, pp_hi, tt_m_eff, pp_m_eff, Dc_q, D_q, M0_q, C_q,
                                b_idx, lo, hi, Dc, M0, valid, u_acts, is_t5=False):
    M = SG.M
    t1_lo = lo[b_idx, 0]
    t4_lo = lo[b_idx, 6]
    t5_hi = hi[b_idx, 8]
    C123 = M0[b_idx, :3, :, 2]
    Dc123 = Dc[b_idx, :3]
    D123 = Dc123 + SG.sinR * SG.wphi
    if is_t5:
        q_ok &= (tt_hi >= t4_lo - EPS)
    else:
        q_ok &= (tt_lo <= t5_hi + EPS)
    if not q_ok.any():
        return None
    Q = len(tt_lo)
    dms = np.empty((3, Q))
    for i in range(3):
        d = np.arccos(np.clip(C_q @ C123[i], -1.0, 1.0))
        dms[i] = d
        q_ok &= (d + Dc123[i] + Dc_q + EPS >= t1_lo)
        if i == 0:
            q_ok &= (d - Dc123[0] - Dc_q - EPS <= (tt_hi if is_t5 else t5_hi))
    if not q_ok.any():
        return None
    q_idx = np.nonzero(q_ok)[0]
    k_tri = 4 if is_t5 else 3
    v_act = np.nonzero(valid[b_idx, k_tri])[0]
    if not len(v_act):
        return None
    Vq = np.ones((len(q_idx), len(v_act)), dtype=bool)
    tm_q = tt_m_eff[q_idx]
    sub0 = np.nonzero(tm_q < SG.dmax)[0]
    if len(sub0):
        tm_s = tm_q[sub0]
        k0 = np.clip(np.floor((tm_s - SG.dmin) / SG.hd).astype(int), 0, SG.nd - 1)
        dd0 = np.abs(tm_s - (SG.dmin + (k0 + 0.5) * SG.hd))
        bm0 = np.mod(pp_m_eff[q_idx[sub0]], T120)
        b0 = np.clip(np.floor(bm0 / SG.hphi).astype(int), 0, M - 1)
        db0 = np.abs(bm0 - (b0 + 0.5) * SG.hphi)
        thresh0 = (D_q[q_idx[sub0]] + dd0 + SG.sinR * db0 + EPS)[:, None]
        Vq[sub0] &= (SG.P[k0[:, None], b0[:, None], v_act[None, :]] <= thresh0)
        alive_q = Vq.any(axis=1)
        if not alive_q.any():
            return None
        q_idx = q_idx[alive_q]
        Vq = Vq[alive_q]
    C_qi_list = [None, None, None]
    order_i = sorted(range(3), key=lambda ii: len(u_acts[ii]))
    for i in order_i:
        u_act = u_acts[i]
        dm_iq = dms[i, q_idx]
        if (dm_iq >= SG.dmax).all():
            C_qi_list[i] = np.ones((len(q_idx), len(u_act), len(v_act)), dtype=bool)
            continue
        G_rel = np.einsum("ki,qkj->qij", M0[b_idx, i], M0_q[q_idx])
        b0_rad = np.mod(np.arctan2(G_rel[:, 1, 2], G_rel[:, 0, 2]), T120)
        s0_rad = np.mod(np.arctan2(G_rel[:, 2, 1], -G_rel[:, 2, 0]), T120)
        k = np.clip(np.floor((dm_iq - SG.dmin) / SG.hd).astype(int), 0, SG.nd - 1)
        dd = np.abs(dm_iq - (SG.dmin + (k + 0.5) * SG.hd))
        b0 = np.rint(b0_rad / SG.hphi).astype(int)
        db = np.abs(b0_rad - b0 * SG.hphi)
        s0 = np.rint(s0_rad / SG.hphi).astype(int)
        ds = np.abs(s0_rad - s0 * SG.hphi)
        thresh = (D123[i] + D_q[q_idx] + dd + SG.sinR * (db + ds) + EPS)[:, None, None]
        u_tab = (b0[:, None] - 1 - u_act[None, :]) % M
        v_tab = (s0[:, None] + v_act[None, :]) % M
        C_qi = (SG.P[k[:, None, None], u_tab[:, :, None], v_tab[:, None, :]] <= thresh) | (dm_iq >= SG.dmax)[:, None, None]
        C_qi_list[i] = C_qi
        Vq &= C_qi.any(axis=1)
        alive_q = Vq.any(axis=1)
        if not alive_q.any():
            return None
        if not alive_q.all():
            q_idx = q_idx[alive_q]
            Vq = Vq[alive_q]
            for prev_i in order_i:
                if C_qi_list[prev_i] is not None:
                    C_qi_list[prev_i] = C_qi_list[prev_i][alive_q]
                if prev_i == i:
                    break
    U_q = [(C_qi_list[i] & Vq[:, None, :]).any(axis=2) for i in range(3)]
    return q_idx, v_act, Vq, U_q

def _fast_run_star_t4_t5(self, SG, alive, valid, lo, hi, Dc, M0, t_m=None, psi_m=None, dm_pairs=None):
    M = SG.M
    for b_idx in np.nonzero(alive)[0]:
        dc123_max = float(Dc[b_idx, :3].max())
        fine_g3 = (M >= 216 and dc123_max < math.radians(3.5))
        if dc123_max > math.radians(16.0):
            continue
        if not (M >= 216 and dc123_max < math.radians(6.0)) and max(Dc[b_idx, 3], Dc[b_idx, 4]) <= 1.05 * dc123_max:
            continue
        u_acts = [np.nonzero(valid[b_idx, i])[0] for i in range(3)]
        if any(len(u) == 0 for u in u_acts):
            alive[b_idx] = False
            continue
        kt_eff = 6 if fine_g3 else 4
        kp_eff = 20 if fine_g3 else 12
        target_rad = max((0.25 if fine_g3 else 0.55) * dc123_max, math.radians(0.05 if fine_g3 else 0.45))
        g4 = self._eval_subgrid(SG, lo[b_idx, 6], hi[b_idx, 6], lo[b_idx, 7], hi[b_idx, 7], target_rad, kt_max=kt_eff, kp_max=kp_eff)
        g5 = self._eval_subgrid(SG, lo[b_idx, 8], hi[b_idx, 8], lo[b_idx, 9], hi[b_idx, 9], target_rad, kt_max=kt_eff, kp_max=kp_eff)
        nt4, np4, t4_lo_g, t4_hi_g, p4_lo_g, p4_hi_g, tm4, pm4, Dc4, D4, M04, C4, rep4, sp4, usp4 = g4
        nt5, np5, t5_lo_g, t5_hi_g, p5_lo_g, p5_hi_g, tm5, pm5, Dc5, D5, M05, C5, rep5, sp5, usp5 = g5
        if nt4 == 1 and np4 == 1 and nt5 == 1 and np5 == 1 and not (M >= 216 and dc123_max < math.radians(6.0)):
            continue
        res4 = self._filter_star_candidates(SG, rep4.copy(), t4_lo_g, t4_hi_g, p4_lo_g, p4_hi_g, tm4, pm4, Dc4, D4, M04, C4,
                                            b_idx, lo, hi, Dc, M0, valid, u_acts, is_t5=False)
        if res4 is None:
            alive[b_idx] = False
            continue
        res5 = self._filter_star_candidates(SG, rep5.copy(), t5_lo_g, t5_hi_g, p5_lo_g, p5_hi_g, tm5, pm5, Dc5, D5, M05, C5,
                                            b_idx, lo, hi, Dc, M0, valid, u_acts, is_t5=True)
        if res5 is None:
            alive[b_idx] = False
            continue
        q4_idx, v4_act, V4_q, U4_q = res4
        q5_idx, v5_act, V5_q, U5_q = res5
        t1_lo = lo[b_idx, 0]
        d45 = np.arccos(np.clip(C4[q4_idx] @ C5[q5_idx].T, -1.0, 1.0))
        E45 = (t4_lo_g[q4_idx, None] <= t5_hi_g[None, q5_idx] + EPS) & (d45 + Dc4[q4_idx, None] + Dc5[None, q5_idx] + EPS >= t1_lo)
        for i in range(3):
            E45 &= (U4_q[i].astype(np.int16) @ U5_q[i].T.astype(np.int16)) > 0
        if not E45.any():
            alive[b_idx] = False
            continue
        pairs_a, pairs_b = np.nonzero(E45 & (d45 < SG.dmax))
        if len(pairs_a):
            qa = q4_idx[pairs_a]
            qb = q5_idx[pairs_b]
            G_45 = np.einsum("pki,pkj->pij", M04[qa], M05[qb])
            b0_rad = np.mod(np.arctan2(G_45[:, 1, 2], G_45[:, 0, 2]), T120)
            s0_rad = np.mod(np.arctan2(G_45[:, 2, 1], -G_45[:, 2, 0]), T120)
            dms = d45[pairs_a, pairs_b]
            k = np.clip(np.floor((dms - SG.dmin) / SG.hd).astype(int), 0, SG.nd - 1)
            dd = np.abs(dms - (SG.dmin + (k + 0.5) * SG.hd))
            b0 = np.rint(b0_rad / SG.hphi).astype(int)
            db = np.abs(b0_rad - b0 * SG.hphi)
            s0 = np.rint(s0_rad / SG.hphi).astype(int)
            ds = np.abs(s0_rad - s0 * SG.hphi)
            thresh = (D4[qa] + D5[qb] + dd + SG.sinR * (db + ds) + EPS)[:, None, None]
            u_tab = (b0[:, None] - 1 - v4_act[None, :]) % M
            v_tab = (s0[:, None] + v5_act[None, :]) % M
            ok_pair = np.zeros(len(pairs_a), dtype=bool)
            # Exact block pre-screen: P_win[k, i0, j0] = min_{a,b<sc} P[k, i0-a, j0+b] (mod M) is a
            # lower bound on every P entry of a (v4-block, v5-block) tile; a tile whose minimum exceeds
            # thresh contains no admissible (v4, v5).  Pairs with no admissible tile are rejected; all
            # remaining pairs are evaluated exactly, so ok_pair is bit-identical to the plain test.
            sc_b = SG.sc_blk
            V4b = np.zeros((len(v4_act), B_BLK), dtype=bool); V4b[np.arange(len(v4_act)), v4_act // sc_b] = True
            V5b = np.zeros((len(v5_act), B_BLK), dtype=bool); V5b[np.arange(len(v5_act)), v5_act // sc_b] = True
            A4 = (V4_q[pairs_a].astype(np.int16) @ V4b.astype(np.int16)) > 0   # (p, 12) blocks with an active v4
            A5 = (V5_q[pairs_b].astype(np.int16) @ V5b.astype(np.int16)) > 0
            i0 = (b0[:, None] - 1 - SG.blk_idx[None, :]) % M
            j0 = (s0[:, None] + SG.blk_idx[None, :]) % M
            blk_ok = (SG.P_win[k[:, None, None], i0[:, :, None], j0[:, None, :]] <= thresh) & A4[:, :, None] & A5[:, None, :]
            cand = np.nonzero(blk_ok.any(axis=(1, 2)))[0]
            if len(cand):
                C_45 = SG.P[k[cand, None, None], u_tab[cand][:, :, None], v_tab[cand][:, None, :]] <= thresh[cand]
                ok_pair[cand] = (C_45 & V4_q[pairs_a[cand], :, None] & V5_q[pairs_b[cand], None, :]).any(axis=(1, 2))
            E45[pairs_a[~ok_pair], pairs_b[~ok_pair]] = False
            if not E45.any():
                alive[b_idx] = False
                continue
        surv4 = E45.any(axis=1)
        surv5 = E45.any(axis=0)
        q4_s = q4_idx[surv4]
        q5_s = q5_idx[surv5]
        s4_mask = np.zeros(len(t4_lo_g), dtype=bool)
        s4_mask[q4_s] = True
        for r in sp4:
            if s4_mask[r * np4]:
                s4_mask[r * np4 : (r + 1) * np4] = True
        s5_mask = np.zeros(len(t5_lo_g), dtype=bool)
        s5_mask[q5_s] = True
        for r in sp5:
            if s5_mask[r * np5]:
                s5_mask[r * np5 : (r + 1) * np5] = True
        new_t4_lo, new_t4_hi = max(lo[b_idx, 6], float(t4_lo_g[s4_mask].min())), min(hi[b_idx, 6], float(t4_hi_g[s4_mask].max()))
        new_p4_lo, new_p4_hi = max(lo[b_idx, 7], float(p4_lo_g[s4_mask].min())), min(hi[b_idx, 7], float(p4_hi_g[s4_mask].max()))
        new_t5_lo, new_t5_hi = max(lo[b_idx, 8], float(t5_lo_g[s5_mask].min())), min(hi[b_idx, 8], float(t5_hi_g[s5_mask].max()))
        new_p5_lo, new_p5_hi = max(lo[b_idx, 9], float(p5_lo_g[s5_mask].min())), min(hi[b_idx, 9], float(p5_hi_g[s5_mask].max()))
        lo[b_idx, 6], hi[b_idx, 6] = new_t4_lo, new_t4_hi
        lo[b_idx, 7], hi[b_idx, 7] = new_p4_lo, new_p4_hi
        lo[b_idx, 8], hi[b_idx, 8] = new_t5_lo, new_t5_hi
        lo[b_idx, 9], hi[b_idx, 9] = new_p5_lo, new_p5_hi
        valid[b_idx, 3, :] = False
        valid[b_idx, 3, v4_act] = V4_q[surv4].any(axis=0)
        valid[b_idx, 4, :] = False
        valid[b_idx, 4, v5_act] = V5_q[surv5].any(axis=0)
        for i in range(3):
            u_keep = (U4_q[i][surv4].T @ (E45[surv4][:, surv5].astype(np.int16) @ U5_q[i][surv5].astype(np.int16))).diagonal() > 0
            valid[b_idx, i, u_acts[i]] = u_keep
        if not valid[b_idx].any(axis=1).all():
            alive[b_idx] = False
            continue
        if t_m is not None and psi_m is not None and dm_pairs is not None:
            for idx_t, t_lo_n, t_hi_n, p_lo_n, p_hi_n in ((3, new_t4_lo, new_t4_hi, new_p4_lo, new_p4_hi),
                                                          (4, new_t5_lo, new_t5_hi, new_p5_lo, new_p5_hi)):
                tm_n = 0.5 * (t_lo_n + t_hi_n)
                pm_n = 0.5 * (p_lo_n + p_hi_n)
                wt_n = 0.5 * (t_hi_n - t_lo_n)
                wp_n = 0.5 * (p_hi_n - p_lo_n)
                c_wp_n = math.cos(min(wp_n, math.pi))
                glo_n = math.cos(tm_n) * math.cos(t_lo_n) + c_wp_n * math.sin(tm_n) * math.sin(t_lo_n)
                ghi_n = math.cos(tm_n) * math.cos(t_hi_n) + c_wp_n * math.sin(tm_n) * math.sin(t_hi_n)
                gmin_n = min(glo_n, ghi_n)
                dc_mid_n = math.acos(max(-1.0, min(1.0, gmin_n))) if gmin_n >= 0.0 else math.hypot(wt_n, float(max_sin(t_lo_n, t_hi_n)) * wp_n)
                dc_sp_n = math.pi - t_lo_n
                if dc_sp_n < dc_mid_n:
                    Dc[b_idx, idx_t] = dc_sp_n
                    t_m[b_idx, idx_t] = math.pi - 1e-12
                    psi_m[b_idx, idx_t] = 0.0
                else:
                    Dc[b_idx, idx_t] = dc_mid_n
                    t_m[b_idx, idx_t] = tm_n
                    psi_m[b_idx, idx_t] = pm_n
                M0[b_idx, idx_t] = rot(np.array([t_m[b_idx, idx_t]]), np.array([psi_m[b_idx, idx_t]]), np.zeros(1))[0]
            for p_idx, (ii, jj) in enumerate(self.pairs_ij):
                if jj >= 3:
                    dm_pairs[b_idx, p_idx] = math.acos(max(-1.0, min(1.0, float((M0[b_idx, ii, :, 2] * M0[b_idx, jj, :, 2]).sum()))))


FullFarBnBN6._filter_star_candidates = _fast_filter_star_candidates
FullFarBnBN6._run_star_t4_t5 = _fast_run_star_t4_t5

SIZE_W_T4 = 0.5
SIZE_W_T5 = 0.5

def _size_sp_aware(self, lo, hi, minsize=math.radians(0.05)):
    """Split heuristic (affects only efficiency, never soundness).  The psi_5 split is switched
    off when the South-Pole cap pi - t5_lo already dominates the uncertainty of T5's center."""
    w = hi - lo
    sc = np.empty_like(w)
    sc[:, 0::2] = w[:, 0::2]
    sc[:, 1::2] = w[:, 1::2] * max_sin(lo[:, 0::2], hi[:, 0::2])
    # T5's effective center uncertainty is min(cap, Dc_mid) with cap = pi - t5_lo (South-Pole cap).
    # While the cap dominates, a psi_5 split only helps once the children's Dc_mid drops below the
    # cap, so psi_5 is scored by the cap itself (=> split while the cap is large, not when it is tiny);
    # boxes touching the pole (t5_hi = pi) never split psi_5.
    cap = math.pi - lo[:, 8]
    dc_mid = np.hypot(0.5 * w[:, 8], 0.5 * sc[:, 9])
    sc[:, 9] = np.where(hi[:, 8] >= math.pi - 1e-9, 0.0, np.where(cap < dc_mid, cap, sc[:, 9]))
    max_eq = sc[:, :6].max(axis=1)
    mask = max_eq >= minsize
    sc[mask, 6:8] *= SIZE_W_T4
    sc[mask, 8:10] *= SIZE_W_T5
    return sc

FullFarBnBN6.size = _size_sp_aware

_orig_init = FullFarBnBN6.__init__

def _init_n6(self, theta_deg, g2_thresh_deg=7.5, g3_thresh_deg=1.2, use_g3=True):
    _orig_init(self, theta_deg, g2_thresh_deg=g2_thresh_deg, g3_thresh_deg=g3_thresh_deg, use_g3=use_g3)
    for SG in (self.G1, self.G2, self.G3):
        if SG is not None:
            _prep_spingrid_tables(SG)

FullFarBnBN6.__init__ = _init_n6


G4_ND = int(os.environ.get("N6_G4_ND", "400"))
G4_M = int(os.environ.get("N6_G4_M", "0"))  # 432 to enable; off by default (benchmarked: no extra pruning)
G4_THRESH_DEG = float(os.environ.get("N6_G4_THRESH_DEG", "0.6"))

def build_spingrid_chunked(F, nd, M, dmin_mult=1.3, cache_dir=None, bchunk=48):
    """Identical table to SpinGrid.__init__ (same formulas, same per-entry arithmetic, same
    -1e-7 float32 rounding guard), but the beta axis is processed in chunks so that the
    intermediates fit in RAM for large M.  Results are elementwise identical."""
    import n5_far as _n5
    G = FastSpinGridN6.__new__(FastSpinGridN6)
    G.R, G.r = F.R, F.r
    G.sinR = math.sin(G.R)
    G.dmin, G.dmax = dmin_mult * G.r, 2 * G.R
    G.nd, G.M = nd, M
    G.hd = (G.dmax - G.dmin) / nd
    G.hphi = T120 / M
    G.wphi = 0.5 * G.hphi
    G.arM = np.arange(M)
    fn = None
    if cache_dir:
        fn = os.path.join(cache_dir, f"grid2_{math.degrees(F.theta)!r}_{nd}_{M}_{dmin_mult}.npz")
        if os.path.exists(fn):
            data = np.load(fn); G.P = data["P"]; G.P_min_s = data["P_min_s"]
            return G
    ar = (G.arM + 0.5) * G.hphi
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
    G.P = np.empty((nd, M, M), dtype=np.float32)
    zM = np.zeros(M)
    for k in range(nd):
        d_val = G.dmin + (k + 0.5) * G.hd
        M_ds = rot(np.full(M, d_val), zM, ar)
        V_B = np.einsum("smk,vk->svm", M_ds, V0)
        U_B = np.einsum("smk,vk->svm", M_ds, U0)
        N_B = np.einsum("smk,ek->sem", M_ds, F.N0)
        for c0 in range(0, M, bchunk):
            c = slice(c0, min(M, c0 + bchunk))
            h1 = _n5._maxmin_fast(np.einsum("bkm,sem->bsek", N_A[c], V_B),
                                  np.einsum("bkm,sem->bsek", N_A[c], U_B), F.L)
            h2 = _n5._maxmin_fast(np.einsum("skm,bem->bsek", N_B, V_A[c]),
                                  np.einsum("skm,bem->bsek", N_B, U_A[c]), F.L)
            pen = np.arcsin(np.clip(np.maximum(h1, h2), -1.0, 1.0))
            G.P[k, c] = (pen - 1e-7).astype(np.float32)
    G.P_min_s = G.P.min(axis=2) - G.sinR * G.wphi
    if fn:
        os.makedirs(cache_dir, exist_ok=True)
        np.savez(fn, P=G.P, P_min_s=G.P_min_s)
    return G

def attach_g4(B):
    """Attach the fine 4th SpinGrid (cached to N6_CACHE_DIR as an npz of P, P_min_s)."""
    if G4_M <= 0 or B.G3 is None:
        B.G4 = None
        return B
    assert G4_M % B.G3.M == 0
    if getattr(B, "G4", None) is None or B.G4.M != G4_M or B.G4.nd != G4_ND:
        cdir = os.environ.get("N6_CACHE_DIR", "") or None
        sub = os.path.join(cdir, f"g4_{B.theta_deg!r}") if cdir else None
        t = time.time()
        B.G4 = build_spingrid_chunked(B.F, nd=G4_ND, M=G4_M, dmin_mult=1.3, cache_dir=sub)
        _prep_spingrid_tables(B.G4)
        print(f"  built/loaded G4 (nd={G4_ND}, M={G4_M}) in {time.time()-t:.1f}s, P={B.G4.P.nbytes/1e6:.0f} MB", flush=True)
    B.g4_thresh = math.radians(G4_THRESH_DEG)
    return B

def build_bnb_cached(theta_deg, use_g3=True):
    B, hit = _build_bnb_cached0(theta_deg, use_g3)
    return attach_g4(B), hit

def _build_bnb_cached0(theta_deg, use_g3=True):
    """Build (or load from N6_CACHE_DIR) the B&B object.  Cache key uses repr(theta) exactly."""
    cdir = os.environ.get("N6_CACHE_DIR", "")
    fn = os.path.join(cdir, f"B_n6_{theta_deg!r}_g3{int(use_g3)}_v2.pkl") if cdir else ""
    if fn and os.path.exists(fn):
        import pickle
        class _U(pickle.Unpickler):
            def find_class(self, mod, name):
                if mod == "__main__":
                    mod = __name__
                return super().find_class(mod, name)
        with open(fn, "rb") as f:
            B = _U(f).load()
        if B.theta_deg == theta_deg:
            return B, True
    B = FullFarBnBN6(theta_deg, use_g3=use_g3)
    if fn:
        import pickle
        os.makedirs(cdir, exist_ok=True)
        with open(fn + ".tmp", "wb") as f:
            pickle.dump(B, f, protocol=4)
        os.replace(fn + ".tmp", fn)
    return B, False


def _true_min_cos(p_lo, p_hi, pr):
    """Exact min of cos(p - pr) over [p_lo, p_hi] (elementwise)."""
    c = np.minimum(np.cos(p_lo - pr), np.cos(p_hi - pr))
    anti = pr + math.pi
    kk = np.ceil((p_lo - anti) / TWOPI)
    contains = (anti + kk * TWOPI) <= p_hi
    return np.where(contains | (p_hi - p_lo >= math.pi), -1.0, c)


def inside_geodesic_collar(lo, hi, collar_rad):
    """Rigorous: True iff for some representative r, every center k (k=1..5) is proven to lie within
    geodesic distance collar_rad of C_REPS[r, k].  Two upper bounds on the distance are used:
    (a) cos d >= min over t-endpoints of cos t cos t* + sin t sin t* min_psi cos(psi - psi*)
        (exact interval minimum of the cosine; valid since t-widths < pi), and
    (b) the triangle inequality through a pole: d <= (pi - t_lo) + (pi - t*), d <= t_hi + t*.
    (b) handles T5 near the South Pole, where psi_5 is degenerate and may span 360 deg."""
    if collar_rad <= 0 or not len(lo):
        return np.zeros(len(lo), dtype=bool)
    cos_col = math.cos(collar_rad) + 1e-12
    t_lo, t_hi = lo[:, 0::2], hi[:, 0::2]
    p_lo, p_hi = lo[:, 1::2], hi[:, 1::2]
    ct_lo, ct_hi = np.cos(t_lo), np.cos(t_hi)
    st_lo, st_hi = np.sin(t_lo), np.sin(t_hi)
    out = np.zeros(len(lo), dtype=bool)
    for r in range(len(C_REPS)):
        tr = T_REPS[r][None, :]
        pr = P_REPS[r][None, :]
        c_pmin = _true_min_cos(p_lo, p_hi, pr)
        g1 = np.minimum(ct_lo * np.cos(tr) + st_lo * np.sin(tr) * c_pmin,
                        ct_hi * np.cos(tr) + st_hi * np.sin(tr) * c_pmin)
        dp = np.minimum((math.pi - t_lo) + (math.pi - tr), t_hi + tr)
        g2 = np.where(dp <= math.pi, np.cos(np.minimum(dp, math.pi)), -1.0)
        g = np.maximum(g1, g2) - 1e-12
        out |= (g >= cos_col).all(axis=1)
    return out


def clip_collar_straddle_n6(lo, hi, collar_rad):
    """Peel off the part of a box inside an inscribed coordinate box of the geodesic collar.
    Inscribed box: |t - t*| <= rt, |psi - psi*| <= rt / S with rt = collar/sqrt(2) and
    S = max sin over [t* - rt, t* + rt]; the coordinate straight segment then has length
    <= sqrt(rt^2 + S^2 (rt/S)^2) = collar, so the inscribed box lies inside the collar."""
    if collar_rad <= 0 or not len(lo):
        return 0
    n_peeled = 0
    rt = collar_rad / math.sqrt(2.0)
    for r in range(len(C_REPS)):
        c = C_REPS[r]
        rad_vec = np.empty(10)
        rad_vec[0::2] = rt
        for k in range(5):
            S = float(max_sin(np.array(c[2*k] - rt), np.array(c[2*k] + rt)))
            rad_vec[2*k + 1] = rt / max(S, 1e-6)
        in_k = (lo >= c - rad_vec) & (hi <= c + rad_vec)
        ov_k = (lo <= c + rad_vec) & (hi >= c - rad_vec)
        one_out = ov_k.all(axis=1) & (in_k.sum(axis=1) == 9)
        if not one_out.any():
            continue
        for k in range(10):
            m = one_out & (~in_k[:, k])
            if not m.any():
                continue
            c_lo, c_hi = c[k] - rad_vec[k], c[k] + rad_vec[k]
            clip_hi = m & (lo[:, k] < c_lo) & (hi[:, k] > c_lo) & (hi[:, k] <= c_hi)
            clip_lo = m & (lo[:, k] >= c_lo) & (lo[:, k] < c_hi) & (hi[:, k] > c_hi)
            if clip_hi.any():
                hi[clip_hi, k] = c_lo
                n_peeled += int(clip_hi.sum())
            if clip_lo.any():
                lo[clip_lo, k] = c_hi
                n_peeled += int(clip_lo.sum())
    return n_peeled


# Collar radius matched to n6_local.py (Stage 1+2 + anisotropic Positivstellensatz box at 1.75 deg).
# Collar radius certified by n6_local.py (Stage 1+2 + anisotropic box |a|,|b|<=2.00, |c|<=3.25 deg).
COLLAR_DEG = float(os.environ.get("N6_COLLAR_DEG", "2.0"))

if __name__ == "__main__":
    results = {}
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "results", "n6_far.json")
    if os.path.exists(out_path):
        try:
            with open(out_path) as f:
                results = json.load(f)
        except Exception:
            results = {}

    for th, max_b, max_s in [
        (99.0, 25000, 120.0),
        (98.0, 25000, 120.0),
        (97.0, 25000, 180.0),
        (96.5, 30000, 210.0),
        (96.0002279457552, 35000, 720.0),
    ]:
        if len(sys.argv) > 1 and repr(th) not in sys.argv[1:]:
            continue
        res = solve_n6_angle(th, max_bfs_depth=45, max_bfs_boxes=max_b, max_sec=max_s, workers=8, collar_deg=COLLAR_DEG, use_g3=True, batch_size=4)
        results[str(th)] = res
        with open(out_path, "w") as f:
            json.dump(results, f, indent=2)
