#!/usr/bin/env python3
"""local_bnb.py - rigorous interval versions of n6_local.py's side checks, Stage 1 and Stage 2.

Frame: T_0 = R_D3[0] tri(theta*) fixed; T_k = R_D3[k] Rx(a_k) Ry(b_k) Rz(c_k) tri(theta*), k = 1..5,
x = (a_1,b_1,c_1, ..., a_5,b_5,c_5).  Collar box: |a_k|, |b_k| <= W, c_k in [-60, 60] deg.

g_{ipja}(x) = -det(v_{j,a}, v_{j,a+1}, v_{i,p}) = -N_j[a] . V_i[p]  (< 0 for all three a  <=>  vertex p of T_i is in
the open interior of T_j, which makes the open interiors of T_i and T_j intersect).

Box bound used everywhere: g(x) <= g(mid) + grad g(mid) . (x - mid) + 1/2 sin_a (L1_i + L1_j)^2, where L1_k is the
L1 norm of the half-widths of triangle k's three angles (each derivative of Rx Ry Rz inserts a norm-1 generator;
|N0| = sin_a, |V0| = 1).  g(mid), grad g(mid): midpoint-radius intervals (iv.py)."""
import sys, os, json, time, math, pickle
sys.dont_write_bytecode = True
import numpy as np
from iv import MR, ein, sincos, rot, load_frames, U, TINY, INF
Fr = load_frames()
V0, N0, RD3, SINA = Fr['V0'], Fr['N0'], Fr['RD3'], Fr['sin_a']
SIN_A_UB = float(SINA.ub()[0])
INC = Fr['inc']
Lx = np.array([[0., 0, 0], [0, 0, -1], [0, 1, 0]]); Ly = np.array([[0., 0, 1], [0, 0, 0], [-1, 0, 0]]); Lz = np.array([[0., -1, 0], [1, 0, 0], [0, 0, 0]])
RD3k = [RD3[k] for k in range(6)]

def exact_mul_right(A, G):   # A MR (n,3,3) times exact signed-permutation-like integer matrix G: exact
    return MR(A.m @ G, A.r @ np.abs(G))

def poses(mid):
    """mid: (n,15) float.  Returns V (n,6,3,3)[k,p,:], N (n,6,3,3)[k,a,:], dV (n,6,3,3,3)[k,q,p,:], dN likewise (MR)."""
    n = mid.shape[0]
    s, c = sincos(mid)
    Vm = np.zeros((n, 6, 3, 3)); Vr = np.zeros_like(Vm); Nm = np.zeros_like(Vm); Nr = np.zeros_like(Vm)
    dVm = np.zeros((n, 6, 3, 3, 3)); dVr = np.zeros_like(dVm); dNm = np.zeros_like(dVm); dNr = np.zeros_like(dVm)
    R0 = RD3k[0]
    v0 = ein('xy,py->px', R0, V0); n0 = ein('xy,ay->ax', R0, N0)
    Vm[:, 0] = v0.m; Vr[:, 0] = v0.r; Nm[:, 0] = n0.m; Nr[:, 0] = n0.r
    for k in range(1, 6):
        X = rot('x', s[:, 3*k-3], c[:, 3*k-3]); Y = rot('y', s[:, 3*k-2], c[:, 3*k-2]); Z = rot('z', s[:, 3*k-1], c[:, 3*k-1])
        RX = ein('ab,nbc->nac', RD3k[k], X)
        RXY = ein('nab,nbc->nac', RX, Y)
        R = ein('nab,nbc->nac', RXY, Z)
        d0 = ein('nab,nbc->nac', ein('nab,nbc->nac', exact_mul_right(RX, Lx), Y), Z)
        d1 = ein('nab,nbc->nac', exact_mul_right(RXY, Ly), Z)
        d2 = exact_mul_right(R, Lz)
        for (dst_m, dst_r, src) in ((Vm, Vr, ein('nxy,py->npx', R, V0)), (Nm, Nr, ein('nxy,ay->nax', R, N0))):
            dst_m[:, k] = src.m; dst_r[:, k] = src.r
        for q, D in enumerate((d0, d1, d2)):
            a = ein('nxy,py->npx', D, V0); b = ein('nxy,ay->nax', D, N0)
            dVm[:, k, q] = a.m; dVr[:, k, q] = a.r; dNm[:, k, q] = b.m; dNr[:, k, q] = b.r
    return MR(Vm, Vr), MR(Nm, Nr), MR(dVm, dVr), MR(dNm, dNr)

TRI = [(i, j) for i in range(6) for j in range(6) if i != j]

def pair_model(V, N, dV, dN, i, j):
    """gv (n,3p,3a) and grad (n,3p,3a,15) intervals for g_{i p j a} at the midpoints."""
    gv = -ein('nax,npx->npa', N[:, j], V[:, i])
    n = gv.m.shape[0]; Gm = np.zeros((n, 3, 3, 15)); Gr = np.zeros_like(Gm)
    if i > 0:
        t = -ein('nax,nqpx->npaq', N[:, j], dV[:, i]); Gm[..., 3*i-3:3*i] += t.m; Gr[..., 3*i-3:3*i] += t.r
    if j > 0:
        t = -ein('nqax,npx->npaq', dN[:, j], V[:, i]); Gm[..., 3*j-3:3*j] += t.m; Gr[..., 3*j-3:3*j] += t.r
    return gv, MR(Gm, Gr)

def halfwidths(lo, hi):
    mid = 0.5 * (lo + hi)
    dl = np.nextafter(lo - mid, -np.inf); dh = np.nextafter(hi - mid, np.inf)    # x - mid in [dl, dh]
    rad = np.maximum(-dl, dh)
    return mid, dl, dh, rad

def rem_ub(rad, i, j):
    L = np.zeros(rad.shape[0])
    for k in (i, j):
        if k > 0: L = L + rad[:, 3*k-3:3*k].sum(1)
    return 0.5 * SIN_A_UB * (L * L) * (1 + 1e-12) + TINY

# ------------------------------------------------------------------ wedge (side) check for the 18 incidences
def wedge_check(W_deg, wc_deg, depth_limit=12):
    """For each incidence (i,p,j,a): on |a_k|,|b_k| <= W, |c_k| <= wc (k in {i,j}), the vertex p of T_i is strictly
    inside the two OTHER edge half-spaces of T_j (their g < 0).  Then a packing has g_{ipja} >= 0."""
    W, wc = math.radians(W_deg), math.radians(wc_deg)
    res = []; total_boxes = 0
    for (i, p, j, a) in INC:
        others = [x for x in range(3) if x != a]
        lo = np.zeros(15); hi = np.zeros(15)
        for k in (i, j):
            if k > 0: lo[3*k-3:3*k] = [-W, -W, -wc]; hi[3*k-3:3*k] = [W, W, wc]
        stack = [(lo[None], hi[None])]; worst = -np.inf; nb = 0
        while stack:
            L, H = stack.pop(); nb += len(L)
            mid, dl, dh, rad = halfwidths(L, H)
            V, N, dV, dN = poses(mid)
            gv, G = pair_model(V, N, dV, dN, i, j)
            span = np.einsum('npaq,nq->npa', G.abs_ub(), rad)
            ub = gv.ub() + span + rem_ub(rad, i, j)[:, None, None]
            u = ub[:, p, others].max(1)
            bad = u >= 0
            worst = max(worst, float(u[~bad].max()) if (~bad).any() else worst)
            if bad.any():
                L, H = L[bad], H[bad]
                if np.log2(1 / (H - L + 1e-300).max(1)).min() > depth_limit + 6: raise RuntimeError('wedge check failed')
                w = H - L; q = w.argmax(1); idx = np.arange(len(L)); m = 0.5 * (L[idx, q] + H[idx, q])
                L2, H2 = L.copy(), H.copy(); H[idx, q] = m; L2[idx, q] = m
                stack.append((np.concatenate([L, L2]), np.concatenate([H, H2])))
        res.append(dict(inc=[int(i), int(p), int(j), int(a)], boxes=nb, max_ub_other_edges=worst))
        total_boxes += nb
    return res, total_boxes

# ------------------------------------------------------------------ Stage 1: spin bins + path consistency
def stage1(W_deg=2.5, Mc=256, c_deg=60.0):
    """Masks over Mc spin bins per triangle k = 1..5 (a_k, b_k unsplit in [-W, W]).  A bin (or bin pair) is removed
    when some vertex is certified strictly inside another triangle on the whole bin box.  Then 3-clique path
    consistency.  Every removal is a sound deduction; returns c-ranges (outward) and the masks."""
    W, c0 = math.radians(W_deg), math.radians(c_deg)
    edges = np.linspace(-c0, c0, Mc + 1)
    edges[0], edges[-1] = -c0, c0
    lo_c, hi_c = edges[:-1], edges[1:]
    def boxes_for(k, ks=None):
        pass
    # single-triangle boxes: triangle k in bin t, others at reference (irrelevant)
    masks = np.ones((6, Mc), bool)
    # vs T0: model only depends on x_k
    for k in range(1, 6):
        lo = np.zeros((Mc, 15)); hi = np.zeros((Mc, 15))
        lo[:, 3*k-3] = -W; hi[:, 3*k-3] = W; lo[:, 3*k-2] = -W; hi[:, 3*k-2] = W; lo[:, 3*k-1] = lo_c; hi[:, 3*k-1] = hi_c
        mid, dl, dh, rad = halfwidths(lo, hi)
        V, N, dV, dN = poses(mid)
        ok = np.ones(Mc, bool)
        for (i, j) in ((0, k), (k, 0)):
            gv, G = pair_model(V, N, dV, dN, i, j)
            ub = gv.ub() + np.einsum('npaq,nq->npa', G.abs_ub(), rad) + rem_ub(rad, i, j)[:, None, None]
            ok &= ~(ub < 0).all(2).any(1)
        masks[k] = ok
    Mp = {}
    for i in range(1, 6):
        for j in range(i + 1, 6):
            lo = np.zeros((Mc, Mc, 15)); hi = np.zeros((Mc, Mc, 15))
            for k, ax in ((i, 0), (j, 1)):
                lo[..., 3*k-3] = -W; hi[..., 3*k-3] = W; lo[..., 3*k-2] = -W; hi[..., 3*k-2] = W
                cl = lo_c[:, None] if ax == 0 else lo_c[None, :]; ch = hi_c[:, None] if ax == 0 else hi_c[None, :]
                lo[..., 3*k-1] = cl; hi[..., 3*k-1] = ch
            lo = lo.reshape(-1, 15); hi = hi.reshape(-1, 15)
            ok = np.ones(Mc * Mc, bool)
            for s0 in range(0, Mc * Mc, 8192):
                sl = slice(s0, s0 + 8192)
                mid, dl, dh, rad = halfwidths(lo[sl], hi[sl])
                V, N, dV, dN = poses(mid)
                for (a_, b_) in ((i, j), (j, i)):
                    gv, G = pair_model(V, N, dV, dN, a_, b_)
                    ub = gv.ub() + np.einsum('npaq,nq->npa', G.abs_ub(), rad) + rem_ub(rad, a_, b_)[:, None, None]
                    ok[sl] &= ~(ub < 0).all(2).any(1)
            ok = ok.reshape(Mc, Mc) & masks[i][:, None] & masks[j][None, :]
            Mp[(i, j)] = ok; Mp[(j, i)] = ok.T
    for _ in range(50):
        changed = False
        for i in range(1, 6):
            for j in range(i + 1, 6):
                for k in range(1, 6):
                    if k in (i, j): continue
                    new = Mp[(i, j)] & ((Mp[(i, k)].astype(np.int32) @ Mp[(k, j)].astype(np.int32)) > 0)
                    if not np.array_equal(new, Mp[(i, j)]): Mp[(i, j)] = new; Mp[(j, i)] = new.T; changed = True
        for i in range(1, 6):
            for j in range(1, 6):
                if i != j:
                    nm = masks[i] & Mp[(i, j)].any(1)
                    if not np.array_equal(nm, masks[i]): masks[i] = nm; changed = True
        if not changed: break
    ranges = {}
    for k in range(1, 6):
        idx = np.nonzero(masks[k])[0]
        # the surviving set may be non-contiguous; we use its hull (sound)
        ranges[k] = (float(lo_c[idx[0]]), float(hi_c[idx[-1]])) if len(idx) else None
    return ranges, masks, Mp, edges

# ------------------------------------------------------------------ Stage 2: joint 15-D branch and bound
from scipy.optimize import linprog
def process(lo, hi, want_record=True):
    """Returns keep mask, contracted (lo, hi), and per-box records (closure reason)."""
    n = len(lo); keep = np.ones(n, bool); why = [None] * n
    mid, dl, dh, rad = halfwidths(lo, hi)
    V, N, dV, dN = poses(mid)
    cons = [[] for _ in range(n)]
    for (i, j) in TRI:
        gv, G = pair_model(V, N, dV, dN, i, j)
        Gabs = G.abs_ub()
        rem = rem_ub(rad, i, j)
        ub = gv.ub() + np.einsum('npaq,nq->npa', Gabs, rad) + rem[:, None, None]
        pos = ub >= 0; cnt = pos.sum(2)
        inside = (cnt == 0)
        for b, p in zip(*np.nonzero(inside)):
            if keep[b]: keep[b] = False; why[b] = ('vin', int(i), int(p), int(j))
        for b, p in zip(*np.nonzero(cnt == 1)):
            if not keep[b]: continue
            a = int(np.argmax(pos[b, p]))
            # g <= gv_ub + Gm . delta + sum Gr |delta| + rem  ->  c0 + Gm . delta >= 0 at a packing
            c0 = float(gv.ub()[b, p, a]) + float(rem[b]) + float(np.dot(G.r[b, p, a], rad[b])) * INF * (1 + 1e-12) + TINY
            cons[b].append((c0, G.m[b, p, a].copy(), (int(i), int(p), int(j), a)))
    newlo = lo.copy(); newhi = hi.copy()
    for b in np.nonzero(keep)[0]:
        if not cons[b]: continue
        c0 = np.array([c for c, _, _ in cons[b]]); Gm = np.array([g for _, g, _ in cons[b]])
        l = dl[b].copy(); h = dh[b].copy(); dead = False; reason = None
        def maxlin(m_):
            t = np.maximum(Gm[m_] * l, Gm[m_] * h)
            return c0[m_] + t.sum() + 1e-15 * (np.abs(t).sum() + abs(c0[m_])) + TINY
        for it in range(4):
            ch = False
            for m_ in range(len(c0)):
                mx = maxlin(m_)
                if mx < 0: dead = True; reason = ('lin', cons[b][m_][2]); break
                for q in np.nonzero(np.abs(Gm[m_]) > 1e-12)[0]:
                    tq = max(Gm[m_, q] * l[q], Gm[m_, q] * h[q])
                    rest = maxlin(m_) - tq + 1e-15 * abs(tq)
                    bnd = -rest / Gm[m_, q]
                    if Gm[m_, q] > 0:
                        bnd = bnd - 4 * U * abs(bnd) - TINY
                        if bnd > l[q] + 1e-12: l[q] = bnd; ch = True
                    else:
                        bnd = bnd + 4 * U * abs(bnd) + TINY
                        if bnd < h[q] - 1e-12: h[q] = bnd; ch = True
                    if l[q] > h[q]: dead = True; reason = ('fbbt', cons[b][m_][2], int(q)); break
                if dead: break
            if dead or not ch: break
        if not dead and len(c0) >= 2:
            mc = 0.5 * (l + h); rc = 0.5 * (h - l); M = len(c0)
            cc = c0 + Gm @ mc
            A = np.block([[Gm.T, -np.eye(15)], [-Gm.T, -np.eye(15)]])
            res = linprog(np.concatenate([cc, rc]), A_ub=A, b_ub=np.zeros(30),
                          A_eq=np.concatenate([np.ones(M), np.zeros(15)])[None], b_eq=[1],
                          bounds=[(0, None)] * (M + 15), method='highs')
            if res.status == 0 and res.fun < -1e-12:
                w = np.maximum(res.x[:M], 0.0)
                # rigorous: sum_m w_m (c0_m + Gm_m . delta) over delta in [l, h] must be < 0
                S = float(w @ c0); S += 1e-15 * float(np.abs(w) @ np.abs(c0)) * 4 + TINY
                g = Gm.T @ w; ge = 16 * U * (np.abs(Gm).T @ w) + TINY
                tmax = np.maximum(g * l, g * h) + ge * np.maximum(np.abs(l), np.abs(h))
                val = S + tmax.sum() + 1e-15 * np.abs(tmax).sum() * 4
                if val < 0: dead = True; reason = ('lp', [cons[b][k][2] for k in range(M) if w[k] > 0], w[w > 0].tolist())
        if dead: keep[b] = False; why[b] = reason
        if not (dead and reason[0] == 'fbbt'):
            # record the FBBT-contracted box also for closed leaves (the 'lin'/'lp' proof is over this box)
            newlo[b] = np.nextafter(mid[b] + l, -np.inf); newhi[b] = np.nextafter(mid[b] + h, np.inf)
            newlo[b] = np.maximum(newlo[b], lo[b]); newhi[b] = np.minimum(newhi[b], hi[b])
    return keep, newlo, newhi, why

def stage2_run(lo0, hi0, wc_rad, budget=10**8, rec=None):
    """DFS branch and bound from the boxes (lo0, hi0).  Boxes with every |c_k| <= wc go to the Psatz box.
    rec: list collecting (lo, hi, parent, kind, info) records (pre-contraction box, contracted box)."""
    cidx = np.arange(2, 15, 3)
    stack = [(lo0, hi0, np.full(len(lo0), -1))]; proc = 0; ncert = 0; stats = dict(vin=0, lin=0, fbbt=0, lp=0, psatz=0, split=0)
    while stack:
        L, H, par = stack.pop(); proc += len(L)
        if proc > budget: return dict(complete=False, processed=proc)
        k, L2, H2, why = process(L, H)
        ids = np.arange(len(L))
        if rec is not None:
            base = len(rec['kind'])
        for b in range(len(L)):
            if not k[b]:
                stats[why[b][0]] += 1
        inside = k & (L2[:, cidx] >= -wc_rad).all(1) & (H2[:, cidx] <= wc_rad).all(1)
        stats['psatz'] += int(inside.sum())
        live = k & ~inside
        if rec is not None:
            for b in range(len(L)):
                kind = why[b][0] if not k[b] else ('psatz' if inside[b] else 'split')
                rec['lo'].append(L[b]); rec['hi'].append(H[b]); rec['clo'].append(L2[b]); rec['chi'].append(H2[b])
                rec['parent'].append(int(par[b])); rec['kind'].append(kind); rec['info'].append(why[b])
        if not live.any(): continue
        Ll, Hl = L2[live], H2[live]
        myid = (base + np.nonzero(live)[0]) if rec is not None else np.full(live.sum(), -1)
        Wd = Hl - Ll; q = Wd.argmax(1); idx = np.arange(len(Ll)); m = 0.5 * (Ll[idx, q] + Hl[idx, q])
        stats['split'] += len(Ll)
        La, Ha = Ll.copy(), Hl.copy(); Lb, Hb = Ll.copy(), Hl.copy(); Ha[idx, q] = m; Lb[idx, q] = m
        stack.append((np.concatenate([La, Lb]), np.concatenate([Ha, Hb]), np.concatenate([myid, myid])))
    return dict(complete=True, processed=proc, **stats)
