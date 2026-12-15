#!/usr/bin/env python3
"""verify_tree2.py - airtight re-verification of the N=6 local certificate local25 (2.5 deg collar).

Independent of local_bnb.py / iv.py: all bounds are recomputed here in python-flint arb (128 bits, outward
rounding) from the arb enclosures in frames.pkl.  Nothing from the certificate is trusted except as a hint:

  A. frames sanity: |V0|=1, N0[a] = V0[a] x V0[a+1] (encl.), N0.e_z>0, R_D3 orthogonal, Rz(120deg) permutes V0.
     K := max|N0| * max|V0| * (1+1e-30) is the second-derivative constant (paper lemma: |d2 g| <= |N0||V0|).
  B. domain: start-box |a|,|b| bound >= 2.5 deg (true value); spin domain [-60,60] deg covered (end bins widened to
     a float >= pi/3).  Stage 1 recomputed from scratch (single + pair bin vin tests in arb, path consistency
     re-run here); its hull must lie inside the start box c-ranges.  The 1,024 task boxes are the BFS bisection
     of the start box (exact replay).
  C. per node (every node of every task): structure (2 children = float-midpoint bisection of the contracted box
     C, leaves childless, every node reached exactly once from the task root); the region B minus C removed by the
     certificate's contraction is certified infeasible: this verifier derives its own constraints and its own
     FBBT contraction C' (each removed slab justified by an arb inequality), checks C' subset C, and certifies any
     leftover sliver C' minus C by LP/Farkas or by fresh sub-bisection (no psatz allowed there).
     Leaves: vin rechecked over B; lin/lp rechecked (recorded weights) over C'; psatz: C inside the hand-off
     box H (|a|,|b| <= 2.5000001 deg, |c| <= 2.5 deg, compared exactly in arb).
  D. wedge side condition on H rechecked in arb (18 incidences).
Paper-level (not computed here): the mean-value remainder lemma, the geometry (vertex strictly inside =>
interiors meet; (a,b) reduction; spin periodicity as a symmetry of tri), LP/FBBT soundness, and the psatz
certificate on H itself (psatz.py), plus the README section 5 lemmas.

usage: verify_tree2.py frames|stage1|wedge|task T|run NW|neg|summary"""
import sys, os, json, time, math, pickle, hashlib
sys.dont_write_bytecode = True
import numpy as np
from flint import arb, ctx
ctx.prec = 128
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CERT = os.environ.get('V2_CERT', os.path.join(HERE, 'cert_W2.5_wc2.5'))
OUT = os.environ.get('V2_OUT', os.path.join(HERE, 'verify2'))
KINDS = ['split', 'psatz', 'vin', 'lin', 'fbbt', 'lp']
PI = arb.pi()
DEG = PI / 180
ZERO = arb(0)

# ------------------------------------------------------------------ frames
Fr = pickle.load(open(os.path.join(HERE, 'frames.pkl'), 'rb'))
A = lambda s: arb(s) if isinstance(s, str) else arb(s)
V0 = [[A(x) for x in v] for v in Fr['V0']]
N0 = [[A(x) for x in v] for v in Fr['N0']]
RD3 = [[[A(x) for x in r] for r in R] for R in Fr['RD3']]
INC = [tuple(int(t) for t in x) for x in Fr['inc']]

def dot(u, v): return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]
def cross(u, v): return [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]
def mm(X, Y): return [[X[i][0] * Y[0][j] + X[i][1] * Y[1][j] + X[i][2] * Y[2][j] for j in range(3)] for i in range(3)]
def mv(X, v): return [X[i][0] * v[0] + X[i][1] * v[1] + X[i][2] * v[2] for i in range(3)]
# exact right-multiplication by the generators Lx, Ly, Lz (column operations, no rounding)
def mLx(X): return [[ZERO, X[i][2], -X[i][1]] for i in range(3)]
def mLy(X): return [[-X[i][2], ZERO, X[i][0]] for i in range(3)]
def mLz(X): return [[X[i][1], -X[i][0], ZERO] for i in range(3)]
def Rx(s, c): return [[arb(1), ZERO, ZERO], [ZERO, c, -s], [ZERO, s, c]]
def Ry(s, c): return [[c, ZERO, s], [ZERO, arb(1), ZERO], [-s, ZERO, c]]
def Rz(s, c): return [[c, -s, ZERO], [s, c, ZERO], [ZERO, ZERO, arb(1)]]

def frames_check():
    out = {}
    nV = [dot(v, v) for v in V0]; nN = [dot(n, n) for n in N0]
    out['V0_unit'] = all((x - 1).abs_upper() < arb('1e-30') for x in nV)
    out['N0_is_cross'] = all(all((N0[a][t] - cross(V0[a], V0[(a + 1) % 3])[t]).abs_upper() < arb('1e-30') for t in range(3)) for a in range(3))
    out['N0_ez_pos'] = all(N0[a][2] > 0 for a in range(3))
    out['V0_same_height'] = all((V0[p][2] - V0[0][2]).abs_upper() < arb('1e-30') for p in range(3))
    ok = True
    for R in RD3:
        RtR = [[sum((R[k][i] * R[k][j] for k in range(3)), ZERO) for j in range(3)] for i in range(3)]
        ok &= all((RtR[i][j] - (1 if i == j else 0)).abs_upper() < arb('1e-30') for i in range(3) for j in range(3))
    out['RD3_orthogonal'] = bool(ok)
    s, c = (2 * PI / 3).sin(), (2 * PI / 3).cos(); Z = Rz(s, c)
    perm = []
    for p in range(3):
        w = mv(Z, V0[p]); hit = [q for q in range(3) if all((w[t] - V0[q][t]).abs_upper() < arb('1e-30') for t in range(3))]
        perm.append(hit)
    out['Rz120_permutes_V0'] = sorted(sum(perm, [])) == [0, 1, 2] and all(len(h) == 1 for h in perm)
    out['inc_count'] = len(INC)
    mN = max(n.sqrt().upper() for n in nN); mV = max(v.sqrt().upper() for v in nV)
    return out, mN * mV * (1 + arb('1e-30')) + arb('1e-30')

FCHK, KREM = frames_check()
HALFK = KREM / 2

# ------------------------------------------------------------------ helpers
def f_down(x):
    v = x.lower(); f = float(v.mid())
    while arb(f) > v: f = float(np.nextafter(f, -np.inf))
    return f
def f_up(x):
    v = x.upper(); f = float(v.mid())
    while arb(f) < v: f = float(np.nextafter(f, np.inf))
    return f

def pose(k, ang):
    """triangle k at angles ang=(a,b,c) floats: V[p], N[a], dV[q][p], dN[q][a] (arb)."""
    if k == 0:
        R = RD3[0]; return [mv(R, v) for v in V0], [mv(R, n) for n in N0], None, None
    sc = [arb(t).sin_cos() for t in ang]
    X = Rx(*sc[0]); Y = Ry(*sc[1]); Zm = Rz(*sc[2])
    RX = mm(RD3[k], X); RXY = mm(RX, Y); R = mm(RXY, Zm)
    D = [mm(mm(mLx(RX), Y), Zm), mm(mLy(RXY), Zm), mLz(R)]
    return [mv(R, v) for v in V0], [mv(R, n) for n in N0], [[mv(Dq, v) for v in V0] for Dq in D], [[mv(Dq, n) for n in N0] for Dq in D]

class Model:
    """first-order model with second-order remainder of all g_{i p j a} at the float midpoint of box (lo, hi)."""
    def __init__(s, lo, hi, tris=range(6)):
        s.lo, s.hi = list(map(float, lo)), list(map(float, hi))
        s.mid = [0.5 * (l + h) for l, h in zip(s.lo, s.hi)]
        for q in range(15): assert s.lo[q] <= s.mid[q] <= s.hi[q]
        s.amid = [arb(m) for m in s.mid]
        rad = [arb(max(s.mid[q] - s.lo[q], s.hi[q] - s.mid[q])) for q in range(15)]  # exact float ops? use arb below
        rad = [((arb(s.hi[q]) - s.amid[q])).max(s.amid[q] - arb(s.lo[q])) for q in range(15)]
        s.L1 = [ZERO] + [rad[3*k-3] + rad[3*k-2] + rad[3*k-1] for k in range(1, 6)]
        s.P = {k: pose(k, s.mid[3*k-3:3*k] if k else None) for k in tris}
        s.g = {}
    def pair(s, i, j):
        key = (i, j)
        if key in s.g: return s.g[key]
        Vi, _, dVi, _ = s.P[i]; _, Nj, _, dNj = s.P[j]
        rem = HALFK * (s.L1[i] + s.L1[j]) ** 2
        res = []
        for p in range(3):
            row = []
            for a in range(3):
                c0 = -dot(Nj[a], Vi[p]) + rem
                G = []
                if i > 0:
                    for q in range(3): G.append((3*i-3+q, -dot(Nj[a], dVi[q][p])))
                if j > 0:
                    for q in range(3): G.append((3*j-3+q, -dot(dNj[q][a], Vi[p])))
                row.append((c0, G))
            res.append(row)
        s.g[key] = res
        return res
    def deltas(s, lo, hi):
        return [arb(lo[q]) - s.amid[q] for q in range(15)], [arb(hi[q]) - s.amid[q] for q in range(15)]

def term(Gq, dl, dh): return (Gq * dl).upper().max((Gq * dh).upper())
def ubound(c0, G, dl, dh):
    t = c0
    for q, Gq in G: t = t + term(Gq, dl[q], dh[q])
    return t

TRI = [(i, j) for i in range(6) for j in range(6) if i != j]

def analyze(M, lo, hi):
    """over the region [lo,hi] (inside M's box): returns ('vin', (i,p,j)) or ('cons', list of (key, c0, G))."""
    dl, dh = M.deltas(lo, hi)
    cons = []
    for (i, j) in TRI:
        gm = M.pair(i, j)
        for p in range(3):
            pos = [a for a in range(3) if not (ubound(*gm[p][a], dl, dh) < 0)]
            if not pos: return ('vin', (i, p, j)), dl, dh
            if len(pos) == 1:
                a = pos[0]; cons.append(((i, p, j, a), gm[p][a][0], gm[p][a][1]))
    return ('cons', cons), dl, dh

def fbbt(M, cons, lo, hi, rounds=40):
    """own FBBT: every tightening is an arb-certified deduction.  Returns (empty?, lo, hi, nsteps)."""
    lo = list(lo); hi = list(hi); steps = 0
    for it in range(rounds):
        changed = False
        for key, c0, G in cons:
            dl, dh = M.deltas(lo, hi)
            T = {q: term(Gq, dl[q], dh[q]) for q, Gq in G}
            F = c0
            for q in T: F = F + T[q]
            if F < 0: return True, lo, hi, steps
            for q, Gq in G:
                if Gq.contains(0): continue
                S = F - T[q]
                b = (-S) / Gq
                if Gq > 0:
                    nl = f_down(M.amid[q] + b.lower())
                    if nl > lo[q]:
                        if nl > lo[q] + 1e-13 * (hi[q] - lo[q]) + 1e-300: changed = True
                        lo[q] = nl; steps += 1
                else:
                    nh = f_up(M.amid[q] + b.upper())
                    if nh < hi[q]:
                        if nh < hi[q] - 1e-13 * (hi[q] - lo[q]) - 1e-300: changed = True
                        hi[q] = nh; steps += 1
                if lo[q] > hi[q]: return True, lo, hi, steps
                dl, dh = M.deltas(lo, hi)
                T = {r: term(Gr, dl[r], dh[r]) for r, Gr in G}
                F = c0
                for r in T: F = F + T[r]
                if F < 0: return True, lo, hi, steps
        if not changed: break
    return False, lo, hi, steps

def comb_ok(M, cons_sel, w, lo, hi):
    """certify sum_m w_m (c0_m + G_m . delta) < 0 on [lo,hi] (w >= 0 floats) in arb."""
    dl, dh = M.deltas(lo, hi)
    c = ZERO; G = {}
    for (key, c0, Gm), wm in zip(cons_sel, w):
        if wm < 0: return False
        if wm == 0: continue
        aw = arb(wm); c = c + aw * c0
        for q, Gq in Gm: G[q] = G.get(q, ZERO) + aw * Gq
    t = c
    for q, Gq in G.items(): t = t + term(Gq, dl[q], dh[q])
    return bool(t < 0)

def lp_try(M, cons, lo, hi):
    if len(cons) < 2: return False
    from scipy.optimize import linprog
    dl, dh = M.deltas(lo, hi)
    mc = np.array([0.5 * (float(dl[q].mid()) + float(dh[q].mid())) for q in range(15)])
    rc = np.array([0.5 * (float(dh[q].mid()) - float(dl[q].mid())) for q in range(15)])
    Mn = len(cons); Gm = np.zeros((Mn, 15)); c0 = np.zeros(Mn)
    for m, (key, c, G) in enumerate(cons):
        c0[m] = float(c.mid())
        for q, Gq in G: Gm[m, q] = float(Gq.mid())
    cc = c0 + Gm @ mc
    Am = np.block([[Gm.T, -np.eye(15)], [-Gm.T, -np.eye(15)]])
    try:
        res = linprog(np.concatenate([cc, rc]), A_ub=Am, b_ub=np.zeros(30), A_eq=np.concatenate([np.ones(Mn), np.zeros(15)])[None],
                      b_eq=[1], bounds=[(0, None)] * (Mn + 15), method='highs')
    except Exception:
        return False
    if res.status != 0 or res.fun >= 0: return False
    w = np.maximum(res.x[:Mn], 0.0)
    return comb_ok(M, cons, w.tolist(), lo, hi)

def close_fresh(lo, hi, budget, stats, depth=0):
    """certify that the box [lo,hi] contains no packing using only vin / constraints / FBBT / LP on fresh models
    and bisection (no psatz).  Returns True/False; consumes budget[0]."""
    budget[0] -= 1
    if budget[0] < 0: return False
    stats['fresh_boxes'] = stats.get('fresh_boxes', 0) + 1
    M = Model(lo, hi)
    (kd, x), dl, dh = analyze(M, lo, hi)
    if kd == 'vin': return True
    empty, l2, h2, _ = fbbt(M, x, lo, hi)
    if empty: return True
    if lp_try(M, x, l2, h2): return True
    if depth > 40: return False
    q = int(np.argmax(np.array(h2) - np.array(l2))); m = 0.5 * (l2[q] + h2[q])
    if not (l2[q] < m < h2[q]): return False
    a_hi = list(h2); a_hi[q] = m; b_lo = list(l2); b_lo[q] = m
    return close_fresh(l2, a_hi, budget, stats, depth + 1) and close_fresh(b_lo, h2, budget, stats, depth + 1)

def peel(outer_lo, outer_hi, inner_lo, inner_hi):
    """boxes whose union is outer minus inner (inner may stick out; we clip)."""
    cl = list(outer_lo); ch = list(outer_hi); res = []
    for q in range(15):
        il = max(inner_lo[q], cl[q]); ih = min(inner_hi[q], ch[q])
        if il > ch[q] or ih < cl[q]:   # disjoint along q: the rest is all outside
            res.append((list(cl), list(ch), q, 0)); return res
        if il > cl[q]:
            l, h = list(cl), list(ch); h[q] = il; res.append((l, h, q, -1))
        if ih < ch[q]:
            l, h = list(cl), list(ch); l[q] = ih; res.append((l, h, q, +1))
        cl[q], ch[q] = il, ih
    return res

def certify_region(M, cons, lo, hi, stats, budget=4000):
    """region [lo,hi] inside M's box: B-model single constraint / FBBT / LP, else fresh bisection."""
    dl, dh = M.deltas(lo, hi)
    for key, c0, G in cons:
        if ubound(c0, G, dl, dh) < 0: stats['sliver_by_single'] = stats.get('sliver_by_single', 0) + 1; return True
    empty, l2, h2, _ = fbbt(M, cons, lo, hi)
    if empty: stats['sliver_by_fbbt'] = stats.get('sliver_by_fbbt', 0) + 1; return True
    if lp_try(M, cons, l2, h2): stats['sliver_by_lp'] = stats.get('sliver_by_lp', 0) + 1; return True
    ok = close_fresh(lo, hi, [budget], stats)
    stats['sliver_by_fresh' if ok else 'sliver_FAILED'] = stats.get('sliver_by_fresh' if ok else 'sliver_FAILED', 0) + 1
    return ok

H_AB = arb('2.5000001') * DEG; H_C = arb('2.5') * DEG
CIDX = [2, 5, 8, 11, 14]

def in_H(lo, hi):
    for q in range(15):
        bnd = H_C if q in CIDX else H_AB
        if not (arb(lo[q]) >= -bnd and arb(hi[q]) <= bnd): return False
    return True

def verify_node(lo, hi, clo, chi, kind, info, stats, allow_fallback=True):
    """returns (ok, note). Certifies B minus C infeasible (all kinds) and the leaf claim."""
    lo = list(map(float, lo)); hi = list(map(float, hi)); clo = list(map(float, clo)); chi = list(map(float, chi))
    if any(clo[q] < lo[q] or chi[q] > hi[q] or clo[q] > chi[q] for q in range(15)): return False, 'contracted box not inside box'
    contracted = [(q, s) for q in range(15) for s in (-1, 1) if (clo[q] > lo[q] if s < 0 else chi[q] < hi[q])]
    stats['slabs'] = stats.get('slabs', 0) + len(contracted)
    stats['slab_nodes'] = stats.get('slab_nodes', 0) + (1 if contracted else 0)
    M = Model(lo, hi)
    (kd, x), dl, dh = analyze(M, lo, hi)
    if kd == 'vin':
        # whole box B infeasible: every slab and the leaf claim hold at once
        if kind == 'vin' and tuple(info[1:]) == x: stats['vin_recorded_ok'] = stats.get('vin_recorded_ok', 0) + 1
        else: stats['box_closed_by_own_vin'] = stats.get('box_closed_by_own_vin', 0) + 1
        return True, 'vin'
    if kind == 'vin':
        stats['vin_recorded_FAILED'] = stats.get('vin_recorded_FAILED', 0) + 1
        return False, 'recorded vin not certified'
    cons = x
    empty, l2, h2, nst = fbbt(M, cons, lo, hi)
    stats['fbbt_steps'] = stats.get('fbbt_steps', 0) + nst
    if empty:
        stats['box_emptied_by_own_fbbt'] = stats.get('box_emptied_by_own_fbbt', 0) + 1
        return True, 'fbbt-empty'
    # slabs: B minus C' is certified (own FBBT); now C' minus C
    if kind in ('split', 'psatz'):
        if all(l2[q] >= clo[q] and h2[q] <= chi[q] for q in range(15)):
            stats['own_C_inside_cert_C'] = stats.get('own_C_inside_cert_C', 0) + 1
        else:
            stats['sliver_nodes'] = stats.get('sliver_nodes', 0) + 1
            for (sl, sh, q, sd) in peel(l2, h2, clo, chi):
                if not allow_fallback: return False, f'sliver q={q} side={sd} not covered by own FBBT'
                if not certify_region(M, cons, sl, sh, stats): return False, f'sliver q={q} side={sd} not certified'
        if kind == 'psatz':
            if not in_H(clo, chi): return False, 'psatz leaf outside hand-off box H'
        return True, kind
    # lin / lp / fbbt leaves: close C' (the cert's proof is over C; ours over C', B minus C' is already certified)
    keys = {k: (k, c0, G) for k, c0, G in cons}
    if kind == 'lin':
        k = tuple(info[1])
        if k in keys and ubound(keys[k][1], keys[k][2], *M.deltas(l2, h2)) < 0:
            stats['lin_recorded_ok'] = stats.get('lin_recorded_ok', 0) + 1; return True, 'lin'
    elif kind == 'lp':
        ids = [tuple(t) for t in info[1]]; w = list(info[2])
        if all(k in keys for k in ids) and comb_ok(M, [keys[k] for k in ids], w, l2, h2):
            stats['lp_recorded_ok'] = stats.get('lp_recorded_ok', 0) + 1; return True, 'lp'
    stats['leaf_recorded_proof_FAILED'] = stats.get('leaf_recorded_proof_FAILED', 0) + 1
    if not allow_fallback: return False, f'recorded {kind} proof not certified'
    if lp_try(M, cons, l2, h2) or close_fresh(l2, h2, [4000], stats):
        stats['leaf_rescued'] = stats.get('leaf_rescued', 0) + 1; return True, kind + '-rescued'
    return False, f'{kind} leaf not certified'

# ------------------------------------------------------------------ tasks
def bisect_list(lo, hi):
    q = int(np.argmax(np.asarray(hi) - np.asarray(lo))); m = 0.5 * (lo[q] + hi[q])
    l1, h1 = lo.copy(), hi.copy(); h1[q] = m; l2, h2 = lo.copy(), hi.copy(); l2[q] = m
    return (l1, h1), (l2, h2)

CHUNK = 4000
def run_task(t, cert=CERT, out=OUT, allow_fallback=True, write=True, a0=0):
    if isinstance(t, tuple): t, a0 = t
    fn = f'{out}/tasks/t{t:05d}_{a0:06d}.json'
    if write and os.path.exists(fn): return json.load(open(fn))
    t0 = time.time()
    top = pickle.load(open(f'{cert}/top.pkl', 'rb'))
    tlo, thi = top['boxes'][t]
    Z = np.load(f'{cert}/t{t:05d}.npz'); info = pickle.load(open(f'{cert}/t{t:05d}_info.pkl', 'rb'))
    lo, hi, clo, chi, par, kind = Z['lo'], Z['hi'], Z['clo'], Z['chi'], Z['parent'], Z['kind']
    n = len(kind); fails = []; b0 = min(n, a0 + CHUNK); stats = {'nodes': b0 - a0, 'range': [a0, b0], 'task_nodes': n}
    kc = {}
    for k in kind[a0:b0]: kc[KINDS[k]] = kc.get(KINDS[k], 0) + 1
    stats['kinds'] = kc
    # structure: unique root = task box, children = bisection of contracted box, every node reached once
    roots = [k for k in range(n) if par[k] == -1] if a0 == 0 else []
    if a0 == 0: stats['structure_checked'] = True
    if a0 == 0 and (len(roots) != 1 or not (np.array_equal(lo[roots[0]], tlo) and np.array_equal(hi[roots[0]], thi))): fails.append(('root', -1))
    ch = {}
    for c in range(n):
        if par[c] >= 0:
            if not (0 <= par[c] < n): fails.append(('parent-index', c)); continue
            ch.setdefault(int(par[c]), []).append(c)
    seen = np.zeros(n, bool); stack = roots[:1]
    while stack:
        k = stack.pop()
        if seen[k]: fails.append(('revisit', k)); continue
        seen[k] = True
        kd = KINDS[kind[k]]
        cs = ch.get(k, [])
        if kd == 'split':
            if len(cs) != 2: fails.append(('split-children', k)); continue
            (a1, b1), (a2, b2) = bisect_list(clo[k].copy(), chi[k].copy())
            x, y = cs
            okb = (np.array_equal(lo[x], a1) and np.array_equal(hi[x], b1) and np.array_equal(lo[y], a2) and np.array_equal(hi[y], b2)) or \
                  (np.array_equal(lo[y], a1) and np.array_equal(hi[y], b1) and np.array_equal(lo[x], a2) and np.array_equal(hi[x], b2))
            if not okb: fails.append(('bisection', k))
            stack += cs
        elif cs: fails.append(('leaf-has-children', k))
    if a0 == 0 and not seen.all(): fails.append(('unreached', int((~seen).sum())))
    for k in range(a0, b0):
        ok, note = verify_node(lo[k], hi[k], clo[k], chi[k], KINDS[kind[k]], info[k], stats, allow_fallback)
        if not ok: fails.append((note, k))
    res = dict(task=t, ok=not fails, fails=[list(map(str, f)) for f in fails[:50]], nfails=len(fails), seconds=round(time.time() - t0, 2), **stats)
    if write:
        tmp = fn + '.tmp'; json.dump(res, open(tmp, 'w')); os.replace(tmp, fn)
    return res

# ------------------------------------------------------------------ stage 1 + domain
def stage1_check():
    t0 = time.time()
    top = pickle.load(open(f'{CERT}/top.pkl', 'rb')); slo, shi = top['start']
    S = np.load(f'{CERT}/stage1.npz'); edges = S['edges'].astype(float).copy()
    Mc = len(edges) - 1
    out = {}
    W = float(shi[0])
    out['start_ab_symmetric_equal'] = all(slo[3*k-3+t] == -W and shi[3*k-3+t] == W for k in range(1, 6) for t in range(2))
    out['start_ab_ge_2.5deg'] = bool(arb(W) >= arb('2.5') * DEG)
    c0 = float(np.nextafter(-edges[0], np.inf)) if not (arb(-edges[0]) >= PI / 3) else float(-edges[0])
    out['cert_c_end_ge_pi/3'] = bool(arb(-edges[0]) >= PI / 3 and arb(edges[-1]) >= PI / 3)
    edges[0] = -c0; edges[-1] = c0
    out['verifier_c_end_ge_pi/3'] = bool(arb(c0) >= PI / 3)
    out['edges_increasing'] = bool((np.diff(edges) > 0).all())
    # per triangle per bin: model at (0, 0, cmid), radii (W, W, half-bin)
    P = {}; L1 = {}
    for k in range(1, 6):
        for t in range(Mc):
            cm = 0.5 * (edges[t] + edges[t + 1])
            P[k, t] = pose(k, (0.0, 0.0, cm))
            rc = (arb(edges[t + 1]) - arb(cm)).max(arb(cm) - arb(edges[t]))
            L1[k, t] = (arb(W), arb(W), rc)
    P0 = pose(0, None)
    def vin(Pi, Li, Pj, Lj, i, j):   # some vertex of T_i strictly inside T_j on the whole bin box
        Vi, _, dVi, _ = Pi; _, Nj, _, dNj = Pj
        s = (sum(Li, ZERO) if Li else ZERO) + (sum(Lj, ZERO) if Lj else ZERO)
        rem = HALFK * s * s
        for p in range(3):
            allneg = True
            for a in range(3):
                u = -dot(Nj[a], Vi[p]) + rem
                if Li:
                    for q in range(3): u = u + (dot(Nj[a], dVi[q][p])).abs_upper() * Li[q]
                if Lj:
                    for q in range(3): u = u + (dot(dNj[q][a], Vi[p])).abs_upper() * Lj[q]
                if not (u < 0): allneg = False; break
            if allneg: return True
        return False
    single = np.ones((6, Mc), bool)
    for k in range(1, 6):
        for t in range(Mc):
            if vin(P0, None, P[k, t], L1[k, t], 0, k) or vin(P[k, t], L1[k, t], P0, None, k, 0): single[k, t] = False
    return dict(out=out, single=single, P=P, L1=L1, vin=vin, Mc=Mc, edges=edges, W=W, slo=slo, shi=shi, t0=t0)

def stage1_pair(i, j, ctx_):
    Mc = ctx_['Mc']; P, L1, vin, single = ctx_['P'], ctx_['L1'], ctx_['vin'], ctx_['single']
    ok = np.zeros((Mc, Mc), bool)
    for s in range(Mc):
        if not single[i, s]: continue
        for t in range(Mc):
            if not single[j, t]: continue
            ok[s, t] = not (vin(P[i, s], L1[i, s], P[j, t], L1[j, t], i, j) or vin(P[j, t], L1[j, t], P[i, s], L1[i, s], j, i))
    return ok

_CTX = None
def _pair_worker(ij):
    global _CTX
    if _CTX is None: _CTX = stage1_check()
    return ij, stage1_pair(ij[0], ij[1], _CTX)

def stage1_main(nw):
    import multiprocessing as mp_
    ctx_ = stage1_check()
    pairs = [(i, j) for i in range(1, 6) for j in range(i + 1, 6)]
    Mp = {}
    with mp_.Pool(nw) as pool:
        for (i, j), ok in pool.imap_unordered(_pair_worker, pairs):
            Mp[i, j] = ok; Mp[j, i] = ok.T.copy()
    masks = ctx_['single'].copy()
    # path consistency (independent re-implementation, iterate to a fixed point)
    for it in range(1000):
        changed = False
        for i in range(1, 6):
            for j in range(1, 6):
                if i == j: continue
                for k in range(1, 6):
                    if k in (i, j): continue
                    new = Mp[i, j] & ((Mp[i, k].astype(np.int64) @ Mp[k, j].astype(np.int64)) > 0)
                    if (new != Mp[i, j]).any(): Mp[i, j] = new; Mp[j, i] = new.T.copy(); changed = True
                nm = masks[i] & Mp[i, j].any(1)
                if (nm != masks[i]).any(): masks[i] = nm; changed = True
                Mp[i, j] = Mp[i, j] & masks[i][:, None]; Mp[j, i] = Mp[i, j].T.copy()
        if not changed: break
    edges = ctx_['edges']; slo, shi = ctx_['slo'], ctx_['shi']
    hull = {}; inside = True
    for k in range(1, 6):
        idx = np.nonzero(masks[k])[0]
        if len(idx) == 0: hull[k] = None; continue
        hl, hh = float(edges[idx[0]]), float(edges[idx[-1] + 1])
        hull[k] = [hl, hh]
        inside &= bool(slo[3*k-1] <= hl and hh <= shi[3*k-1])
    S = np.load(f'{CERT}/stage1.npz')
    res = dict(ctx_['out'], masks_surviving={k: int(masks[k].sum()) for k in range(1, 6)},
               cert_masks_surviving={k: int(S['masks'][k].sum()) for k in range(1, 6)},
               hull_deg={k: [math.degrees(v[0]), math.degrees(v[1])] if v else None for k, v in hull.items()},
               start_c_deg={k: [math.degrees(slo[3*k-1]), math.degrees(shi[3*k-1])] for k in range(1, 6)},
               hull_inside_start_box=bool(inside), pc_iterations=it + 1, seconds=round(time.time() - ctx_['t0'], 1))
    # top bisection replay (task partition covers the start box)
    top = pickle.load(open(f'{CERT}/top.pkl', 'rb'))
    bx = [(np.array(slo, float), np.array(shi, float))]
    while len(bx) < len(top['boxes']):
        b = bx.pop(0); a1, a2 = bisect_list(b[0].copy(), b[1].copy()); bx += [a1, a2]
    res['tasks'] = len(top['boxes'])
    res['top_replay_matches'] = bool(all(np.array_equal(a[0], b[0]) and np.array_equal(a[1], b[1]) for a, b in zip(bx, top['boxes'])))
    res['ok'] = bool(res['start_ab_ge_2.5deg'] and res['start_ab_symmetric_equal'] and res['verifier_c_end_ge_pi/3'] and res['edges_increasing']
                     and inside and res['top_replay_matches'])
    return res

def wedge_main():
    """on H, for each incidence (i,p,j,a): vertex p of T_i strictly inside the other two edge half-spaces of T_j."""
    t0 = time.time(); det = []; ok = True
    for (i, p, j, a) in INC:
        stack = [(H_AB, H_C, 0)]; nb = 0; worst = None
        # one box (mid 0) with |G| rad bound; bisection over the c-variables only if needed (not needed in practice)
        Pi = pose(i, (0.0, 0.0, 0.0)) if i else pose(0, None); Pj = pose(j, (0.0, 0.0, 0.0)) if j else pose(0, None)
        Li = [H_AB, H_AB, H_C] if i else None; Lj = [H_AB, H_AB, H_C] if j else None
        Vi, _, dVi, _ = Pi; _, Nj, _, dNj = Pj
        s = (sum(Li, ZERO) if Li else ZERO) + (sum(Lj, ZERO) if Lj else ZERO); rem = HALFK * s * s
        for a2 in range(3):
            if a2 == a: continue
            u = -dot(Nj[a2], Vi[p]) + rem
            if Li:
                for q in range(3): u = u + dot(Nj[a2], dVi[q][p]).abs_upper() * Li[q]
            if Lj:
                for q in range(3): u = u + dot(dNj[q][a2], Vi[p]).abs_upper() * Lj[q]
            uu = float(u.upper().mid())
            worst = uu if worst is None else max(worst, uu)
            if not (u < 0): ok = False
        det.append(dict(inc=[i, p, j, a], max_ub=worst))
    return dict(ok=ok, incidences=len(INC), max_ub=max(d['max_ub'] for d in det), detail=det, seconds=round(time.time() - t0, 2))

def sha(fn): return hashlib.sha256(open(fn, 'rb').read()).hexdigest()

if __name__ == '__main__':
    cmd = sys.argv[1]
    os.makedirs(f'{OUT}/tasks', exist_ok=True)
    if cmd == 'frames':
        print(json.dumps(dict(FCHK, K=str(KREM)), indent=1))
    elif cmd == 'stage1':
        r = stage1_main(int(sys.argv[2]) if len(sys.argv) > 2 else 4)
        r['frames'] = FCHK; r['K'] = str(KREM)
        json.dump(r, open(f'{OUT}/stage1_domain.json', 'w'), indent=1); print(json.dumps(r, indent=1))
    elif cmd == 'wedge':
        r = wedge_main(); json.dump(r, open(f'{OUT}/wedge.json', 'w'), indent=1); print(r['ok'], r['max_ub'], r['seconds'])
    elif cmd == 'task':
        r = run_task(int(sys.argv[2]), write=len(sys.argv) < 4, a0=int(os.environ.get('V2_A0', '0'))); print(json.dumps(r))
    elif cmd == 'run':
        import multiprocessing as mp_
        nw = int(sys.argv[2]); ntask = len(pickle.load(open(f'{CERT}/top.pkl', 'rb'))['boxes'])
        units = []
        for t in range(ntask):
            n = len(np.load(f'{CERT}/t{t:05d}.npz')['kind'])
            units += [(t, a) for a in range(0, n, CHUNK)]
        json.dump(units, open(f'{OUT}/units.json', 'w'))
        todo = [u for u in units if not os.path.exists(f'{OUT}/tasks/t{u[0]:05d}_{u[1]:06d}.json')]
        todo.sort(key=lambda u: -os.path.getsize(f'{CERT}/t{u[0]:05d}.npz'))
        print(time.strftime('%F %T'), 'todo', len(todo), flush=True)
        done = 0; t0 = time.time()
        with mp_.Pool(nw, maxtasksperchild=50) as pool:
            for r in pool.imap_unordered(run_task, todo):
                done += 1
                if not r['ok']: print('TASK FAIL', r['task'], r['fails'][:3], flush=True)
                if done % 16 == 0 or done == len(todo): print(time.strftime('%F %T'), done, '/', len(todo), round(time.time() - t0), 's', flush=True)
        print('RUN DONE', flush=True)
    elif cmd == 'summary':
        units = json.load(open(f'{OUT}/units.json'))
        tot = {}; kinds = {}; fails = []; missing = []; secs = 0.0; tasks_struct = 0
        for t, a in units:
            fn = f'{OUT}/tasks/t{t:05d}_{a:06d}.json'
            if not os.path.exists(fn): missing.append([t, a]); continue
            r = json.load(open(fn)); secs += r['seconds']
            if a == 0 and r.get('structure_checked'): tasks_struct += 1
            if not r['ok']: fails.append([t, a, r['fails'][:5]])
            for k, v in r.items():
                if isinstance(v, int) and not isinstance(v, bool) and k not in ('task', 'task_nodes', 'nfails'): tot[k] = tot.get(k, 0) + v
                if k == 'nfails': tot['node_or_structure_failures'] = tot.get('node_or_structure_failures', 0) + v
            for k, v in r['kinds'].items(): kinds[k] = kinds.get(k, 0) + v
        S = dict(units=len(units), missing=len(missing), tasks_structure_checked=tasks_struct, kinds=kinds, totals=tot, failures=fails[:50],
                 nfail_units=len(fails), core_seconds=round(secs, 1))
        for extra in ('stage1_domain.json', 'wedge.json'):
            if os.path.exists(f'{OUT}/{extra}'): S[extra] = json.load(open(f'{OUT}/{extra}')).get('ok')
        S['ALL_OK'] = bool(not missing and not fails and tasks_struct == 1024 and S.get('stage1_domain.json') and S.get('wedge.json'))
        S['verifier_sha256'] = sha(os.path.abspath(__file__))
        json.dump(S, open(f'{OUT}/summary.json', 'w'), indent=1); print(json.dumps(S, indent=1))
