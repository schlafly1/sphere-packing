#!/usr/bin/env python3
"""verify_tree.py - checks of the Stage 2 certificate files in cert/.
1. Structure: the top boxes (cert/top.pkl) are covered by the top tree; within each worker file every 'split' node's
   contracted box is the union of its two children (bisection of the widest coordinate at the float midpoint),
   contracted boxes lie inside their boxes, and every node is a leaf (closed or psatz) or split.
2. Psatz leaves: contracted box inside |c_k| <= wc and |a_k|,|b_k| <= W.
3. Independent recheck of a random sample of 'vin' and 'lp' leaves with mpmath interval arithmetic (mpmath.iv,
   60 digits), a separate implementation of the same mean-value bound."""
import sys, glob, pickle, json, math, random
sys.dont_write_bytecode = True
import numpy as np
from mpmath import iv, mp
iv.dps = 60
KINDS = ['split', 'psatz', 'vin', 'lin', 'fbbt', 'lp']
W_deg, wc_deg, nsample = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
W = math.radians(W_deg + 1e-7); wc = math.radians(wc_deg)  # Psatz box is certified at 2.5000001 deg in a,b
D = sys.argv[4] if len(sys.argv) > 4 else f'cert_W{W_deg}_wc{wc_deg}'
top = pickle.load(open(f'{D}/top.pkl', 'rb'))
tops = [b for b in top['boxes']]
nw = len(tops)
# top tree: replay the BFS widest-coordinate bisection from the start box and compare with the task boxes
lo0, hi0 = top['start']; bx = [(lo0, hi0)]
while len(bx) < nw:
    b = bx.pop(0); q = int(np.argmax(b[1] - b[0])); m = 0.5 * (b[0][q] + b[1][q])
    l1, h1 = b[0].copy(), b[1].copy(); h1[q] = m; l2, h2 = b[0].copy(), b[1].copy(); l2[q] = m; bx += [(l1, h1), (l2, h2)]
assert all(np.array_equal(a[0], b[0]) and np.array_equal(a[1], b[1]) for a, b in zip(bx, tops))
counts = {k: 0 for k in KINDS}; bad = 0; samples = []
for w in range(nw):
    Z = np.load(f'{D}/t{w:05d}.npz'); info = pickle.load(open(f'{D}/t{w:05d}_info.pkl', 'rb'))
    lo, hi, clo, chi, par, kind = Z['lo'], Z['hi'], Z['clo'], Z['chi'], Z['parent'], Z['kind']
    n = len(kind)
    roots = np.nonzero(par == -1)[0]
    mine = [tops[w]]
    assert len(roots) == len(mine)
    for r_, b in zip(roots, mine): assert np.array_equal(lo[r_], b[0]) and np.array_equal(hi[r_], b[1])
    assert (clo >= lo).all() and (chi <= hi).all()
    children = {}
    for c in range(n):
        if par[c] >= 0: children.setdefault(int(par[c]), []).append(c)
    for k in range(n):
        kd = KINDS[kind[k]]; counts[kd] += 1
        if kd == 'split':
            ch = children.get(k, [])
            assert len(ch) == 2, (w, k, len(ch))
            a, b = ch
            q = int(np.argmax(chi[k] - clo[k])); m = 0.5 * (clo[k][q] + chi[k][q])
            ea = clo[k].copy(); fa = chi[k].copy(); fa[q] = m; eb = clo[k].copy(); eb[q] = m
            ok = (np.array_equal(lo[a], ea) and np.array_equal(hi[a], fa) and np.array_equal(lo[b], eb) and np.array_equal(hi[b], chi[k])) or \
                 (np.array_equal(lo[b], ea) and np.array_equal(hi[b], fa) and np.array_equal(lo[a], eb) and np.array_equal(hi[a], chi[k]))
            if not ok: bad += 1
        else:
            assert k not in children
            if kd == 'psatz':
                c = np.arange(2, 15, 3); ab = np.setdiff1d(np.arange(15), c)
                if not ((clo[k][c] >= -wc).all() and (chi[k][c] <= wc).all() and (clo[k][ab] >= -W).all() and (chi[k][ab] <= W).all()): bad += 1
            elif kd in ('vin', 'lp', 'lin'):
                samples.append((kd, lo[k], hi[k], clo[k], chi[k], info[k]))
print('nodes by kind:', counts, ' structural failures:', bad)
# ---------- independent recheck of sampled leaves in mpmath.iv
import pickle as pk
Fr = pk.load(open('frames.pkl', 'rb'))
def ivs(s):           # arb string '[m +/- r]' -> iv interval
    s = s.strip('[]')
    if '+/-' in s: m, r = s.split('+/-'); m, r = mp.mpf(m.strip() or 0), mp.mpf(r); return iv.mpf([m - r, m + r])
    return iv.mpf(s)
mp.dps = 60
V0 = [[ivs(x) for x in v] for v in Fr['V0']]; N0 = [[ivs(x) for x in v] for v in Fr['N0']]
RD3 = [[[ivs(x) for x in r] for r in R] for R in Fr['RD3']]; SINA = ivs(Fr['sin_a'])
def mm(A, B): return [[sum((A[i][k] * B[k][j] for k in range(3)), iv.mpf(0)) for j in range(3)] for i in range(3)]
def mv(A, v): return [sum((A[i][k] * v[k] for k in range(3)), iv.mpf(0)) for i in range(3)]
def Rx(a): c, s = iv.cos(a), iv.sin(a); return [[1, 0, 0], [0, c, -s], [0, s, c]]
def Ry(a): c, s = iv.cos(a), iv.sin(a); return [[c, 0, s], [0, 1, 0], [-s, 0, c]]
def Rz(a): c, s = iv.cos(a), iv.sin(a); return [[c, -s, 0], [s, c, 0], [0, 0, 1]]
Lg = [[[0, 0, 0], [0, 0, -1], [0, 1, 0]], [[0, 0, 1], [0, 0, 0], [-1, 0, 0]], [[0, -1, 0], [1, 0, 0], [0, 0, 0]]]
def tri_model(x, k):
    """V, N and their 3 partial derivatives for triangle k at point x (iv)."""
    if k == 0: R = RD3[0]; return [mv(R, v) for v in V0], [mv(R, n) for n in N0], None, None
    a, b, c = x[3*k-3:3*k]
    X, Y, Z = Rx(a), Ry(b), Rz(c)
    RX = mm(RD3[k], X); RXY = mm(RX, Y); R = mm(RXY, Z)
    D = [mm(mm(mm(RX, Lg[0]), Y), Z), mm(mm(RXY, Lg[1]), Z), mm(R, Lg[2])]
    return [mv(R, v) for v in V0], [mv(R, n) for n in N0], [[mv(Dq, v) for v in V0] for Dq in D], [[mv(Dq, n) for n in N0] for Dq in D]
def dot(u, v): return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]
def g_model(lo, hi, i, p, j, a):
    """upper bound over the box of g_{ipja} by the mean-value form at the float midpoint, plus a linear model."""
    mid = [mp.mpf(float(0.5 * (l + h))) for l, h in zip(lo, hi)]
    rad = [max(abs(mp.mpf(float(l)) - m), abs(mp.mpf(float(h)) - m)) for l, h, m in zip(lo, hi, mid)]
    x = [iv.mpf(m) for m in mid]
    Vi, Ni, dVi, dNi = tri_model(x, i); Vj, Nj, dVj, dNj = tri_model(x, j)
    g0 = -dot(Nj[a], Vi[p]); G = [iv.mpf(0)] * 15
    if i > 0:
        for q in range(3): G[3*i-3+q] += -dot(Nj[a], dVi[q][p])
    if j > 0:
        for q in range(3): G[3*j-3+q] += -dot(dNj[q][a], Vi[p])
    L1 = sum((rad[3*k-3+q] for k in (i, j) if k > 0 for q in range(3)), mp.mpf(0))
    rem = SINA * L1 * L1 / 2
    return g0, G, rem, mid, rad
random.seed(1)
sub = random.sample(samples, min(nsample, len(samples)))
fails = 0; checked = {'vin': 0, 'lp': 0, 'lin': 0}
for kd, lo, hi, clo, chi, inf in sub:
    if kd == 'vin':
        _, i, p, j = inf; ok = True
        for a in range(3):
            g0, G, rem, mid, rad = g_model(lo, hi, i, p, j, a)
            ub = g0 + sum((abs(G[q]) * rad[q] for q in range(15)), iv.mpf(0)) + rem
            if not ub.b < 0: ok = False
    else:
        ids, wts = (inf[1], inf[2]) if kd == 'lp' else ([inf[1]], [1.0])
        # rebuild constraints at the ORIGINAL (pre-contraction) box model, evaluate over the contracted box
        tot_c = iv.mpf(0); tot_G = [iv.mpf(0)] * 15
        mid = rad = None
        for (i, p, j, a), wgt in zip(ids, wts):
            g0, G, rem, mid, rad = g_model(lo, hi, i, p, j, a)
            tot_c += wgt * (g0 + rem); tot_G = [t + wgt * gq for t, gq in zip(tot_G, G)]
        val = tot_c
        for q in range(15):
            dl = iv.mpf(float(clo[q])) - mid[q]; dh = iv.mpf(float(chi[q])) - mid[q]
            val += iv.mpf([min((tot_G[q] * dl).a, (tot_G[q] * dh).a), max((tot_G[q] * dl).b, (tot_G[q] * dh).b)])
        ok = val.b < 0
    checked[kd] += 1
    if not ok:
        fails += 1
        if fails <= 5: print('FAIL', kd, inf if kd == 'vin' else len(ids), float((ub if kd == 'vin' else val).b))
print('independent mpmath.iv recheck:', checked, 'failures:', fails)
json.dump(dict(counts=counts, structural_failures=bad, iv_rechecked=checked, iv_failures=fails), open(f'{D}/verify.json', 'w'), indent=1)
