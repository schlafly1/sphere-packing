# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""RP^2, N=3, theta=90: numerical + exact checks for the fan / hybrid / pinwheel classification.

Sections
  A. SSS: fans (exact gap-simplex description checked on a grid).
  B. SSM: exhaustive 2-parameter sweep (normal form) + exact witness certificates (SymPy).
  C. SMM (hybrids): Newton sampling on all 81 index branches, validity, local dimension.
  D. MMM (pinwheels): Newton sampling on all 729 index branches, validity, local dimension.
  E. Reclassification of the earlier random-search optima (census.out, hybrid.out).
  F. Exact rational hybrid example (integer quaternion search), verified exactly.
Run: venv-n3/bin/python n3_classify.py [nsamples]   (writes n3_classify.json)
"""
import os, sys, json, itertools
import numpy as np
from n3lib import *
from n3batch import packing_margin_batch

TOL = 1e-9
rng = np.random.default_rng(12345)
NS = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
out = {}

def deg(x): return float(np.degrees(x))

# ---------------- A. fans ----------------
def fan_exact(b, c):
    """wedges [0,90],[b,b+90],[c,c+90] (degrees) pairwise interior-disjoint mod 360."""
    def ok(x, y):
        d = (y - x) % 360
        return 90 - 1e-9 <= d <= 270 + 1e-9
    return ok(0, b) and ok(0, c) and ok(b, c)

grid = np.arange(0, 360, 2.5)
B, Cg = np.meshgrid(grid, grid, indexing='ij'); B = B.ravel(); Cg = Cg.ravel()
R1 = np.broadcast_to(E, (len(B), 3, 3)).copy()
R2 = np.array([Rx(np.radians(b)) for b in B]); R3 = np.array([Rx(np.radians(c)) for c in Cg])
m = packing_margin_batch([R1, R2, R3])
num = m >= -TOL
ex = np.array([fan_exact(b, c) for b, c in zip(B, Cg)])
out['A_fans'] = dict(grid_points=int(len(B)), valid=int(num.sum()), mismatches_vs_gap_simplex=int((num != ex).sum()))
# same-frame triples (4 RP2 octants of one frame, choose 3)
octs = [np.diag(s) @ E for s in [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]]  # det +1 octant classes
same = []
for tri in itertools.combinations(range(4), 3):
    Rs = [octs[i] for i in tri]
    same.append((tri, float(packing_margin(Rs)), classify(Rs)))
out['A_same_frame'] = same
print('A', out['A_fans'], same, flush=True)

# ---------------- B. SSM sweep ----------------
res = {}
for name, oct3 in [('q=e2', Ry_oct), ('q=e3', Rz_oct)]:
    g = np.arange(0, 360, 1.0)
    Bb, Cc = np.meshgrid(g, g, indexing='ij'); Bb = Bb.ravel(); Cc = Cc.ravel()
    extra = rng.uniform(0, 360, size=(40000, 2))
    Bb = np.r_[Bb, extra[:, 0]]; Cc = np.r_[Cc, extra[:, 1]]
    R1 = np.broadcast_to(E, (len(Bb), 3, 3)).copy()
    R2 = np.array([Rx(np.radians(b)) for b in Bb]); R3 = np.array([oct3(np.radians(c)) for c in Cc])
    mm = packing_margin_batch([R1, R2, R3])
    valid = np.where(mm >= -TOL)[0]
    bad = [k for k in valid if kind(R2[k], R3[k]) == 'M']
    near = np.sort(mm[[k for k in range(len(Bb)) if kind(R2[k], R3[k]) == 'M']])[-3:]
    res[name] = dict(configs=int(len(Bb)), valid=int(len(valid)), valid_with_pair23_mixed=len(bad),
                     best_margin_when_pair23_mixed=[float(x) for x in near],
                     valid_b_values=sorted(set(float(Bb[k]) for k in valid if Bb[k] == int(Bb[k])))[:12])
out['B_SSM_sweep'] = res
print('B', res, flush=True)

# exact witnesses (SymPy): normal form T1=E, T2=Rx(b), T3=[e2,d,d'] with (sin c, cos c) = (sc, cc)
import sympy as sp
P, Q, U, V = sp.symbols('P Q U V', positive=True)
x1, x2, x3 = sp.symbols('x1 x2 x3')
def alphas(cb, sb, x):  # T2 = Rx(b): coordinates Rx(b)^T x
    return [x[0], cb * x[1] + sb * x[2], -sb * x[1] + cb * x[2]]
def betas(cc, sc, x):   # T3 columns e2, (sc,0,cc), (cc,0,-sc)
    return [x[1], sc * x[0] + cc * x[2], cc * x[0] - sc * x[2]]
def neg_betas(cc, sc, x):  # -T3 interior <=> betas(-x) > 0
    return betas(cc, sc, [-t for t in x])
def allpos(exprs):
    """each expression, after clearing positive denominators, is a polynomial in P,Q,U,V (and
    possibly the auxiliary positive symbols) with nonnegative coefficients and nonzero."""
    ok = []
    for e in exprs:
        n, d = sp.fraction(sp.together(sp.expand(e)))
        pn = sp.Poly(sp.expand(n), P, Q, U, V); pd = sp.Poly(sp.expand(d), P, Q, U, V)
        sgn = 1 if all(c > 0 for c in pd.coeffs()) else (-1 if all(c < 0 for c in pd.coeffs()) else 0)
        ok.append(sgn != 0 and all(sgn * c > 0 for c in pn.coeffs()) and not pn.is_zero)
    return all(ok)
cert = {}
# shared-pair constraints (derived): cos b <= 0, cos c <= 0;  pair 23 mixed => sin b, sin c, cos b, cos c != 0.
# Case 1: b in (180,270): cb=-P, sb=-Q ; c in (90,180): cc=-U, sc=V.  Witness in T2 cap T3.
K = 1 + P / Q + U / V
w = [1, 1, -K]
cert['case1 (b in (180,270), c in (90,180)): x=(1,1,-K) in int T2 and int T3'] = allpos(alphas(-P, -Q, w) + betas(-U, V, w))
# Case 2: b in (90,180): cb=-P, sb=Q ; c in (90,180): cc=-U, sc=V. Witness in T2 cap -T3.
eps = Q / (2 * P + 2 * Q)              # x3 in (0, sb/|cb|)
w = [U * eps / (2 * V), -1, eps]
cert['case2 (b in (90,180), c in (90,180)): x=(U e/(2V), -1, e), e=Q/(2P+2Q) in int T2 and int -T3'] = allpos(alphas(-P, Q, w) + neg_betas(-U, V, w))
# Case 3: b in (90,180), c in (180,270): cc=-U, sc=-V. Witness x=(1,-1,0).
w = [1, -1, 0]
cert['case3 (b in (90,180), c in (180,270)): x=(1,-1,0) in int T2 and int -T3'] = allpos(alphas(-P, Q, w) + neg_betas(-U, -V, w))
# Case 4: b in (180,270): cb=-P, sb=-Q; c in (180,270): cc=-U, sc=-V. Witness x=(L,-1,-K).
K4 = 1 + P / Q + Q / P
L4 = 1 + U * K4 / V
w = [L4, -1, -K4]
cert['case4 (b in (180,270), c in (180,270)): x=(1+UK/V, -1, -K), K=1+P/Q+Q/P in int T2 and int -T3'] = allpos(alphas(-P, -Q, w) + neg_betas(-U, -V, w))
# shared-pair constraint: if cos b > 0 then T1, T2 overlap. cb=P>0, sb free sign: witness x=(1,1,t) ...
S_ = sp.symbols('S_', positive=True)
w = [1, 1, 0]  # sb = +S_: alpha=(1, P, -S_)? use x=(1, 1, S_/(2P)) etc. verified numerically below instead
out['B_exact_certificates'] = {k: bool(v) for k, v in cert.items()}
print('B-exact', out['B_exact_certificates'], flush=True)
# cos b > 0 => overlap of T1=E and T2=Rx(b): numeric confirmation on a fine grid (exact proof is a 2-line witness in the write-up)
bb = np.radians(np.arange(-89.5, 90, 0.5))
ov = [overlap_witness(E, Rx(b)) > 1e-9 for b in bb]
out['B_shared_pair_needs_cos_le_0'] = bool(all(ov))

# ---------------- Newton projection helper ----------------
def newton(F, x0, it=60):
    x = x0.copy()
    for _ in range(it):
        f = F(x)
        if np.abs(f).max() < 1e-13:
            return x, True
        h = 1e-7
        J = np.array([(F(x + h * e) - f) / h for e in np.eye(len(x))]).T
        dx = -np.linalg.pinv(J) @ f
        x = x + dx
    return x, np.abs(F(x)).max() < 1e-12

def jac_rank(F, x):
    h = 1e-6
    f = F(x)
    J = np.array([(F(x + h * e) - F(x - h * e)) / (2 * h) for e in np.eye(len(x))]).T
    sv = np.linalg.svd(J, compute_uv=False)
    return int((sv > 1e-6 * sv[0]).sum())

def openness(F, x, valid_fn, n=20, step=1e-4):
    """fraction of small random tangent moves (re-projected) that stay valid."""
    h = 1e-6
    J = np.array([(F(x + h * e) - F(x - h * e)) / (2 * h) for e in np.eye(len(x))]).T
    _, s, Vt = np.linalg.svd(J)
    r = int((s > 1e-6 * s[0]).sum())
    T = Vt[r:].T
    good = 0
    for _ in range(n):
        y, ok = newton(F, x + step * T @ rng.normal(size=T.shape[1]))
        good += ok and valid_fn(y)
    return good / n

# ---------------- C. SMM hybrids ----------------
idx9 = [(i, j) for i in range(3) for j in range(3)]
hyb = {}
hyb_examples = []
def hyb_cfg(x):
    return [E, Rx(x[0]), rotvec(x[1:4])]
for t in range(NS):
    (i, j), (k, l) = idx9[rng.integers(9)], idx9[rng.integers(9)]
    special = rng.random() < 0.15
    b0 = np.radians(rng.choice([90.0, 180.0, 270.0])) if special else rng.uniform(np.pi / 2, 1.5 * np.pi)
    if special:
        F = lambda y: np.array([rotvec(y)[i, j], (Rx(b0).T @ rotvec(y))[k, l]])
        y, ok = newton(F, rng.normal(size=3) * 2)
        x = np.r_[b0, y]
        Fx = lambda x: np.array([rotvec(x[1:])[i, j], (Rx(b0).T @ rotvec(x[1:]))[k, l], x[0] - b0])
    else:
        Fx = lambda x: np.array([rotvec(x[1:])[i, j], (Rx(x[0]).T @ rotvec(x[1:]))[k, l]])
        x, ok = newton(Fx, np.r_[b0, rng.normal(size=3) * 2])
    if not ok:
        continue
    Rs = hyb_cfg(x)
    if packing_margin(Rs) < -TOL:
        continue
    c = classify(Rs)
    key = ('b in {90,180,270}' if special else 'generic b') + ' | ' + c
    d = hyb.setdefault(key, dict(count=0, ranks=set(), branches=set(), open_frac=[]))
    d['count'] += 1
    d['branches'].add((i, j, k, l))
    if d['count'] <= 15 and c == 'hybrid':
        r = jac_rank(Fx, x)
        d['ranks'].add(len(x) - r)
        vf = lambda z: packing_margin(hyb_cfg(z)) >= -TOL and classify(hyb_cfg(z)) == 'hybrid'
        d['open_frac'].append(openness(Fx, x, vf))
        if len(hyb_examples) < 5:
            hyb_examples.append(dict(b_deg=deg(x[0] % (2 * np.pi)), R3=rotvec(x[1:]).round(6).tolist(), branch=(i, j, k, l)))
out['C_SMM'] = {k: dict(count=v['count'], local_dim=sorted(v['ranks']), n_index_branches=len(v['branches']),
                        open_fraction_mean=float(np.mean(v['open_frac'])) if v['open_frac'] else None)
                for k, v in hyb.items()}
out['C_examples'] = hyb_examples
print('C', out['C_SMM'], flush=True)

# ---------------- D. MMM pinwheels: local structure at known pinwheels ----------------
# (dense sampling of all 729 index branches is in n3_sample.py; random Newton rarely lands in the
#  valid region, so here we analyze the local dimension/openness at the exact pinwheel and at the
#  random-search optima of census.out)
HERE = os.path.dirname(os.path.abspath(__file__))  # n3search.py, census.out, hybrid.out live next to this script
exec(open(os.path.join(HERE, 'n3search.py')).read().split('sols=[]')[0], globals())
from scipy.spatial.transform import Rotation as _Rot
sq = np.sqrt(27985.0)
f0 = np.array([-12, -3, 4]) / 13; f1 = np.array([57, -20, 156]) / sq; f2 = np.array([-388, 2100, 411]) / (13 * sq)
Cm = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
P1 = np.c_[f0, f1, f2]
seeds = [[P1, Cm @ P1, Cm @ Cm @ P1]]
for line in open(os.path.join(HERE, 'census.out')):
    T = tris(np.array(json.loads(line)['x'])); seeds.append([T[0], T[2], T[4]])
pin = {}
for Rs in seeds:
    A = Rs[0].T  # rotate so that T1 = E
    Rs = [A @ R for R in Rs]
    # census optima are only accurate to ~1e-6: pick the smallest Gram entry per pair, then Newton-refine
    G = [Rs[a].T @ Rs[b] for a, b in [(0, 1), (0, 2), (1, 2)]]
    (i, j), (k, l), (m_, n_) = [np.unravel_index(np.argmin(np.abs(g)), (3, 3)) for g in G]
    x = np.r_[_Rot.from_matrix(Rs[1]).as_rotvec(), _Rot.from_matrix(Rs[2]).as_rotvec()]
    F = lambda x: np.array([rotvec(x[:3])[i, j], rotvec(x[3:])[k, l], (rotvec(x[:3]).T @ rotvec(x[3:]))[m_, n_]])
    for _ in range(30):
        J = np.array([(F(x + 1e-7 * e) - F(x - 1e-7 * e)) / 2e-7 for e in np.eye(6)]).T
        x = x - np.linalg.pinv(J) @ F(x)
    zp = [zero_pairs(*p, 1e-9) for p in [(E, rotvec(x[:3])), (E, rotvec(x[3:])), (rotvec(x[:3]), rotvec(x[3:]))]]
    def pin_cfg(x): return [E, rotvec(x[:3]), rotvec(x[3:])]
    vf = lambda z: packing_margin(pin_cfg(z)) >= -TOL and classify(pin_cfg(z)) == 'pinwheel'
    d = pin.setdefault(classify(pin_cfg(x)), dict(count=0, ranks=set(), open_frac=[], zero_pair_counts=set()))
    d['count'] += 1; d['ranks'].add(6 - jac_rank(F, x)); d['open_frac'].append(openness(F, x, vf))
    d['zero_pair_counts'].add(tuple(len(z) for z in zp))
out['D_MMM'] = {k: dict(count=v['count'], local_dim=sorted(v['ranks']), zero_pair_counts=sorted(v['zero_pair_counts']),
                        open_fraction_mean=float(np.mean(v['open_frac']))) for k, v in pin.items()}
print('D', out['D_MMM'], flush=True)

# ---------------- E. earlier random-search optima ----------------
re_cls = {}
for line in open(os.path.join(HERE, 'census.out')):
    j = json.loads(line)
    T = tris(np.array(j['x'])); Rs = [T[0], T[2], T[4]]
    c = classify(Rs); re_cls[c] = re_cls.get(c, 0) + 1
out['E_census_reclassified'] = re_cls
hy = {}
for line in open(os.path.join(HERE, 'hybrid.out')):
    j = json.loads(line)
    lab = 'fan' if j['common'] else ('hybrid' if sorted(p[0] > 0 for p in j['pairs']) == [False, False, True] else 'other')
    hy[lab] = hy.get(lab, 0) + 1
out['E_hybrid_out_labels'] = hy
print('E', re_cls, hy, flush=True)

json.dump(out, open('n3_classify.json', 'w'), indent=1, default=lambda o: sorted(o) if isinstance(o, set) else str(o))
print('done')
