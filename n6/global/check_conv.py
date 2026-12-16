#!/usr/bin/env python3
"""Convention check for the N=6 realfp problem files (read-only on everything outside this folder).
Evaluates the tab atoms of data/lean/n6.problem (read from the text, not from gen_problem.py), the witness
problem data/qs.problem, and the family rows, and compares them with direct geometry."""
import sys, os, math, json, itertools, hashlib, struct
import numpy as np
sys.dont_write_bytecode = True
P = os.environ['N6PROTO']
sys.path.insert(0, P); sys.path.insert(0, P + '/producer/src')
import pairtable as PT
import n6defs as N
TW = 2 * math.pi / 3
def b2f(h): return struct.unpack('>d', bytes.fromhex(h))[0]

# ---------------- tape reader / evaluator (float, midpoint of constant intervals)
def read_blocks(path, key):
    L = open(path).read().split('\n'); out = []; i = 0
    while i < len(L):
        if L[i].startswith('consts '):
            nc = int(L[i].split()[1]); consts = [tuple(map(b2f, L[i + 1 + k].split())) for k in range(nc)]; i += 1 + nc
            assert L[i].startswith('tape '); n = int(L[i].split()[1])
            code = [tuple(map(int, L[i + 1 + k].split())) for k in range(n)]; i += 1 + n
            assert L[i].startswith('outs '); outs = list(map(int, L[i + 1].split())); i += 2
            out.append((consts, code, outs, L[i]))
        i += 1
    return out
def evaltape(consts, code, x):
    R = []
    for op, a, b in code:
        if op == 0: v = x[a]
        elif op == 1: v = 0.5 * (consts[a][0] + consts[a][1])
        elif op == 2: v = R[a] + R[b]
        elif op == 3: v = R[a] - R[b]
        elif op == 4: v = R[a] * R[b]
        elif op == 5: v = -R[a]
        elif op == 7: v = R[a] / R[b]
        elif op == 9: v = {2: math.sin, 3: math.cos, 4: math.atan, 12: lambda t: math.acos(max(-1.0, min(1.0, t)))}[b](R[a])
        elif op == 10: v = abs(R[a])
        else: raise SystemExit('op %d' % op)
        R.append(v)
    return R

lines = open(P + '/producer/data/lean/n6.problem').read().split('\n')
iT = lines.index(next(l for l in lines if l.startswith('tabatoms')))
iF = lines.index(next(l for l in lines if l.startswith('fams')))
# tab atoms: blocks between iT and iF, each starts with 'tab 0'
tabs = []; i = iT + 1
while i < iF:
    assert lines[i] == 'tab 0'; j = i + 1
    nc = int(lines[j].split()[1]); consts = [tuple(map(b2f, lines[j + 1 + k].split())) for k in range(nc)]; j += 1 + nc
    n = int(lines[j].split()[1]); code = [tuple(map(int, lines[j + 1 + k].split())) for k in range(n)]; j += 1 + n
    outs = list(map(int, lines[j + 1].split())); axes = lines[j + 2]; assert axes == 'axes arg arg'
    tabs.append((consts, code, outs)); i = j + 3
assert len(tabs) == 15
PAIRS = [(i, j) for i in range(6) for j in range(i + 1, 6)]
def tab_values(x):
    res = []
    for consts, code, outs in tabs:
        R = evaltape(consts, code, x); w, s0, Y0, X0, s1, Y1, X1 = [R[o] for o in outs]
        res.append((w, s0, Y0, X0, s1, Y1, X1))
    return res

# ---------------- exact-geometry helpers
def Rz(a): c, s = math.cos(a), math.sin(a); return np.array([[c, -s, 0], [s, c, 0], [0, 0, 1.]])
def Ry(a): c, s = math.cos(a), math.sin(a); return np.array([[c, 0, s], [0, 1, 0], [-s, 0, c]])
def verts(Rrad, t, psi, sig):
    """vertices (3,3) of the triangle with frame Rz(psi) Ry(t) Rz(sig), vertex m at local azimuth sig + 2 pi m/3."""
    loc = np.array([[math.sin(Rrad) * math.cos(sig + m * TW), math.sin(Rrad) * math.sin(sig + m * TW), math.cos(Rrad)] for m in range(3)])
    return loc @ (Rz(psi) @ Ry(t) @ Rz(0.0)).T
def circ(th): return math.acos(1 / math.tan(math.pi / 3) / math.tan(th / 2))
def inr(th): return math.acos(math.cos(th / 2) / (math.sqrt(3) / 2))
def amod(x, p=TW): return x % p
def cdiff(x, y, p=TW):  # distance of x and y mod p
    d = (x - y) % p; return min(d, p - d)

best = json.load(open(P + '/strong/global/rig/n6_best.json'))
print('n6_best.json sha256', hashlib.sha256(open(P + '/strong/global/rig/n6_best.json', 'rb').read()).hexdigest()[:8], 'theta_deg', best['theta_deg'])
V = np.array(best['vertices']); TH_STAR = math.radians(best['theta_deg'])
Rs, rs = circ(TH_STAR), inr(TH_STAR)
print('\n== 0. JSON vertices: orientation, size')
print(' triple product V0.(V1xV2) per triangle (>0 = counterclockwise seen from outside):', [round(float(np.dot(np.cross(v[0], v[1]), v[2])), 3) for v in V])
cen = np.array([v.sum(0) / np.linalg.norm(v.sum(0)) for v in V])
print(' max | vertex . center - cos R(theta*) |', max(abs(V[a][m] @ cen[a] - math.cos(Rs)) for a in range(6) for m in range(3)))
e01 = V[0][0] @ V[0][1]; print(' cos(edge) from vertices', e01, ' formula cosA/(1-cosA) =', math.cos(TH_STAR) / (1 - math.cos(TH_STAR)))
print(' triangle-centre pairwise distances (deg), sorted:', sorted(round(math.degrees(math.acos(min(1, cen[i] @ cen[j]))), 4) for i in range(6) for j in range(i + 1, 6))[:6], '... (2r* =', round(math.degrees(2 * rs), 4), ')')

print('\n== 1. family rows = n6defs.all_copies, as written in the problem text')
CP = N.all_copies()
print(' CP shape', CP.shape)
rowsL = lines[len(lines) - 1 - 4320 - 1: ]  # find rows
iE = lines.index('end'); rows_txt = lines[iE - 4320: iE]
FR = np.array([[b2f(h) for h in l.split()[0::2]] for l in rows_txt])
print(' problem rows == all_copies (t,psi) bit-exactly:', bool(np.all(FR == CP[:, :, :2].reshape(4320, 10))))
key_tp = {tuple(r) for r in np.round(FR, 9)}; key_tpg = {tuple(r) for r in np.round(CP.reshape(4320, 15), 9)}
print(' distinct (t,psi) rows (rounded 1e-9):', len(key_tp), ' distinct (t,psi,spin) rows:', len(key_tpg))
# decode the row index
perms = list(itertools.permutations(range(5)))
def decode(r): a, rem = divmod(r, 720); refl, rem = divmod(rem, 360); m, p = divmod(rem, 120); return a, refl, m, p
print(' row r -> (a, refl, m, perm index) = divmod chain 6 x 2 x 3 x 120; e.g. r=0', decode(0), 'r=4319', decode(4319), 'r=1000', decode(1000))

print('\n== 2. rows -> triangles: frame Rz(psi) Ry(t) Rz(sigma) reproduces the copy vertices (as sets)')
def copy_vertices(r):
    """independent re-derivation of copy r's vertices W[0..5] in the gauge frame."""
    a, refl, m, p = decode(r); z = cen[a]; v = V[a][m]; x = v - (v @ z) * z; x /= np.linalg.norm(x)
    Rm = np.array([x, np.cross(z, x), z])
    if refl: Rm = np.diag([1, -1, 1.]) @ Rm
    rest = [k for k in range(6) if k != a]; perm = [rest[q] for q in perms[p]]
    return a, perm, [V[k] @ Rm.T for k in range(6)]
worst = 0; worst_pole = 0
for r in list(range(0, 4320, 37)) + [4319]:
    a, perm, W = copy_vertices(r)
    pole = verts(Rs, 0, 0, 0.0); worst_pole = max(worst_pole, max(np.abs(np.sort(pole, 0) - np.sort(W[a], 0)).max(), 0))
    for k in range(1, 6):
        t, ps, sg = CP[r, k - 1]
        T = verts(Rs, t, ps, sg)
        d = max(min(np.linalg.norm(T[q] - W[perm[k - 1]], axis=1).min() for _ in [0]) for q in range(3))  # each reconstructed vertex matches a copy vertex
        worst = max(worst, d)
print(' max distance between rebuilt vertices and copy vertices (rows sampled every 37):', worst, ' pole triangle (vertex 0 on +x, spin 0):', worst_pole)

print('\n== 3. tab-atom outputs at the antiprism vs direct geometry')
def direct_pair(Ti, Tj, Rrad):
    ci = Ti.sum(0); ci /= np.linalg.norm(ci); cj = Tj.sum(0); cj /= np.linalg.norm(cj)
    d = math.acos(max(-1, min(1, ci @ cj)))
    u = cj - (cj @ ci) * ci; u /= np.linalg.norm(u)           # tangent at ci pointing to cj
    Q = np.array([u, np.cross(ci, u), ci])                     # rotation (right-handed): ci -> z, direction to j -> +x
    A = Ti @ Q.T; B = Tj @ Q.T
    a = math.atan2(A[0][1], A[0][0]); a_set = [math.atan2(v[1], v[0]) for v in A]
    # B: undo Ry(d): B' = Ry(-d) B, then local azimuth of vertex = b + pi + 2 pi m/3
    Bp = B @ Ry(-d).T; bset = [math.atan2(v[1], v[0]) - math.pi for v in Bp]
    return d, a_set, bset
maxerr = {'w': 0, 'a': 0, 'b': 0}; minmargin = 9; contacts = 0
rows_to_test = [0, 1, 2, 119, 120, 1234, 2000, 4319]
tab_f64 = np.fromfile(P + '/producer/data/tab_d2.table.f64', dtype='<f8').reshape(1200, 1200)
h = math.radians(0.1)
for r in rows_to_test:
    a_, perm, W = copy_vertices(r)
    x = [CP[r, k][u] for k in range(5) for u in range(3)]
    tv = tab_values(x)
    tris = [W[a_]] + [W[perm[k]] for k in range(5)]
    for (i, j), (w, s0, Y0, X0, s1, Y1, X1) in zip(PAIRS, tv):
        d, aset, bset = direct_pair(tris[i], tris[j], Rs)
        arel = s0 - math.atan2(Y0, X0); brel = s1 - math.atan2(Y1, X1)
        ea = min(cdiff(arel, q) for q in aset); eb = min(cdiff(brel, q) for q in bset)
        maxerr['w'] = max(maxerr['w'], abs(w - d)); maxerr['a'] = max(maxerr['a'], ea); maxerr['b'] = max(maxerr['b'], eb)
print(' max |w - d|, max spin-rel error (mod 120 deg) for a and b over 8 copies x 15 pairs:', maxerr)
# the table: L lookup and true dmin at theta*
r = 0; a_, perm, W = copy_vertices(r); x = [CP[r, k][u] for k in range(5) for u in range(3)]; tv = tab_values(x)
print(' copy r=0, per pair (i,j): w, a(deg mod 120), b(deg mod 120), table L (theta_t), sampled dmin(theta*) - w   [contacts have dmin-w ~ 0]')
for (i, j), (w, s0, Y0, X0, s1, Y1, X1) in zip(PAIRS, tv):
    arel = amod(s0 - math.atan2(Y0, X0)); brel = amod(s1 - math.atan2(Y1, X1))
    Lc = tab_f64[int(arel // h) % 1200, int(brel // h) % 1200]
    dm, nm = PT.dmin(Rs, rs, Rs, np.array([arel]), np.array([brel]))
    print('  (%d,%d) w=%.9f a=%8.4f b=%8.4f L=%.6f  dmin-w=%+.2e  w-L=%+.4f%s' % (i, j, w, math.degrees(arel), math.degrees(brel), Lc, dm[0] - w, w - Lc, '  <-- contact' if abs(dm[0] - w) < 1e-7 else ''))

print('\n== 4. orientation / sign sensitivity: random pairs, table-frame overlap vs real overlap (theta_t)')
TH = N.THETA; Rt, rt = circ(TH), inr(TH); rng = np.random.default_rng(1)
n = 40000
ti = rng.uniform(0.2, 1.4, n); tj = rng.uniform(0.2, 1.4, n); pi_ = rng.uniform(0, 2 * math.pi, n); pj = rng.uniform(0, 2 * math.pi, n)
si = rng.uniform(0, TW, n); sj = rng.uniform(0, TW, n)
def tri_vertices(Rrad, t, p, s):
    ang = s[:, None] + np.arange(3)[None] * TW
    loc = np.stack([np.sin(Rrad) * np.cos(ang), np.sin(Rrad) * np.sin(ang), np.full(ang.shape, np.cos(Rrad))], -1)
    ct, st, cp, sp = np.cos(t)[:, None], np.sin(t)[:, None], np.cos(p)[:, None], np.sin(p)[:, None]
    x1 = ct * loc[..., 0] + st * loc[..., 2]; z1 = -st * loc[..., 0] + ct * loc[..., 2]
    return np.stack([cp * x1 - sp * loc[..., 1], sp * x1 + cp * loc[..., 1], z1], -1)
A = tri_vertices(Rt, ti, pi_, si); B = tri_vertices(Rt, tj, pj, sj)
cA = A.sum(1); cA /= np.linalg.norm(cA, axis=1, keepdims=True); cB = B.sum(1); cB /= np.linalg.norm(cB, axis=1, keepdims=True)
dist = np.arccos(np.clip((cA * cB).sum(1), -1, 1))
sel = (dist > 2 * rt - 0.02) & (dist < 2 * Rt + 0.02)           # the interesting band
ti, tj, pi_, pj, si, sj, A, B, dist = [v[sel] for v in (ti, tj, pi_, pj, si, sj, A, B, dist)]
truth = PT.overlap(A, B)
Dl = pj - pi_
def pair_q(ti, tj, Dl, si, sj, flip=0):
    ci, sni, cj, snj = np.cos(ti), np.sin(ti), np.cos(tj), np.sin(tj)
    d = np.arccos(np.clip(ci * cj + sni * snj * np.cos(Dl), -1, 1))
    Y0 = snj * np.sin(Dl); X0 = ci * snj * np.cos(Dl) - sni * cj
    Y1 = -sni * np.sin(Dl); X1 = cj * sni * np.cos(Dl) - snj * ci
    a = si - np.arctan2(Y0, X0); b = sj - np.arctan2(Y1, X1)
    return d, a, b
d, a, b = pair_q(ti, tj, Dl, si, sj)
pred = PT.overlaps_at(Rt, d, a, b)
print(' pairs in band:', len(truth), ' overlapping:', int(truth.sum()), ' mismatches (table-frame overlap vs real, convention as in pairExprs):', int((pred != truth).sum()))
for name, (aa, bb) in {'a -> -a, b -> -b (mirror both)': (-a, -b), 'swap a and b': (b, a), 'a -> a+pi/3 (wrong zero)': (a + math.pi / 3, b), 'bearing sign flipped (a=s+beta)': (si + np.arctan2(pair_q(ti, tj, Dl, si, sj)[1] * 0 + (np.sin(Dl) * np.sin(tj)), np.cos(ti) * np.sin(tj) * np.cos(Dl) - np.sin(ti) * np.cos(tj)), b)}.items():
    pr = PT.overlaps_at(Rt, d, aa, bb); print('   wrong convention %-36s mismatches: %d' % (name, int((pr != truth).sum())))

print('\n== 5. qs.problem witness atoms vs direct formula and vs exact overlap')
qs = read_blocks(P + '/producer/data/qs.problem', None)
print(' qs atoms:', len(qs))
sR, cR = math.sin(Rt), math.cos(Rt); s3 = math.sqrt(3) / 2
loc = np.array([[sR, 0, cR], [sR * -0.5, sR * s3, cR], [sR * -0.5, -sR * s3, cR]])
nl = np.array([np.cross(loc[m], loc[(m + 1) % 3]) for m in range(3)])
def forms(a, b, z):
    RA = Rz(a); RB = Ry(z) @ Rz(b + math.pi)
    VA = loc @ RA.T; NA = nl @ RA.T; VB = loc @ RB.T; NB = nl @ RB.T
    at = [min(NA[m] @ VB[q] for m in range(3)) for q in range(3)] + [min(NB[m] @ VA[q] for m in range(3)) for q in range(3)]
    for i in range(3):
        for j in range(3):
            p1, p2, q1, q2 = VA[i], VA[(i + 1) % 3], VB[j], VB[(j + 1) % 3]
            s1 = (NA[i] @ q1) * (NA[i] @ q2); s2 = (NB[j] @ p1) * (NB[j] @ p2); hh = (NB[j] @ (p1 - p2)) * (NA[i] @ (q2 - q1))
            at.append(min(-s1, -s2, hh))
    return at
mx = 0; viol = 0; npos = 0
for _ in range(400):
    a = rng.uniform(0, TW); b = rng.uniform(0, TW); z = rng.uniform(2 * rt, 2 * Rt)
    ev = [evaltape(c, code, [a, b, z])[outs[0]] for c, code, outs, _ in qs]; fm = forms(a, b, z)
    mx = max(mx, max(abs(u - v) for u, v in zip(ev, fm)))
    if max(ev) >= 2.0 ** -40:
        npos += 1; viol += int(not PT.overlaps_at(Rt, np.array([z]), np.array([a]), np.array([b]))[0])
print(' max |tape atom - direct formula| over 400 random (a,b,z):', mx, '; points where some atom >= 2^-40:', npos, '; of those NOT overlapping (exact separating-plane test):', viol)
print('\n== 6. collar constants in the two problem files')
for f in ['lean/n6.problem', 'fine/n6_w25_fine.problem', 'near25/n6_w25.problem']:
    L = open(P + '/producer/data/' + f).read().split('\n'); i = L.index(next(l for l in L if l.startswith('fam ')))
    g = [l.split()[2] for l in L[i + 1:i + 60] if l.startswith('goal ge')][:1]
    cw = b2f(g[0]); print(' ', f, 'c_W bits', g[0], 'W_eff(deg) =', math.degrees(math.acos(cw)), ' -> W = W_eff + 1e-9 rad + eps(1e-9 rad):', round(math.degrees(math.acos(cw) + 2e-9), 6))


print('\n== 7. more sign tests (only one spin negated / X,Y swapped / pole-triangle bearing) at theta_t')
d, a, b = pair_q(ti, tj, Dl, si, sj)
for name, (aa, bb) in {'a -> -a only': (-a, b), 'b -> -b only': (a, -b), 'bearing = atan2(X,Y) (axes swapped)': (si - np.arctan2(np.cos(ti) * np.sin(tj) * np.cos(Dl) - np.sin(ti) * np.cos(tj), np.sin(tj) * np.sin(Dl)), sj - np.arctan2(np.cos(tj) * np.sin(ti) * np.cos(Dl) - np.sin(tj) * np.cos(ti), -np.sin(ti) * np.sin(Dl))), 'spin measured clockwise (a = -s - beta)': (-si - np.arctan2(np.sin(tj) * np.sin(Dl), np.cos(ti) * np.sin(tj) * np.cos(Dl) - np.sin(ti) * np.cos(tj)), -sj - np.arctan2(-np.sin(ti) * np.sin(Dl), np.cos(tj) * np.sin(ti) * np.cos(Dl) - np.sin(tj) * np.cos(ti)))}.items():
    pr = PT.overlaps_at(Rt, d, aa, bb); print('   %-42s mismatches: %d of %d' % (name, int((pr != truth).sum()), len(truth)))
print('\n== 8. worked example: copy row r=0, pair (1,2)')
r = 0; x = [CP[r, k][u] for k in range(5) for u in range(3)]
print('  x = (t1,psi1,sig1, t2,psi2,sig2, ...) deg:', [round(math.degrees(v), 4) for v in x[:6]])
w, s0, Y0, X0, s1, Y1, X1 = tab_values(x)[PAIRS.index((1, 2))]
print('  tape: w=%.12f  s0=%.6f Y0=%.6f X0=%.6f  s1=%.6f Y1=%.6f X1=%.6f' % (w, s0, Y0, X0, s1, Y1, X1))
print('  beta12 = atan2(Y0,X0) = %.6f deg ; a = s0 - beta12 = %.6f deg (mod 120 = %.6f)' % (math.degrees(math.atan2(Y0, X0)), math.degrees(s0 - math.atan2(Y0, X0)), math.degrees(amod(s0 - math.atan2(Y0, X0)))))
a_, perm, W = copy_vertices(r); tris = [W[a_]] + [W[perm[k]] for k in range(5)]
dd, aset, bset = direct_pair(tris[1], tris[2], Rs)
print('  direct geometry: d=%.12f  A-vertex azimuths (deg mod 120): %s  B (deg mod 120): %s' % (dd, sorted(round(math.degrees(amod(q)), 6) for q in aset)[:1], sorted(round(math.degrees(amod(q)), 6) for q in bset)[:1]))
print('  tape a (deg mod 120) %.6f, b (deg mod 120) %.6f' % (math.degrees(amod(s0 - math.atan2(Y0, X0))), math.degrees(amod(s1 - math.atan2(Y1, X1)))))

