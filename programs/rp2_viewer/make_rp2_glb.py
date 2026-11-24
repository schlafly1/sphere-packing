#!/usr/bin/env python3
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""GLB models and viewer data for the RP^2 packings (announcement, Section "Packings of the projective plane").

Each RP^2 triangle T is drawn as its antipodal pair T, -T on S^2 (the lighter shade is -T).  Colors are
per RP^2 triangle.  Gold dots mark RP^2 vertices shared by two or more triangles (both antipodes).

Models: N=1 (degenerate hemisphere pair), N=2 (shared and mixed type), N=3 fan (Lean n3Fan, plus a
generic fan), hybrids (the exact rational one from Lean n3Hybrid plus two numerical samples),
pinwheels (the C3-symmetric Lean pinwheel plus two numerical samples), N=4 octahedron, N=10 icosahedron.
Morph paths through the hybrid family (2-dim, numerical) and the pinwheel family (3-dim, numerical).

Every model and every morph frame is checked numerically:
  * unit vertices, edge cosines (0 for theta = 90 deg, 1/sqrt5 for 72 deg), vertex angles;
  * the open interiors of all 2N lifts are pairwise disjoint on S^2 (LP: max t with A a = B b,
    a, b >= t, sum a = 1; overlap iff t > 0), for octants also by the exact ray-enumeration margin;
  * for N = 3 the type (fan / hybrid / pinwheel) from the definitions in lean/RP2/N3Class.lean.

Usage: make_rp2_glb.py [outdir]   (default: docs/viewer; writes models/rp2_*.glb and rp2_data.json)
"""
import json, os, struct, sys
from fractions import Fraction as Fr
from itertools import combinations
import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'rp2_n3'))
from n3lib import Rx, sep_margin, lifts as oct_lifts          # noqa: E402
from n3batch import packing_margin_batch                       # noqa: E402
from n3param import frame_ij, frame_ij_with                    # noqa: E402

TOL = 1e-9
rng = np.random.default_rng(20261118)

# ------------------------------------------------------------------ geometry helpers
def neg(T):
    """antipodal lift, Lean RP2.neg: vertices (-v0, -v2, -v1); T is 3x3 with vertices as columns."""
    return -T[:, [0, 2, 1]]

def all_lifts(Ts):
    out = []
    for i, T in enumerate(Ts):
        out += [(i, 0, T), (i, 1, neg(T))]
    return out

def vertex_angles(T):
    ang = []
    for k in range(3):
        v, a, b = T[:, k], T[:, (k + 1) % 3], T[:, (k + 2) % 3]
        ta, tb = a - (v @ a) * v, b - (v @ b) * v
        ang.append(np.degrees(np.arccos(np.clip(ta @ tb / np.linalg.norm(ta) / np.linalg.norm(tb), -1, 1))))
    return ang

def overlap_lp(A, B):
    """max t s.t. A a = B b, a >= t, b >= t, sum a = 1.  Interiors overlap iff t > 0."""
    c = np.r_[np.zeros(6), -1.0]
    Aeq = np.vstack([np.c_[A, -B, np.zeros(3)], np.r_[np.ones(3), np.zeros(3), 0.0][None]])
    beq = np.r_[np.zeros(3), 1.0]
    Aub = np.c_[-np.eye(6), np.ones(6)]
    r = linprog(c, A_ub=Aub, b_ub=np.zeros(6), A_eq=Aeq, b_eq=beq, bounds=[(None, None)] * 7)
    return -r.fun if r.status == 0 else -np.inf

def shares(S, T, tol=1e-9):
    return any(abs(abs(S[:, k] @ T[:, l]) - 1) < tol for k in range(3) for l in range(3))

def n3_type(Ts):
    s01, s02, s12 = shares(Ts[0], Ts[1]), shares(Ts[0], Ts[2]), shares(Ts[1], Ts[2])
    common = any(all(any(abs(abs(p @ T[:, k]) - 1) < 1e-9 for k in range(3)) for T in Ts[1:])
                 for p in Ts[0].T)
    if common:
        return 'fan'
    n = s01 + s02 + s12
    return {0: 'pinwheel', 1: 'hybrid'}.get(n, f'OTHER({s01},{s02},{s12})')

def shared_axes(Ts):
    axes = []
    for (i, S), (j, T) in combinations(list(enumerate(Ts)), 2):
        for k in range(3):
            for l in range(3):
                if abs(abs(S[:, k] @ T[:, l]) - 1) < 1e-9:
                    p = S[:, k]
                    if not any(abs(abs(p @ q) - 1) < 1e-9 for q in axes):
                        axes.append(p)
    return axes

def verify(Ts, edge_cos, expect_type=None, degenerate=False):
    """returns a dict of numerical checks; raises if anything fails."""
    rep = {}
    if degenerate:
        rep['note'] = 'degenerate: hemisphere and antipodal hemisphere, angle 180 deg'
        rep['ok'] = True
        return rep
    unit = max(abs(np.linalg.norm(T[:, k]) - 1) for T in Ts for k in range(3))
    ec = max(abs(T[:, k] @ T[:, (k + 1) % 3] - edge_cos) for T in Ts for k in range(3))
    det = min(np.linalg.det(T) for T in Ts)
    angs = [a for T in Ts for a in vertex_angles(T)]
    L = all_lifts(Ts)
    lp = max(overlap_lp(A, B) for (i, a, A), (j, b, B) in combinations(L, 2))
    rep.update(max_unit_err=float(unit), max_edge_cos_err=float(ec), min_det=float(det),
               angle_min=float(min(angs)), angle_max=float(max(angs)), max_overlap_lp=float(lp),
               lift_pairs=len(L) * (len(L) - 1) // 2)
    ok = unit < 1e-12 and ec < 1e-9 and det > 0 and lp < 1e-9
    if abs(edge_cos) < 1e-15:      # octants: exact ray-enumeration margin as a second check
        m = min(sep_margin(A, B) for (i, a, A), (j, b, B) in combinations(L, 2))
        rep['min_sep_margin'] = float(m)
        ok = ok and m > -1e-9
    if expect_type is not None:
        t = n3_type(Ts) if len(Ts) == 3 else ('shared' if shares(*Ts) else 'mixed')
        rep['type'] = t
        ok = ok and t == expect_type
    rep['ok'] = bool(ok)
    if not ok:
        raise AssertionError(rep)
    return rep

# ------------------------------------------------------------------ configurations
def lean_oct(b0, b1, b2):
    """N8.octTri b0 b1 b2 (vertices as columns)."""
    sg = lambda b: 1.0 if b else -1.0
    e = [np.array([sg(b0), 0, 0.0]), np.array([0, sg(b1), 0.0]), np.array([0, 0, sg(b2)])]
    vs = [e[0], e[1], e[2]] if (b0 ^ b1 ^ b2) else [e[0], e[2], e[1]]
    return np.array(vs).T

OCT4 = [(True, True), (False, True), (False, False), (True, False)]
octUpper = [lean_oct(a, b, True) for a, b in OCT4]

def fr(s):
    return float(Fr(s))

HYB_T3 = np.array([[fr('-495/1073'), fr('-56/65'), fr('14784/69745')],
                   [0.0, fr('264/1105'), fr('1073/1105')],
                   [fr('-952/1073'), fr('99/221'), fr('-26136/237133')]])
HYB_T2 = np.array([[1, 0, 0], [0, -8 / 17, 15 / 17], [0, -15 / 17, -8 / 17]])

sP = np.sqrt(27985.0)
PIN_T1 = np.array([np.array([-12, -3, 4]) / 13, np.array([57, -20, 156]) / sP,
                   np.array([-388, 2100, 411]) / (13 * sP)]).T
Cm = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0.0]])
PIN = [PIN_T1, Cm @ PIN_T1, Cm @ Cm @ PIN_T1]

def icosa_faces():
    g = (1 + np.sqrt(5)) / 2
    V = []
    for s1 in (1, -1):
        for s2 in (1, -1):
            V += [(0, s1, s2 * g), (s1, s2 * g, 0), (s2 * g, 0, s1)]
    V = np.array(V) / np.sqrt(1 + g * g)
    c = 1 / np.sqrt(5)
    F = []
    for a, b, d in combinations(range(12), 3):
        if all(abs(V[x] @ V[y] - c) < 1e-9 for x, y in ((a, b), (b, d), (a, d))):
            T = np.array([V[a], V[b], V[d]]).T
            if np.linalg.det(T) < 0:
                T = T[:, [0, 2, 1]]
            F.append(T)
    gen = np.array([0.31, 0.53, 0.79])
    reps = [T for T in F if T.sum(axis=1) @ gen > 0]
    assert len(F) == 20 and len(reps) == 10
    return reps

# ---- hybrid family: T1 = E, T2 = Rx(b), T3[i,j] = 0, (Rx(b)^T T3)[k,l] = 0, branch (1,0,2,1)
HB = (1, 0, 2, 1)

def hyb_frames(params, root):
    b, a = params[:, 0], params[:, 1]
    R2 = np.array([Rx(x) for x in b])
    R3 = frame_ij_with(HB[0], HB[1], R2[:, :, HB[2]], HB[3], a, root)
    return R2, R3

# ---- pinwheel family: T2[i,j]=0, T3[k,l]=0, T2_m . T3_n = 0
def pin_frames(params, br, root):
    i, j, k, l, m, n = br
    R2 = frame_ij(i, j, params[:, 0], params[:, 1])
    R3 = frame_ij_with(k, l, R2[:, :, m], n, params[:, 2], root)
    return R2, R3

def margins(R2, R3):
    R1 = np.broadcast_to(np.eye(3), R2.shape).copy()
    return packing_margin_batch([R1, R2, R3])

def classify_batch(R2, R3):
    return [n3_type([np.eye(3), R2[s], R3[s]]) for s in range(R2.shape[0])]

def longest_segment(P, valid_fn, n_pairs=4000, n_pts=161):
    """longest straight segment between valid parameter points that stays valid."""
    best = None
    idx = rng.integers(0, len(P), size=(n_pairs, 2))
    for a, b in idx:
        L = np.linalg.norm(P[a] - P[b])
        if best is not None and L <= best[0]:
            continue
        s = np.linspace(0, 1, n_pts)[:, None]
        Q = P[a] * (1 - s) + P[b] * s
        if valid_fn(Q).all():
            best = (L, P[a], P[b])
    return best

def hybrid_family():
    N = 60000
    out = {}
    for root in (0, 1):
        prm = np.c_[rng.uniform(0, 2 * np.pi, N), rng.uniform(0, 2 * np.pi, N)]
        R2, R3 = hyb_frames(prm, root)
        ok = margins(R2, R3) >= -TOL
        sel = np.where(ok)[0]
        typ = classify_batch(R2[sel], R3[sel])
        out[root] = prm[sel[np.array([t == 'hybrid' for t in typ], bool)]]
    root = max(out, key=lambda r: len(out[r]))
    P = out[root]

    def valid(Q):
        R2, R3 = hyb_frames(Q, root)
        good = margins(R2, R3) >= -TOL
        if good.all():
            good &= np.array([t == 'hybrid' for t in classify_batch(R2, R3)])
        return good
    seg = longest_segment(P, valid)
    return root, P, seg, valid

def pinwheel_family():
    idx9 = [(i, j) for i in range(3) for j in range(3)]
    counts = {}
    for (i, j), (k, l), (m, n) in ((p, q, r) for p in idx9 for q in idx9 for r in idx9):
        for root in (0, 1):
            prm = rng.uniform(0, 2 * np.pi, (300, 3))
            R2, R3 = pin_frames(prm, (i, j, k, l, m, n), root)
            c = int((margins(R2, R3) >= -TOL).sum())
            if c:
                counts[(i, j, k, l, m, n, root)] = c
    key = max(counts, key=counts.get)
    br, root = key[:6], key[6]
    prm = rng.uniform(0, 2 * np.pi, (200000, 3))
    R2, R3 = pin_frames(prm, br, root)
    ok = margins(R2, R3) >= -TOL
    P = prm[ok]
    P = P[np.array([t == 'pinwheel' for t in classify_batch(*pin_frames(P, br, root))], bool)]

    def valid(Q):
        R2, R3 = pin_frames(Q, br, root)
        good = margins(R2, R3) >= -TOL
        if good.all():
            good &= np.array([t == 'pinwheel' for t in classify_batch(R2, R3)])
        return good
    seg = longest_segment(P, valid)
    return br, root, P, seg, valid, len(counts)

def robust(p, valid, eps=2e-3):
    Q = p + eps * rng.normal(size=(24, p.size))
    return valid(Q).mean() > 0.9

# ------------------------------------------------------------------ meshes (port of sphere-triangles/viewer.html)
def nrm(v):
    return v / np.linalg.norm(v)

def slerp_arc(u, v, n):
    u, v = nrm(u), nrm(v)
    om = np.arccos(np.clip(u @ v, -1, 1))
    if om < 1e-12:
        return [u] * (n + 1)
    return [nrm(np.sin((1 - t) * om) / np.sin(om) * u + np.sin(t * om) / np.sin(om) * v)
            for t in np.linspace(0, 1, n + 1)]

def uv_sphere(radius, nlat, nlon, center=(0, 0, 0)):
    c = np.array(center, float)
    V, Nn = [c + [0, 0, radius], c - [0, 0, radius]], [[0, 0, 1], [0, 0, -1]]
    for i in range(1, nlat):
        th = np.pi * i / nlat
        for j in range(nlon):
            ph = 2 * np.pi * j / nlon
            n = np.array([np.sin(th) * np.cos(ph), np.sin(th) * np.sin(ph), np.cos(th)])
            Nn.append(n); V.append(c + radius * n)
    ring = lambda i, j: 2 + (i - 1) * nlon + (j % nlon)
    I = []
    for j in range(nlon):
        I += [0, ring(1, j), ring(1, j + 1)]
    for i in range(1, nlat - 1):
        for j in range(nlon):
            a, b, cc, d = ring(i, j), ring(i + 1, j), ring(i + 1, j + 1), ring(i, j + 1)
            I += [a, b, cc, a, cc, d]
    for j in range(nlon):
        I += [ring(nlat - 1, j), 1, ring(nlat - 1, j + 1)]
    return np.array(V), np.array(Nn), np.array(I)

def tri_shell(T, radius=1.0030, r_in=0.9965, sub=24):
    v0, v1, v2 = nrm(T[:, 0]), nrm(T[:, 1]), nrm(T[:, 2])
    if np.cross(v0, v1) @ v2 < 0:
        v1, v2 = v2, v1
    pts, idx = [], {}
    for i in range(sub + 1):
        for j in range(sub + 1 - i):
            k = sub - i - j
            idx[(i, j)] = len(pts)
            pts.append(nrm(k / sub * v0 + i / sub * v1 + j / sub * v2))
    pts = np.array(pts); nc = len(pts)
    sub_tris = []
    for i in range(sub):
        for j in range(sub - i):
            a, b, c = idx[(i, j)], idx[(i + 1, j)], idx[(i, j + 1)]
            sub_tris.append((a, b, c))
            if i + j + 1 < sub:
                sub_tris.append((b, idx[(i + 1, j + 1)], c))
    bnd = [idx[(i, 0)] for i in range(sub)] + [idx[(sub - j, j)] for j in range(sub)] + \
          [idx[(0, sub - k)] for k in range(sub)]
    on, inn = pts.copy(), -pts.copy()
    nb = len(bnd)
    for bi in range(nb):
        u = pts[bnd[bi]]
        tau = nrm(pts[bnd[(bi + 1) % nb]] - pts[bnd[(bi - 1) % nb]])
        bn = nrm(np.cross(tau, u))
        on[bnd[bi]] = nrm(u + 1.25 * bn)
        inn[bnd[bi]] = nrm(-u + 1.25 * bn)
    V = np.r_[pts * radius, pts * r_in]
    Nn = np.r_[on, inn]
    I = []
    for a, b, c in sub_tris:
        I += [a, b, c, nc + a, nc + c, nc + b]
    for bi in range(nb):
        u, v = bnd[bi], bnd[(bi + 1) % nb]
        I += [u, nc + u, v, v, nc + u, nc + v]
    return V, Nn, np.array(I)

def border_loop(T, sr=1.0030, tr=0.0085, ns=28, nrad=12):
    v0, v1, v2 = nrm(T[:, 0]), nrm(T[:, 1]), nrm(T[:, 2])
    if np.cross(v0, v1) @ v2 < 0:
        v1, v2 = v2, v1
    pts = slerp_arc(v0, v1, ns)[:-1] + slerp_arc(v1, v2, ns)[:-1] + slerp_arc(v2, v0, ns)[:-1]
    n = len(pts); V, Nn, I = [], [], []
    for i in range(n):
        p, pp, pn = pts[i], pts[i - 1], pts[(i + 1) % n]
        tin = nrm((p - pp) - ((p - pp) @ p) * p)
        tout = nrm((pn - p) - ((pn - p) @ p) * p)
        tau = nrm(tin + tout)
        bh = nrm(np.cross(tau, p))
        ms = 1 / max(tin @ tau, 0.5)
        for j in range(nrad):
            a = 2 * np.pi * j / nrad
            off = np.cos(a) * p + np.sin(a) * ms * bh
            V.append(p * sr + tr * off)
            Nn.append(nrm(np.cos(a) * p + np.sin(a) / ms * bh))
    for i in range(n):
        b0, b1 = i * nrad, ((i + 1) % n) * nrad
        for j in range(nrad):
            jn = (j + 1) % nrad
            a, b, c, d = b0 + j, b1 + j, b1 + jn, b0 + jn
            I += [a, d, b, b, d, c]
    return np.array(V), np.array(Nn), np.array(I)

def merge(ms):
    V, Nn, I, base = [], [], [], 0
    for v, n, i in ms:
        V.append(v); Nn.append(n); I.append(i + base); base += len(v)
    return np.concatenate(V), np.concatenate(Nn), np.concatenate(I)

PALETTE = ['#2563EB', '#DC2626', '#059669', '#D97706', '#7C3AED', '#DB2777', '#0891B2', '#65A30D',
           '#9333EA', '#EA580C']

def rgba(hexc, light=0.0):
    c = np.array([int(hexc[k:k + 2], 16) / 255 for k in (1, 3, 5)])
    c = c * (1 - light) + light
    return [float(x) for x in c] + [1.0]

def pieces(T):
    """a spherical triangle, or the N=1 hemisphere (T = None marks the degenerate case)."""
    return [T]

def scene_parts(model, sub=24):
    parts = [dict(name='unit_sphere', mesh=uv_sphere(0.988, 48, 96), color=[0.86, 0.90, 0.96, 0.20],
                  rough=0.75, metal=0.0, blend=True)]
    borders = []
    for i, entry in enumerate(model['draw']):
        col = PALETTE[i % len(PALETTE)]
        for lift, light in ((0, 0.0), (1, 0.45)):
            shells = [tri_shell(np.array(T), sub=sub) for T in entry[lift]]
            parts.append(dict(name=f"T{i + 1}{'_antipode' if lift else ''}", mesh=merge(shells),
                              color=rgba(col, light), rough=0.38, metal=0.08))
            for T in entry[lift + 2]:
                borders.append(border_loop(np.array(T), 1.0030 + i * 0.00015))
    parts.append(dict(name='triangle_edges', mesh=merge(borders), color=[0.10, 0.12, 0.16, 1.0],
                      rough=0.3, metal=0.15))
    if model['shared_axes']:
        dots = []
        for p in model['shared_axes']:
            for s in (1, -1):
                dots.append(uv_sphere(0.026, 14, 24, s * 1.0030 * np.array(p)))
        parts.append(dict(name='shared_vertices_contacts', mesh=merge(dots), color=[1.0, 0.84, 0.10, 1.0],
                          emissive=[0.22, 0.16, 0.0], rough=0.22, metal=0.45))
    return parts

def write_glb(path, parts, name):
    bviews, accs, mats, meshes, nodes, chunks = [], [], [], [], [], []
    off = 0

    def push(arr, target):
        nonlocal off
        raw = arr.tobytes(); pad = (-len(raw)) % 4
        chunks.append(raw + b'\0' * pad)
        bviews.append(dict(buffer=0, byteOffset=off, byteLength=len(raw), target=target))
        off += len(raw) + pad
        return len(bviews) - 1
    for p in parts:
        V, Nn, I = p['mesh']
        V = V.astype(np.float32); Nn = Nn.astype(np.float32); I = I.astype(np.uint32)
        bv, bn, bi = push(V, 34962), push(Nn, 34962), push(I, 34963)
        a0 = len(accs)
        accs += [dict(bufferView=bv, componentType=5126, count=len(V), type='VEC3',
                      min=V.min(0).tolist(), max=V.max(0).tolist()),
                 dict(bufferView=bn, componentType=5126, count=len(Nn), type='VEC3',
                      min=Nn.min(0).tolist(), max=Nn.max(0).tolist()),
                 dict(bufferView=bi, componentType=5125, count=len(I), type='SCALAR',
                      min=[int(I.min())], max=[int(I.max())])]
        mat = dict(name=p['name'] + '_mat', pbrMetallicRoughness=dict(
            baseColorFactor=p['color'], roughnessFactor=p['rough'], metallicFactor=p['metal']),
            doubleSided=False)
        if p.get('blend'):
            mat['alphaMode'] = 'BLEND'
        if p.get('emissive'):
            mat['emissiveFactor'] = p['emissive']
        mats.append(mat)
        meshes.append(dict(name=p['name'], primitives=[dict(attributes=dict(POSITION=a0, NORMAL=a0 + 1),
                                                             indices=a0 + 2, material=len(mats) - 1, mode=4)]))
        nodes.append(dict(name=p['name'], mesh=len(meshes) - 1))
    nodes.append(dict(name=name, children=list(range(len(nodes)))))
    gltf = dict(asset=dict(version='2.0', generator='programs/rp2_viewer/make_rp2_glb.py (watertight shells)'),
                scene=0, scenes=[dict(name='Scene', nodes=[len(nodes) - 1])], nodes=nodes, meshes=meshes,
                materials=mats, accessors=accs, bufferViews=bviews, buffers=[dict(byteLength=off)])
    js = json.dumps(gltf, separators=(',', ':')).encode()
    js += b' ' * ((-len(js)) % 4)
    binb = b''.join(chunks)
    total = 12 + 8 + len(js) + 8 + len(binb)
    with open(path, 'wb') as f:
        f.write(struct.pack('<III', 0x46546C67, 2, total))
        f.write(struct.pack('<II', len(js), 0x4E4F534A)); f.write(js)
        f.write(struct.pack('<II', len(binb), 0x004E4942)); f.write(binb)
    return total

# ------------------------------------------------------------------ models
def as_list(M):
    return np.round(np.asarray(M, float), 12).tolist()

def model(mid, title, group, Ts, edge_cos, lean, numerical, params, expect=None, badge='Lean',
          degenerate=False):
    if degenerate:
        p = [np.array([np.cos(a), np.sin(a), 0.0]) for a in np.radians([0, 120, 240])]
        z = np.array([0, 0, 1.0])
        up = [np.array([z, p[k], p[(k + 1) % 3]]).T for k in range(3)]
        down = [-T for T in up]
        draw = [[[as_list(T) for T in up], [as_list(T) for T in down],
                 [as_list(T) for T in up], [as_list(T) for T in down]]]
        tri_vertices = [as_list(np.array(p).T)]
        rep = verify(None, None, degenerate=True)
        axes = []
    else:
        draw = [[[as_list(T)], [as_list(neg(T))], [as_list(T)], [as_list(neg(T))]] for T in Ts]
        tri_vertices = [as_list(T) for T in Ts]
        rep = verify(Ts, edge_cos, expect)
        axes = [as_list(p) for p in shared_axes(Ts)]
    return dict(id=mid, title=title, group=group, N=len(draw), lean=lean, numerical=numerical,
                params=params, verification=rep, badge=badge, draw=draw, triangles=tri_vertices,
                shared_axes=axes, glb=f'models/{mid}.glb', degenerate=degenerate)

def main():
    outdir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', '..', 'docs', 'viewer')
    os.makedirs(os.path.join(outdir, 'models'), exist_ok=True)
    E = np.eye(3)
    models = []
    models.append(model(
        'rp2_n1_hemisphere', 'N = 1: hemisphere and its antipode (degenerate)', 'n12', None, None,
        'Lean: rp2_n1 (every equilateral triangle is an RP2 packing by itself, so the supremum is 180 deg, '
        'not attained) and rp2_n1_degenerate (a hemisphere and its antipodal hemisphere have disjoint interiors).',
        'Picture only: the limiting triangle with its three vertices on the equator.',
        dict(theta='180 deg (degenerate)', vertices='equator at 0, 120, 240 deg'), degenerate=True))
    models.append(model(
        'rp2_n2_shared', 'N = 2, shared type (common RP2 vertex)', 'n12', [E, Rx(np.radians(135))], 0.0,
        'Lean: theta*(2) = 90 deg (rp2_n2_sharp_bound); every optimal pair is shared or mixed '
        '(rp2_n2_classification); the converse rp2_n2_of_quarters.',
        'This example (T2 turned 135 deg about the common vertex e1) is checked numerically.',
        dict(theta='90 deg', T1='E', T2='Rx(135 deg)'), expect='shared'))
    models.append(model(
        'rp2_n2_mixed', 'N = 2, mixed type (no common vertex)', 'n12', [E, HYB_T3], 0.0,
        'Lean: rp2_n2_classification (mixed type: a vertex of one triangle lies on an edge of the other).',
        'This exact rational pair (pair 1-3 of n3Hybrid) is checked numerically here.',
        dict(theta='90 deg', T1='E', T2='T3 of n3Hybrid (rational)'), expect='mixed'))
    models.append(model(
        'rp2_n3_fan_lean', 'N = 3 fan (Lean n3Fan)', 'n3', octUpper[:3], 0.0,
        'Lean: n3Fan, n3Fan_isFan (three octahedron octants with common vertex e3); '
        'rp2_n3_classification (every optimal 3-packing is a fan, hybrid, or pinwheel).',
        'None.', dict(theta='90 deg', triangles='octTri(t,t,t), octTri(f,t,t), octTri(f,f,t)'), expect='fan'))
    models.append(model(
        'rp2_n3_fan_generic', 'N = 3 fan, generic (turned 110 and 220 deg)', 'n3',
        [E, Rx(np.radians(110)), Rx(np.radians(220))], 0.0,
        'Lean: the type (rp2_n3_classification).',
        'Fans form a 2-simplex of gaps between the three 90-deg wedges about the common vertex (elementary, not in '
        'Lean); this example is checked numerically.', dict(theta='90 deg', T2='Rx(110 deg)', T3='Rx(220 deg)'),
        expect='fan', badge='Lean type'))
    models.append(model(
        'rp2_n3_hybrid_exact', 'N = 3 hybrid, exact rational (Lean n3Hybrid)', 'n3', [E, HYB_T2, HYB_T3], 0.0,
        'Lean: n3Hybrid, n3Hybrid_isHybrid (rational vertices, 12 rational separating normals).',
        'Hybrids form a 2-dimensional family (numerical only).',
        dict(theta='90 deg', cos_b='-8/17', sin_b='-15/17', b_deg=float(np.degrees(np.arctan2(-15, -8)) % 360),
             T3='[[-495/1073,-56/65,14784/69745],[0,264/1105,1073/1105],[-952/1073,99/221,-26136/237133]]'),
        expect='hybrid'))

    print('sampling the hybrid family ...', flush=True)
    hroot, HP, hseg, hvalid = hybrid_family()
    reps_h = []
    for target in (200.0, 262.0):
        order = np.argsort(np.abs((np.degrees(HP[:, 0]) % 360) - target))
        for s in order[:400]:
            if robust(HP[s], hvalid):
                reps_h.append(HP[s]); break
    for n, p in enumerate(reps_h):
        R2, R3 = hyb_frames(p[None], hroot)
        models.append(model(
            f'rp2_n3_hybrid_{n + 1}', f'N = 3 hybrid, numerical sample {n + 1} (b = {np.degrees(p[0]) % 360:.1f} deg)',
            'n3', [E, R2[0], R3[0]], 0.0, 'Lean: the type (rp2_n3_classification).',
            'Numerical sample of the 2-dim hybrid family: T2 = Rx(b) shares e1 with T1; T3 satisfies '
            'T3[1,0] = 0 and (Rx(b)^T T3)[2,1] = 0 (vertex-orthogonality equations).',
            dict(theta='90 deg', b_deg=float(np.degrees(p[0]) % 360), a_deg=float(np.degrees(p[1]) % 360),
                 branch=list(HB), root=int(hroot)), expect='hybrid', badge='numerical'))

    models.append(model(
        'rp2_n3_pinwheel_lean', 'N = 3 pinwheel, C3-symmetric (Lean pinwheel)', 'n3', PIN, 0.0,
        'Lean: pinwheel, pinwheel_isPinwheel, pinwheel_no_shared_vertex (vertices (-12,-3,4)/13, '
        '(57,-20,156)/sqrt(27985), (-388,2100,411)/(13 sqrt(27985)), cyclically permuted).',
        'Pinwheels form a 3-dimensional family (numerical only).',
        dict(theta='90 deg', symmetry='C3 about (1,1,1)'), expect='pinwheel'))
    print('sampling the pinwheel family ...', flush=True)
    pbr, proot, PP, pseg, pvalid, nbranch = pinwheel_family()
    reps_p = []
    for s in rng.permutation(len(PP)):
        if robust(PP[s], pvalid) and all(np.linalg.norm(PP[s] - q) > 0.8 for q in reps_p):
            reps_p.append(PP[s])
        if len(reps_p) == 2:
            break
    for n, p in enumerate(reps_p):
        R2, R3 = pin_frames(p[None], pbr, proot)
        models.append(model(
            f'rp2_n3_pinwheel_{n + 1}', f'N = 3 pinwheel, generic numerical sample {n + 1}', 'n3',
            [E, R2[0], R3[0]], 0.0, 'Lean: the type (rp2_n3_classification).',
            'Numerical sample of the 3-dim pinwheel family: T2[i,j] = 0, T3[k,l] = 0, T2_m . T3_n = 0.',
            dict(theta='90 deg', branch_ijklmn=list(pbr), root=int(proot),
                 params_deg=[float(x) for x in np.degrees(p) % 360]), expect='pinwheel', badge='numerical'))

    models.append(model(
        'rp2_n4_octahedron', 'N = 4: regular octahedron (8 triangles on S2)', 'n410', octUpper, 0.0,
        'Lean: rp2_n4_sharp_bound and rp2_n4_octahedron (theta*(4) = 90 deg, the octahedron is the unique optimum).',
        'None.', dict(theta='90 deg', triangles='the four upper octants octUpper')))
    models.append(model(
        'rp2_n10_icosahedron', 'N = 10: regular icosahedron (20 triangles on S2)', 'n410', icosa_faces(),
        1 / np.sqrt(5),
        'Lean: rp2_n10_sharp_bound, icoRP2 (theta*(10) = 72 deg, attained by the icosahedron).',
        'Uniqueness is conjectured (in progress).', dict(theta='72 deg', edge_cos='1/sqrt(5)')))

    # morph frames
    def path(seg, frames_fn, n=121):
        L, a, b = seg
        s = (1 - np.cos(np.linspace(0, np.pi, n))) / 2
        Q = a * (1 - s[:, None]) + b * s[:, None]
        R2, R3 = frames_fn(Q)
        fr_ = []
        worst = {'max_overlap_lp': 0.0, 'min_sep_margin': 1.0}
        for q in range(n):
            Ts = [E, R2[q], R3[q]]
            exp = 'hybrid' if frames_fn.__name__ == 'hf' else 'pinwheel'
            r = verify(Ts, 0.0, exp)
            worst['max_overlap_lp'] = max(worst['max_overlap_lp'], r['max_overlap_lp'])
            worst['min_sep_margin'] = min(worst['min_sep_margin'], r['min_sep_margin'])
            fr_.append([as_list(T) for T in Ts])
        return fr_, worst, Q

    def hf(Q):
        return hyb_frames(Q, hroot)

    def pf(Q):
        return pin_frames(Q, pbr, proot)
    hfr, hworst, hQ = path(hseg, hf)
    pfr, pworst, pQ = path(pseg, pf)
    morphs = [
        dict(id='morph_hybrid', title='Hybrid family: continuous morph (numerical)', frames=hfr,
             verification=dict(frames=len(hfr), all_valid_hybrids=True, **hworst),
             params=dict(branch=list(HB), root=int(hroot),
                         b_deg_range=[float(np.degrees(hQ[0, 0]) % 360), float(np.degrees(hQ[-1, 0]) % 360)],
                         a_deg_range=[float(np.degrees(hQ[0, 1]) % 360), float(np.degrees(hQ[-1, 1]) % 360)]),
             caption='T1 = E and T2 = Rx(b) share the vertex e1 (gold) throughout; T3 moves along a straight '
                     'segment in the 2-dim (b, a) parameter space. Every frame is checked numerically '
                     '(type hybrid, interiors disjoint). The family dimension 2 is numerical.'),
        dict(id='morph_pinwheel', title='Pinwheel family: continuous morph (numerical)', frames=pfr,
             verification=dict(frames=len(pfr), all_valid_pinwheels=True, **pworst),
             params=dict(branch_ijklmn=list(pbr), root=int(proot),
                         start_deg=[float(x) for x in np.degrees(pQ[0]) % 360],
                         end_deg=[float(x) for x in np.degrees(pQ[-1]) % 360]),
             caption='T1 = E fixed; T2 and T3 move along a straight segment in the 3-dim parameter space of '
                     'one index branch (T2[i,j] = 0, T3[k,l] = 0, T2_m . T3_n = 0). No two triangles share a '
                     'vertex in any frame. Every frame is checked numerically. The family dimension 3 is numerical.')]
    for m in morphs:
        m['glb'] = None

    sizes = {}
    for m in models:
        sizes[m['id']] = write_glb(os.path.join(outdir, m['glb']), scene_parts(m), m['id'])
        m['glb_bytes'] = sizes[m['id']]
    data = dict(models=models, morphs=morphs, palette=PALETTE,
                sampling=dict(hybrid_valid_samples=int(len(HP)), pinwheel_valid_samples=int(len(PP)),
                              pinwheel_branches_with_valid_samples=int(nbranch)))
    with open(os.path.join(outdir, 'rp2_data.json'), 'w') as f:
        json.dump(data, f)
    for m in models:
        v = m['verification']
        print(f"{m['id']:24s} ok={v['ok']} type={v.get('type', '-'):9s} lp={v.get('max_overlap_lp', 0):.1e} "
              f"sep={v.get('min_sep_margin', float('nan')):.1e} ang=[{v.get('angle_min', 180):.4f},"
              f"{v.get('angle_max', 180):.4f}] glb={m['glb_bytes']} params={m['params']}")
    for m in morphs:
        print(m['id'], m['verification'], m['params'])
    print('sampling', data['sampling'])

if __name__ == '__main__':
    main()
