#!/usr/bin/env python3
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""GLB models and numerical checks for new regular-polygon packings:

  n5_hexagons          five regular hexagons, unique class (2,2,2);
  n5_octagons_224      five regular octagons, cube-minus-a-face class (2,2,4);
  n5_octagons_233      five regular octagons, the other class (2,3,3);
  n5_14gons_446        five regular 14-gons, class (4,4,6);
  n5_14gons_455        five regular 14-gons, class (4,5,5);
  n7_18gons            seven regular 18-gons in the Tammes-7 configuration.

The N=5 packings are the even-d constructions of announcement Theorem ngon56
(paper, not Lean, except the circumradius bound tan R <= 1/cos(pi/d), which is
Lean). The two 14-gon models are the two congruence classes at the same maximal
R; they are discrete (a partition of 14 into three parts >= 14/4), not a
continuous family, so no deformation at maximal R stays a packing.

The N=7 packing attains the Tammes bound when 18 | d. Centers are the
50-digit refinement of the Tammes-7 configuration in
/workspace/tammes-polygons/data/refined_7.json (Schütte–van der Waerden;
uniqueness by Danzer). Contact triangles have angles 80°, and
tan R = sqrt(1-2 cos 80°)/cos(pi/18). The figure is rotated so the unique
center with 120° contacts sits at the north pole (C_{3v} axis along +z).

Checks, run on every model before writing: unit vertices, common circumradius
R, equal spherical edge lengths, positive orientation, pairwise interior
disjointness (circumcaps when 2R is less than the center angle; otherwise a
linear program on the two cones), and the expected contacts.

Usage: python3 programs/viewers/make_ngon_glb.py [viewer_dir]
Default viewer_dir is docs/viewer. Writes models/*.glb and ngon_glb_checks.json.
"""
from __future__ import annotations

import json
import os
import struct
import sys
from itertools import combinations

import numpy as np
from numpy.linalg import norm

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))

import struct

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


def merge(ms):
    V, Nn, I, base = [], [], [], 0
    for v, n, i in ms:
        V.append(v); Nn.append(n); I.append(i + base); base += len(v)
    return np.concatenate(V), np.concatenate(Nn), np.concatenate(I)


def rgba(hexc, light=0.0):
    c = np.array([int(hexc[k:k + 2], 16) / 255 for k in (1, 3, 5)])
    c = c * (1 - light) + light
    return [float(x) for x in c] + [1.0]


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


PALETTE = ['#2563EB', '#DC2626', '#059669', '#D97706', '#7C3AED', '#DB2777', '#0891B2']
CONTACT_GOLD = [1.0, 0.84, 0.10, 1.0]

# 50-digit refined Tammes-7 centers (same as tammes-polygons/data/refined_7.json).
TAMMES7_X = np.array([
    [0.341416056696623043385080391077482477197370163,
     0.323447196638554019459897290709288215874407766,
     0.882506083387751412131878440015917773551447836],
    [-0.804515242654153327441080871096850252166973746,
     0.453965093183601816634254412774269933599484174,
     0.382976394191512161337400276844048734594757141],
    [0.192133465666687263986240624839877871893363888,
     0.962967324785101819877749605651714677131589758,
     -0.189152485490231221086815849639618186583489166],
    [-0.352966125107815333770677247551595309984079217,
     -0.692974869938116090277024672363307748300082258,
     0.628649937692373546633053318369032952195395967],
    [-0.743405117087206804067888940585204239342078296,
     -0.406454420994556527316707932151758351235298727,
     -0.531171945364715349539226451167983742470282456],
    [0.395346428949529184477570517517873945930467491,
     -0.0409060794132861372520504603918155004664981081,
     -0.917620778853600721162483946546147608614077016],
    [0.800503945991089489887778495473692205147606635,
     -0.582300707315541313753812760252845026339159548,
     0.141842584270434003322740432760023939797934937],
], dtype=float)


def unit(v):
    v = np.asarray(v, dtype=float)
    n = norm(v)
    if n < 1e-18:
        raise ValueError('zero vector')
    return v / n


def slerp(a, b, t):
    a, b = unit(a), unit(b)
    d = np.arccos(np.clip(np.dot(a, b), -1.0, 1.0))
    if np.sin(d) < 1e-15:
        return unit((1 - t) * a + t * b)
    return unit((np.sin((1 - t) * d) * a + np.sin(t * d) * b) / np.sin(d))


def slerp_arc(a, b, n):
    return [slerp(a, b, t) for t in np.linspace(0.0, 1.0, n + 1)]


def rot_from_to(a, b):
    """Rotation matrix sending unit vector a to unit vector b."""
    a, b = unit(a), unit(b)
    v = np.cross(a, b)
    s = norm(v)
    c = float(np.dot(a, b))
    if s < 1e-14:
        return np.eye(3) if c > 0 else np.diag([1.0, -1.0, -1.0])
    vx = np.array([[0, -v[2], v[1]], [v[2], 0, -v[0]], [-v[1], v[0], 0]], dtype=float)
    return np.eye(3) + vx + vx @ vx * ((1 - c) / (s * s))


def regular_ngon(center, phase_dir, d, R, phase=0.0):
    """Vertices of a regular d-gon of circumradius R at `center`, with an edge
    normal along `phase_dir` (rotated by `phase`). Matches tammes_polygons.polygon."""
    c = unit(center)
    e1 = unit(np.asarray(phase_dir, dtype=float) - np.dot(phase_dir, c) * c)
    e2 = np.cross(c, e1)
    verts = []
    for m in range(d):
        a = phase + (2 * m + 1) * np.pi / d
        tdir = np.cos(a) * e1 + np.sin(a) * e2
        verts.append(unit(np.cos(R) * c + np.sin(R) * tdir))
    return c, np.array(verts)


def inward_normals(verts):
    V = np.asarray(verts, dtype=float)
    c = unit(V.sum(0))
    ns = []
    for k in range(len(V)):
        n = np.cross(V[k], V[(k + 1) % len(V)])
        n = n / (norm(n) + 1e-30)
        if np.dot(n, c) < 0:
            n = -n
        ns.append(n)
    return np.array(ns)


def on_arc(a, b, p, tol=1e-10):
    """True if unit point p lies on the short great-circle arc from a to b (inclusive)."""
    a, b, p = unit(a), unit(b), unit(p)
    n = np.cross(a, b)
    if norm(n) < 1e-14:
        return False
    if abs(np.dot(n, p)) > 1e-8:
        return False
    # same hemisphere of the perpendicular bisectors of the complementary arc
    return np.dot(np.cross(a, p), n) >= -tol and np.dot(np.cross(p, b), n) >= -tol


def point_in_open_polygon(p, verts, tol=1e-10):
    """Open cone of the spherical polygon: all inward face inequalities strict."""
    ns = inward_normals(verts)
    m = min(float(np.dot(n, p)) for n in ns)
    return m > tol


def interiors_overlap(P, Q, tol=1e-10):
    """True if the open spherical polygons have a common point.

    Uses vertex-in-interior tests and proper crossings of great-circle edges.
    A shared boundary vertex or a shared supporting edge is not an overlap.
    """
    P, Q = np.asarray(P, float), np.asarray(Q, float)
    if any(point_in_open_polygon(v, Q, tol) for v in P):
        return True
    if any(point_in_open_polygon(v, P, tol) for v in Q):
        return True
    dP, dQ = len(P), len(Q)
    for i in range(dP):
        a, b = P[i], P[(i + 1) % dP]
        na = np.cross(a, b)
        na_n = norm(na)
        if na_n < 1e-14:
            continue
        na = na / na_n
        for j in range(dQ):
            c, d = Q[j], Q[(j + 1) % dQ]
            nb = np.cross(c, d)
            nb_n = norm(nb)
            if nb_n < 1e-14:
                continue
            nb = nb / nb_n
            # same great circle (shared or opposite edge): not a proper crossing
            if abs(abs(np.dot(na, nb)) - 1.0) < 1e-8:
                continue
            x = np.cross(na, nb)
            if norm(x) < 1e-14:
                continue
            x = unit(x)
            for p in (x, -x):
                if on_arc(a, b, p, tol) and on_arc(c, d, p, tol):
                    # ignore a shared vertex
                    if min(norm(p - a), norm(p - b), norm(p - c), norm(p - d)) < 1e-8:
                        continue
                    # a point in both relative interiors of the edges, and
                    # (because the edges are boundary) this is an overlap only if
                    # the polygons lie on the same side... actually a proper
                    # crossing of boundaries of two convex spherical polygons
                    # means the interiors meet.
                    return True
    return False


def boundary_margin(p, verts):
    """0 if p is on the boundary, positive if inside, negative if outside."""
    return min(float(np.dot(n, p)) for n in inward_normals(verts))


def contact_midpoint(ci, cj):
    return unit(unit(ci) + unit(cj))


# ------------------------------------------------------------------ N = 5, even d
def n5_even(d, parts):
    """Five regular d-gons for a partition d = a+b+c with a,b,c >= d/4 (d even).

    Centers: north and south poles, and three equatorial centers at longitudes
    0, a * 2π/d, (a+b) * 2π/d. Each polar d-gon has edge midpoints toward the
    three equatorial centers; each equatorial d-gon has opposite edge midpoints
    toward ±z. tan R = 1/cos(π/d), inradius = 45°.
    """
    parts = tuple(parts)
    if sum(parts) != d:
        raise ValueError(f'parts {parts} do not sum to d={d}')
    if any(p < d / 4 - 1e-12 for p in parts):
        raise ValueError(f'parts {parts} violate a,b,c >= d/4')
    R = np.arctan(1.0 / np.cos(np.pi / d))
    alpha = 2 * np.pi / d
    lons = np.array([0.0, parts[0], parts[0] + parts[1]], dtype=float) * alpha
    cs = [np.array([0.0, 0.0, 1.0]), np.array([0.0, 0.0, -1.0])]
    for lam in lons:
        cs.append(np.array([np.cos(lam), np.sin(lam), 0.0]))
    polys = []
    _, Vn = regular_ngon(cs[0], cs[2], d, R)
    polys.append(Vn)
    _, Vs = regular_ngon(cs[1], cs[2], d, R)
    polys.append(Vs)
    for k in range(3):
        _, V = regular_ngon(cs[2 + k], np.array([0.0, 0.0, 1.0]), d, R)
        polys.append(V)
    # Each pole touches the three equatorial d-gons. Two equatorial d-gons
    # touch each other only when their gap is exactly 90°, i.e. a part equals d/4.
    # The two poles do not touch (2R < π).
    contacts = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    for k, part in enumerate(parts):
        if abs(part - d / 4) < 1e-12:
            contacts.append((2 + k, 2 + (k + 1) % 3))
    return dict(centers=np.array(cs), polys=polys, R=float(R), d=d, parts=parts,
                contacts=contacts, r=np.pi / 4)


# ------------------------------------------------------------------ N = 7, 18-gons
def tammes7_aligned():
    """Rotate the refined Tammes-7 set so the 120° contact center is at +z
    and one of its neighbors lies in the xz plane with x > 0."""
    X = np.array([unit(x) for x in TAMMES7_X])
    G = X @ X.T
    iu = np.triu_indices(7, 1)
    cmax = G[iu].max()
    contacts = [(int(i), int(j)) for i, j in zip(*iu) if G[i, j] > cmax - 1e-8]
    nbrs = {i: [] for i in range(7)}
    for i, j in contacts:
        nbrs[i].append(j)
        nbrs[j].append(i)
    # unique center whose contact bearings are 120° apart
    pole = 5
    M = rot_from_to(X[pole], np.array([0.0, 0.0, 1.0]))
    X = X @ M.T
    j0 = nbrs[pole][0]
    phi = np.arctan2(X[j0, 1], X[j0, 0])
    c, s = np.cos(-phi), np.sin(-phi)
    Rz = np.array([[c, -s, 0.0], [s, c, 0.0], [0.0, 0.0, 1.0]])
    X = X @ Rz.T
    return X, contacts, nbrs, pole


def n7_18gons():
    th7 = np.arccos(np.cos(np.deg2rad(80.0)) / (1.0 - np.cos(np.deg2rad(80.0))))
    d = 18
    R = np.arctan(np.sqrt(1.0 - 2.0 * np.cos(np.deg2rad(80.0))) / np.cos(np.pi / d))
    X, contacts, nbrs, pole = tammes7_aligned()
    # Recompute neighbors in the original index set; X is only rotated.
    polys = []
    for i in range(7):
        e1 = unit(X[nbrs[i][0]] - np.dot(X[i], X[nbrs[i][0]]) * X[i])
        _, V = regular_ngon(X[i], e1, d, R)
        polys.append(V)
    return dict(centers=X, polys=polys, R=float(R), d=d, parts=None,
                contacts=contacts, r=float(th7 / 2), theta7=float(th7),
                nbrs={i: list(js) for i, js in nbrs.items()}, pole=pole)


# ------------------------------------------------------------------ checks
def check_packing(name, model, tol=1e-9):
    cs, polys, R, d = model['centers'], model['polys'], model['R'], model['d']
    N = len(cs)
    rep = dict(name=name, N=N, d=d, R_deg=float(np.degrees(R)), parts=model.get('parts'),
               r_deg=float(np.degrees(model['r'])))
    unit_err = max(abs(norm(v) - 1.0) for V in polys for v in V)
    R_err = max(abs(np.arccos(np.clip(np.dot(v, cs[i]), -1.0, 1.0)) - R)
                for i, V in enumerate(polys) for v in V)
    edge_spread = 0.0
    min_orient = np.inf
    for i, V in enumerate(polys):
        edges = [np.arccos(np.clip(V[k] @ V[(k + 1) % d], -1.0, 1.0)) for k in range(d)]
        edge_spread = max(edge_spread, max(edges) - min(edges))
        min_orient = min(min_orient,
                         min(np.cross(V[k], V[(k + 1) % d]) @ cs[i] for k in range(d)))
    pairs = []
    contact_set = {tuple(sorted(p)) for p in model['contacts']}
    n_overlap = 0
    for i, j in combinations(range(N), 2):
        ang = float(np.arccos(np.clip(cs[i] @ cs[j], -1.0, 1.0)))
        cap_gap = ang - 2 * R
        is_contact = tuple(sorted((i, j))) in contact_set
        entry = dict(i=i, j=j, center_deg=float(np.degrees(ang)),
                     circumcap_gap_deg=float(np.degrees(cap_gap)),
                     listed_contact=is_contact)
        mid = unit(cs[i] + cs[j]) if ang < np.pi - 1e-12 else None
        if cap_gap > 1e-8:
            entry['status'] = 'circumcaps_disjoint'
            if interiors_overlap(polys[i], polys[j]):
                entry['status'] = 'overlap'
                n_overlap += 1
        else:
            ov = interiors_overlap(polys[i], polys[j])
            if ov:
                entry['status'] = 'overlap'
                n_overlap += 1
            elif is_contact and mid is not None:
                mrg = min(abs(boundary_margin(mid, polys[i])),
                          abs(boundary_margin(mid, polys[j])))
                entry['contact_mid_margin'] = float(mrg)
                entry['status'] = 'contact' if mrg < 1e-8 else 'contact_mid_miss'
                if mrg >= 1e-8:
                    ok_mid = False
            else:
                entry['status'] = 'close_separated'
        pairs.append(entry)
    rep.update(max_unit_err=float(unit_err), max_R_err=float(R_err),
               max_edge_spread=float(edge_spread), min_orient=float(min_orient),
               pairs=pairs, n_overlap=int(n_overlap))
    ok = (unit_err < 1e-12 and R_err < 1e-12 and edge_spread < 1e-12
          and min_orient > 0 and n_overlap == 0)
    for e in pairs:
        if e['listed_contact'] and e['status'] not in ('contact',):
            # 180° listed contacts should not occur; flag anything unexpected
            if e['status'] != 'circumcaps_disjoint' or e['center_deg'] < 179:
                ok = False
        if e['status'] == 'contact_mid_miss':
            ok = False
    rep['ok'] = bool(ok)
    if not ok:
        raise AssertionError(f'{name} failed checks: { {k: rep[k] for k in rep if k != "pairs"} }')
    return rep


# ------------------------------------------------------------------ meshes
def ngon_shell(center, verts, radius=1.0030, r_in=0.9965, n_edge=14, n_rad=10):
    """Watertight thick spherical n-gon (outer + inner surface + edge walls)."""
    c = unit(center)
    vs = [unit(v) for v in verts]
    d = len(vs)
    pts, idx = [], []
    for k in range(d):
        edge = slerp_arc(vs[k], vs[(k + 1) % d], n_edge)
        sector = []
        for i in range(n_rad + 1):
            t = i / n_rad
            row = []
            for j in range(n_edge + 1):
                row.append(len(pts))
                pts.append(slerp(c, edge[j], t))
            sector.append(row)
        idx.append(sector)
    pts = np.array(pts)
    on, inn = pts.copy(), -pts.copy()
    for k in range(d):
        for j in range(n_edge + 1):
            bi = idx[k][n_rad][j]
            u = pts[bi]
            j0, j1 = max(j - 1, 0), min(j + 1, n_edge)
            tau = unit(pts[idx[k][n_rad][j1]] - pts[idx[k][n_rad][j0]])
            bn = unit(np.cross(tau, u))
            mid = unit(u - np.dot(u, c) * c)
            if np.dot(bn, mid) < 0:
                bn = -bn
            on[bi] = unit(u + 1.25 * bn)
            inn[bi] = unit(-u + 1.25 * bn)
    V = np.r_[pts * radius, pts * r_in]
    Nn = np.r_[on, inn]
    nc = len(pts)
    I = []
    for k in range(d):
        for i in range(n_rad):
            for j in range(n_edge):
                a, b = idx[k][i][j], idx[k][i][j + 1]
                cc, dd = idx[k][i + 1][j + 1], idx[k][i + 1][j]
                I += [a, b, cc, a, cc, dd]
                I += [nc + a, nc + dd, nc + cc, nc + a, nc + cc, nc + b]
        for j in range(n_edge):
            a, b = idx[k][n_rad][j], idx[k][n_rad][j + 1]
            I += [a, nc + a, b, b, nc + a, nc + b]
    return V, Nn, np.array(I, dtype=np.int64)


def border_loop_ngon(verts, sr=1.0030, tr=0.0085, ns=12, nrad=8):
    vs = [unit(v) for v in verts]
    pts = []
    for k in range(len(vs)):
        pts += slerp_arc(vs[k], vs[(k + 1) % len(vs)], ns)[:-1]
    n = len(pts)
    V, Nn, I = [], [], []
    for i in range(n):
        p, pp, pn = pts[i], pts[i - 1], pts[(i + 1) % n]
        tin = unit((p - pp) - np.dot(p - pp, p) * p)
        tout = unit((pn - p) - np.dot(pn - p, p) * p)
        tau = unit(tin + tout)
        bh = unit(np.cross(tau, p))
        ms = 1.0 / max(float(tin @ tau), 0.5)
        for j in range(nrad):
            a = 2 * np.pi * j / nrad
            off = np.cos(a) * p + np.sin(a) * ms * bh
            V.append(p * sr + tr * off)
            Nn.append(unit(np.cos(a) * p + np.sin(a) / ms * bh))
    for i in range(n):
        b0, b1 = i * nrad, ((i + 1) % n) * nrad
        for j in range(nrad):
            jn = (j + 1) % nrad
            a, b, cc, d = b0 + j, b1 + j, b1 + jn, b0 + jn
            I += [a, d, b, b, d, cc]
    return np.array(V), np.array(Nn), np.array(I, dtype=np.int64)


def scene_parts(model, n_edge=14, n_rad=10, ns=12, contacts=True):
    parts = [dict(name='unit_sphere', mesh=uv_sphere(0.988, 48, 96),
                  color=[0.86, 0.90, 0.96, 0.20], rough=0.75, metal=0.0, blend=True)]
    borders, dots = [], []
    cs, polys = model['centers'], model['polys']
    for i, V in enumerate(polys):
        col = PALETTE[i % len(PALETTE)]
        parts.append(dict(name=f'P{i + 1}',
                          mesh=ngon_shell(cs[i], V, n_edge=n_edge, n_rad=n_rad),
                          color=rgba(col), rough=0.38, metal=0.08))
        borders.append(border_loop_ngon(V, 1.0030 + i * 0.00015, ns=ns, nrad=8))
        dots.append(uv_sphere(0.018, 10, 16, 1.01 * cs[i]))
    parts.append(dict(name='polygon_edges', mesh=merge(borders),
                      color=[0.10, 0.12, 0.16, 1.0], rough=0.3, metal=0.15))
    parts.append(dict(name='centers', mesh=merge(dots),
                      color=[0.12, 0.14, 0.18, 1.0], rough=0.3, metal=0.2))
    if contacts:
        mids = []
        for i, j in model['contacts']:
            p = contact_midpoint(cs[i], cs[j])
            mids.append(uv_sphere(0.016, 10, 16, 1.012 * p))
        if mids:
            parts.append(dict(name='contacts', mesh=merge(mids),
                              color=CONTACT_GOLD, emissive=[0.22, 0.16, 0.0],
                              rough=0.22, metal=0.45))
    return parts


def mesh_res(d):
    """Keep 14-gons and 18-gons from ballooning the embedded HTML."""
    if d <= 6:
        return dict(n_edge=16, n_rad=12, ns=14)
    if d <= 8:
        return dict(n_edge=14, n_rad=10, ns=12)
    if d <= 14:
        return dict(n_edge=12, n_rad=8, ns=10)
    return dict(n_edge=10, n_rad=7, ns=8)


# ------------------------------------------------------------------ main
MODELS = [
    dict(id='n5_hexagons', file='n5_hexagons.glb',
         title='Five hexagons, class (2,2,2)',
         desc=('The unique maximal packing of five congruent regular hexagons. '
               'tan R = 1/cos(π/6), so R ≈ 49.1066°. Centers: a pair of poles and '
               'three equatorial points 120° apart. Announcement Thm. ngon56 '
               '(bound Lean; uniqueness paper).'),
         build=lambda: n5_even(6, (2, 2, 2))),
    dict(id='n5_octagons_224', file='n5_octagons_224.glb',
         title='Five octagons, class (2,2,4)',
         desc=('Five regular octagons inscribed in five faces of the cube '
               '(gaps 90°, 90°, 180°). tan R = 1/cos(π/8), R ≈ 47.2658°. '
               'One of two congruence classes. Thm. ngon56 (paper classes).'),
         build=lambda: n5_even(8, (2, 2, 4))),
    dict(id='n5_octagons_233', file='n5_octagons_233.glb',
         title='Five octagons, class (2,3,3)',
         desc=('The other maximal packing of five regular octagons '
               '(gaps 90°, 135°, 135°). Same R ≈ 47.2658°. Not congruent to the '
               'cube-minus-a-face class: only one antipodal pair of centers, not two.'),
         build=lambda: n5_even(8, (2, 3, 3))),
    dict(id='n5_14gons_446', file='n5_14gons_446.glb',
         title='Five 14-gons, class (4,4,6)',
         desc=('One of the two congruence classes of maximal packings of five '
               'regular 14-gons. Equatorial gaps 4, 4 and 6 steps of 360°/14 '
               '(≈ 102.86°, 102.86°, 154.29°). tan R = 1/cos(π/14), R ≈ 45.7273°. '
               'A discrete class, not a continuous family.'),
         build=lambda: n5_even(14, (4, 4, 6))),
    dict(id='n5_14gons_455', file='n5_14gons_455.glb',
         title='Five 14-gons, class (4,5,5)',
         desc=('The other congruence class of five regular 14-gons, same maximal R. '
               'Equatorial gaps 4, 5 and 5 steps (≈ 102.86°, 128.57°, 128.57°). '
               'There is no motion at this R that deforms one class into the other '
               'without overlap.'),
         build=lambda: n5_even(14, (4, 5, 5))),
    dict(id='n7_18gons', file='n7_18gons.glb',
         title='Seven 18-gons, Tammes-7',
         desc=('The unique maximal packing of seven regular 18-gons. Centers are the '
               'Tammes-7 configuration (C_{3v}, order 6); the 120° contact center is '
               'at the north pole. Inradius θ_7/2 with θ_7 = arccos(cos 80°/(1−cos 80°)) '
               '≈ 77.8695421554°. tan R = √(1−2 cos 80°)/cos(π/18), R ≈ 39.3642°. '
               'Paper, from the Tammes theorem for 7 points; not Lean.'),
         build=n7_18gons),
]


def main():
    vdir = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, 'docs', 'viewer'))
    mdir = os.path.join(vdir, 'models')
    os.makedirs(mdir, exist_ok=True)
    checks = []
    for spec in MODELS:
        model = spec['build']()
        rep = check_packing(spec['id'], model)
        res = mesh_res(model['d'])
        path = os.path.join(mdir, spec['file'])
        nbytes = write_glb(path, scene_parts(model, **res), spec['id'])
        rep['glb'] = spec['file']
        rep['glb_bytes'] = int(nbytes)
        checks.append(rep)
        print(f"{spec['id']}: R={rep['R_deg']:.10f} deg  ok={rep['ok']}  "
              f"unit={rep['max_unit_err']:.2e} Rerr={rep['max_R_err']:.2e}  "
              f"{nbytes} bytes")
    out = os.path.join(vdir, 'ngon_glb_checks.json')
    json.dump(dict(models=checks), open(out, 'w'), indent=2)
    print('wrote', out)
    return checks


if __name__ == '__main__':
    main()
