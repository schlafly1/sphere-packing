#!/usr/bin/env python3
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""GLB/STL models and viewer data for the N = 19 triangle packings (announcement, Section "Nineteen triangles").

Models (all in coordinates with the 3-fold axis of the user's packing along +z; the empty face is at -z):
  n19_schlafly        R. Schlafly's packing, polished, theta = 72.0289377397 deg, symmetry C3;
  n19_ico_minus_face  the icosahedron minus a face, theta = 72 deg (matched to the packing above);
  n19_lean_exact      the exact rational packing of lean/SphereTriangles/N19.lean, theta = 72.0207499065 deg;
  n19_morph           animated GLB: each triangle turns (slerp) from the icosahedron position to Schlafly's,
                      theta = the largest angle for which the turned triangles are still disjoint.
Colors: the triangle on the C3 axis is gold; the six C3 orbits of three triangles have six colors.
Checks: unit vertices, edge cosines, and pairwise disjoint interiors (separating-axis test with 15
candidate planes per pair, cross-checked by the LP of programs/rp2_viewer/make_rp2_glb.py).
Usage: make_n19_glb.py [viewer_dir]   (default docs/viewer)
"""
import json, os, struct, sys
from itertools import combinations
import numpy as np
from scipy.spatial.transform import Rotation as Rot, Slerp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'rp2_viewer'))
from n19geom import matching, tris, cones_disjoint, max_theta, nrm, frame_to          # noqa: E402
from pack import T0                                                                    # noqa: E402
from make_rp2_glb import tri_shell, border_loop, uv_sphere, merge, write_glb, rgba, overlap_lp  # noqa: E402
from make_rp2_stl import inset, write_stl, R_OUT, R_IN, SUB                             # noqa: E402

GOLD = '#EAB308'
ORBIT_COLORS = ['#2563EB', '#DC2626', '#059669', '#7C3AED', '#DB2777', '#0891B2']
LIGHT = [0.0, 0.16, 0.32]           # the three members of an orbit: same hue, lighter shades

def orbits(Ts, ax):
    """index lists: [axis], then six orbits of three, ordered by height of the center (z)."""
    C = np.array([nrm(T.sum(1)) for T in Ts]); Rz = Rot.from_rotvec([0, 0, 2 * np.pi / 3]).as_matrix()
    left = [i for i in range(19) if i != ax]; orb = []
    while left:
        i = left[0]
        j = min(left, key=lambda j: np.linalg.norm(Rz @ C[i] - C[j]))
        k = min(left, key=lambda k: np.linalg.norm(Rz @ Rz @ C[i] - C[k]))
        assert np.linalg.norm(Rz @ C[i] - C[j]) < 1e-6 and len({i, j, k}) == 3
        orb.append([i, j, k]); left = [x for x in left if x not in (i, j, k)]
    orb.sort(key=lambda o: -C[o[0]][2])
    return orb

def colors_for(orb, ax):
    col = [None] * 19; col[ax] = GOLD
    for n, o in enumerate(orb):
        for m, i in enumerate(o):
            c = np.array([int(ORBIT_COLORS[n][k:k + 2], 16) for k in (1, 3, 5)]) / 255
            c = c * (1 - LIGHT[m]) + LIGHT[m]
            col[i] = '#' + ''.join(f'{int(round(x * 255)):02X}' for x in c)
    return col

def check(Ts, edge_cos, lp=True):
    unit = max(abs(np.linalg.norm(T[:, k]) - 1) for T in Ts for k in range(3))
    ec = max(abs(T[:, k] @ T[:, (k + 1) % 3] - edge_cos) for T in Ts for k in range(3))
    det = min(np.linalg.det(T) for T in Ts)
    sat = cones_disjoint(np.array(Ts))
    rep = dict(max_unit_err=float(unit), max_edge_cos_err=float(ec), min_det=float(det),
               min_sat_margin=float(sat.min()), pairs=int(len(sat)))
    if lp:
        rep['max_overlap_lp'] = float(max(overlap_lp(A, B) for A, B in combinations(Ts, 2)))
    ok = unit < 1e-9 and ec < 1e-9 and det > 0 and sat.min() > -1e-9 and rep.get('max_overlap_lp', 0) < 1e-9
    rep['ok'] = bool(ok)
    if not ok: raise AssertionError(rep)
    return rep

def as_list(M): return np.round(np.asarray(M, float), 10).tolist()

def scene_parts(Ts, cols, sub=24, axis=True):
    parts = [dict(name='unit_sphere', mesh=uv_sphere(0.988, 48, 96), color=[0.86, 0.90, 0.96, 0.20],
                  rough=0.75, metal=0.0, blend=True)]
    borders = []
    for i, T in enumerate(Ts):
        parts.append(dict(name=f'T{i + 1}', mesh=tri_shell(T, sub=sub), color=rgba(cols[i]), rough=0.38, metal=0.08))
        borders.append(border_loop(T, 1.0030))
    parts.append(dict(name='triangle_edges', mesh=merge(borders), color=[0.10, 0.12, 0.16, 1.0], rough=0.3, metal=0.15))
    if axis:
        parts.append(dict(name='c3_axis_contacts', mesh=cylinder(0.006, 1.32), color=[0.95, 0.95, 0.95, 1.0],
                          rough=0.4, metal=0.0, emissive=[0.15, 0.15, 0.15]))
    return parts

def cylinder(r, h, n=24):
    a = 2 * np.pi * np.arange(n) / n
    ring = np.c_[r * np.cos(a), r * np.sin(a), np.zeros(n)]
    V = np.r_[ring + [0, 0, -h], ring + [0, 0, h], [[0, 0, -h], [0, 0, h]]]
    Nn = np.r_[ring / r, ring / r, [[0, 0, -1], [0, 0, 1]]]
    I = []
    for k in range(n):
        k2 = (k + 1) % n
        I += [k, k2, n + k2, k, n + k2, n + k, 2 * n, k2, k, 2 * n + 1, n + k, n + k2]
    return V, Nn, np.array(I)

# ------------------------------------------------------------------ animated GLB
def write_anim_glb(path, frames_R, thetas, th_lo, th_hi, cols, times, sub=16):
    """nodes T1..T19 with mesh = triangle at th_lo in the T0 frame plus one morph target (th_hi shape);
    rotation and weight animated.  frames_R: (F,19,3,3); thetas: (F,)."""
    bviews, accs, mats, meshes, nodes, chunks = [], [], [], [], [], []
    off = 0
    def push(arr, target=None):
        nonlocal off
        raw = np.ascontiguousarray(arr).tobytes(); pad = (-len(raw)) % 4
        chunks.append(raw + b'\0' * pad)
        bv = dict(buffer=0, byteOffset=off, byteLength=len(raw))
        if target: bv['target'] = target
        bviews.append(bv); off += len(raw) + pad
        return len(bviews) - 1
    def acc(arr, typ, comp=5126, minmax=True, target=34962):
        arr = np.asarray(arr)
        bv = push(arr.astype(np.float32 if comp == 5126 else np.uint32), target)
        a = dict(bufferView=bv, componentType=comp, count=int(arr.shape[0]), type=typ)
        if minmax:
            a['min'] = np.atleast_1d(arr.min(0)).tolist(); a['max'] = np.atleast_1d(arr.max(0)).tolist()
            if comp != 5126: a['min'] = [int(x) for x in a['min']]; a['max'] = [int(x) for x in a['max']]
        accs.append(a); return len(accs) - 1
    def mat(name, color, rough, metal, blend=False, emissive=None):
        m = dict(name=name, pbrMetallicRoughness=dict(baseColorFactor=color, roughnessFactor=rough, metallicFactor=metal))
        if blend: m['alphaMode'] = 'BLEND'
        if emissive: m['emissiveFactor'] = emissive
        mats.append(m); return len(mats) - 1
    Blo, Bhi = T0(th_lo), T0(th_hi)
    shell_lo, shell_hi = tri_shell(Blo, sub=sub), tri_shell(Bhi, sub=sub)
    bord_lo, bord_hi = border_loop(Blo, 1.0030, ns=20, nrad=8), border_loop(Bhi, 1.0030, ns=20, nrad=8)
    m_edge = mat('edges', [0.10, 0.12, 0.16, 1.0], 0.3, 0.15)
    geo = []
    for (lo, hi) in ((shell_lo, shell_hi), (bord_lo, bord_hi)):
        V0, N0, I0 = lo; V1, N1, _ = hi
        geo.append((acc(V0, 'VEC3'), acc(N0, 'VEC3'), acc(I0.astype(np.uint32), 'SCALAR', 5125, True, 34963),
                    acc(V1 - V0, 'VEC3'), acc(N1 - N0, 'VEC3')))
    for i in range(19):
        mi = mat(f'T{i + 1}_mat', rgba(cols[i]), 0.38, 0.08)
        prims = []
        for g, m in ((geo[0], mi), (geo[1], m_edge)):
            prims.append(dict(attributes=dict(POSITION=g[0], NORMAL=g[1]), indices=g[2], material=m, mode=4,
                              targets=[dict(POSITION=g[3], NORMAL=g[4])]))
        meshes.append(dict(name=f'T{i + 1}', primitives=prims, weights=[0.0]))
        q = Rot.from_matrix(frames_R[0][i]).as_quat()
        nodes.append(dict(name=f'T{i + 1}', mesh=i, rotation=q.tolist()))
    Vs, Ns, Is = uv_sphere(0.988, 40, 80)
    ms = mat('sphere', [0.86, 0.90, 0.96, 0.20], 0.75, 0.0, blend=True)
    meshes.append(dict(name='unit_sphere', primitives=[dict(attributes=dict(POSITION=acc(Vs, 'VEC3'), NORMAL=acc(Ns, 'VEC3')),
                                                            indices=acc(Is.astype(np.uint32), 'SCALAR', 5125, True, 34963), material=ms, mode=4)]))
    nodes.append(dict(name='unit_sphere', mesh=len(meshes) - 1))
    Va, Na, Ia = cylinder(0.006, 1.32)
    ma = mat('c3_axis', [0.95, 0.95, 0.95, 1.0], 0.4, 0.0, emissive=[0.15, 0.15, 0.15])
    meshes.append(dict(name='c3_axis', primitives=[dict(attributes=dict(POSITION=acc(Va, 'VEC3'), NORMAL=acc(Na, 'VEC3')),
                                                         indices=acc(Ia.astype(np.uint32), 'SCALAR', 5125, True, 34963), material=ma, mode=4)]))
    nodes.append(dict(name='c3_axis', mesh=len(meshes) - 1))
    nodes.append(dict(name='n19_morph', children=list(range(len(nodes)))))
    # animation
    t_acc = acc(np.asarray(times, float)[:, None], 'SCALAR', target=None)
    w = (np.asarray(thetas) - th_lo) / (th_hi - th_lo)
    w_acc = acc(w[:, None], 'SCALAR', target=None, minmax=False)
    samplers, channels = [], []
    for i in range(19):
        Q = Rot.from_matrix(np.array([fr[i] for fr in frames_R])).as_quat()
        for k in range(1, len(Q)):                     # keep quaternion signs continuous
            if Q[k] @ Q[k - 1] < 0: Q[k] = -Q[k]
        samplers.append(dict(input=t_acc, output=acc(Q, 'VEC4', target=None, minmax=False), interpolation='LINEAR'))
        channels.append(dict(sampler=len(samplers) - 1, target=dict(node=i, path='rotation')))
        samplers.append(dict(input=t_acc, output=w_acc, interpolation='LINEAR'))
        channels.append(dict(sampler=len(samplers) - 1, target=dict(node=i, path='weights')))
    gltf = dict(asset=dict(version='2.0', generator='programs/n19_triangles/make_n19_glb.py (animated morph)'),
                scene=0, scenes=[dict(name='Scene', nodes=[len(nodes) - 1])], nodes=nodes, meshes=meshes,
                materials=mats, accessors=accs, bufferViews=bviews, buffers=[dict(byteLength=off)],
                animations=[dict(name='icosahedron_to_schlafly', samplers=samplers, channels=channels)])
    js = json.dumps(gltf, separators=(',', ':')).encode(); js += b' ' * ((-len(js)) % 4)
    binb = b''.join(chunks); total = 12 + 8 + len(js) + 8 + len(binb)
    with open(path, 'wb') as f:
        f.write(struct.pack('<III', 0x46546C67, 2, total))
        f.write(struct.pack('<II', len(js), 0x4E4F534A)); f.write(js)
        f.write(struct.pack('<II', len(binb), 0x004E4942)); f.write(binb)
    return total

def stl_mesh(Ts):
    V, F, base = [], [], 0
    for T in Ts:
        v, _, i = tri_shell(inset(T), radius=R_OUT, r_in=R_IN, sub=SUB)
        V.append(v); F.append(i.reshape(-1, 3) + base); base += len(v)
    return np.concatenate(V), np.concatenate(F)

def main():
    vdir = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', '..', 'docs', 'viewer'))
    os.makedirs(os.path.join(vdir, 'models'), exist_ok=True)
    thu, Ru, ax, Rico, phi, worst = matching()
    Tu = list(tris(thu, Ru)); Ti = list(tris(np.radians(72), Rico))
    orb = orbits(Tu, ax); cols = colors_for(orb, ax)
    # exact Lean packing: axis (1,1,1) -> +z, then turn about z to best match the user's packing
    d = json.load(open(os.path.join(HERE, 'exact19.json')))
    TL = [np.array([[x[0] / x[1] for x in v] for v in t]).T for t in d['tris']]
    A = frame_to(nrm(np.ones(3)), np.array([0, 0, 1.0]))
    TL = [A @ T for T in TL]
    CL = np.array([nrm(T.sum(1)) for T in TL]); Cu = np.array([nrm(T.sum(1)) for T in Tu])
    best = None
    for s in (1, -1):
        for ph in np.radians(np.arange(0, 360, 0.05)):
            Z = Rot.from_rotvec([0, 0, ph]).as_matrix()
            if s < 0: continue
            C2 = CL @ Z.T
            cst = sum(np.min(np.linalg.norm(C2[:, None] - Cu[None], axis=2), 1))
            if best is None or cst < best[0]: best = (cst, Z)
    Z = best[1]; TL = [Z @ T for T in TL]; CL = np.array([nrm(T.sum(1)) for T in TL])
    permL = [int(np.argmin(np.linalg.norm(Cu - c, axis=1))) for c in CL]
    assert sorted(permL) == list(range(19))
    colsL = [cols[p] for p in permL]
    cL = d['c'][0] / d['c'][1]; thL = np.arccos(cL / (1 + cL))
    # morph frames
    rots = [Slerp([0, 1], Rot.from_matrix([Rico[i], Ru[i]])) for i in range(19)]
    NF = 121
    ts = (1 - np.cos(np.linspace(0, np.pi, NF))) / 2
    frames, thetas, fR = [], [], []
    for t in ts:
        R = [s([t]).as_matrix()[0] for s in rots]
        th = max_theta(R, hi=thu + 1e-6)
        thetas.append(th); fR.append(R)
        frames.append([as_list(T) for T in tris(th, R)])
    mrep = dict(frames=NF, theta_start_deg=float(np.degrees(thetas[0])), theta_end_deg=float(np.degrees(thetas[-1])),
                theta_monotone=bool(np.all(np.diff(thetas) > -1e-12)),
                min_sat_margin=float(min(cones_disjoint(tris(th - 1e-10, R)).min() for th, R in zip(thetas, fR))),
                max_center_move_deg=float(worst), lp_check_every_10th_frame=float(max(
                    max(overlap_lp(A_, B_) for A_, B_ in combinations(list(tris(th - 1e-10, R)), 2))
                    for th, R in list(zip(thetas, fR))[::10])))
    assert mrep['min_sat_margin'] > -1e-9 and mrep['lp_check_every_10th_frame'] < 1e-9, mrep
    lean_txt = ('Lean: SphereTriangles.N19.n19_exists (lean/SphereTriangles/N19.lean) proves that 19 congruent '
                'equilateral triangles with edge cosine below 1/sqrt5, i.e. theta > 72 deg, have pairwise disjoint '
                'interiors; so the icosahedron minus a face (theta = 72 deg) is not optimal. Axioms: propext, '
                'Classical.choice, Quot.sound.')
    models = [
        dict(id='n19_schlafly', title='Schlafly packing, theta = 72.0289377 deg (C3)', badge='numerical', Ts=Tu, cols=cols,
             edge=float(np.cos(thu) / (1 - np.cos(thu))),
             lean=lean_txt + ' Lean checks the exact packing (next tab), a slightly shrunk rational copy of this one.',
             numerical='Found by R. Schlafly; polished by SLSQP (programs/n19_triangles/polish_user.py) to theta = '
                       '72.0289377397 deg. Its 3-fold rotational symmetry (one triangle on the axis, six orbits of three, '
                       'no mirror) and optimality are numerical; optimality is open.',
             params=dict(theta_deg=float(np.degrees(thu)), symmetry='C3 (axis vertical)', area_bound_deg=72.6316)),
        dict(id='n19_lean_exact', title='Exact Lean packing, theta = 72.0207499 deg', badge='Lean', Ts=TL, cols=colsL,
             edge=float(cL), lean=lean_txt + ' This is that packing: edge cosine 37618800/84254041, rational vertices.',
             numerical='The angle 72.0207499065 deg is the numerical value of arccos(37618800/121872841).',
             params=dict(theta_deg=float(np.degrees(thL)), edge_cos='37618800/84254041',
                         cos_theta='37618800/121872841', symmetry='C3 about (1,1,1) (shown vertical)')),
        dict(id='n19_ico_minus_face', title='Icosahedron minus a face, theta = 72 deg', badge='Lean', Ts=Ti, cols=cols,
             edge=float(5 ** -0.5),
             lean='Lean: these are 19 of the 20 triangles of s2_ico_packing (lean/RP2/N10.lean); s2_ico_bound says '
                  '20 triangles force theta <= 72 deg. ' + lean_txt.split(';')[1].strip().capitalize(),
             numerical='The empty face is at the bottom (on the C3 axis). Colors follow the matching to the Schlafly packing.',
             params=dict(theta_deg=72.0, edge_cos='1/sqrt5', hole='face centered at -z'))]
    for m in models:
        m['verification'] = check(m['Ts'], m['edge'])
        m['glb'] = f"models/{m['id']}.glb"
        m['glb_bytes'] = write_glb(os.path.join(vdir, m['glb']), scene_parts(m['Ts'], m['cols']), m['id'])
        V, F = stl_mesh(m['Ts'])
        write_stl(os.path.join(vdir, 'models', m['id'] + '.stl'), V, F, f"{m['id']} N=19 triangle packing")
        m['draw'] = [as_list(T) for T in m['Ts']]
        del m['Ts'], m['edge']
    times = list(np.linspace(0, 4, NF)) + list(4 + np.linspace(0, 4, NF)[1:])
    fRR = fR + fR[::-1][1:]; thh = thetas + thetas[::-1][1:]
    anim_bytes = write_anim_glb(os.path.join(vdir, 'models', 'n19_morph.glb'), fRR, thh, np.radians(72), thu, cols, times)
    morph = dict(id='n19_morph', title='Morph: icosahedron minus a face to Schlafly packing', frames=frames,
                 thetas=[float(np.degrees(t)) for t in thetas], cols=cols, glb='models/n19_morph.glb', glb_bytes=anim_bytes,
                 verification=mrep,
                 caption='Each triangle turns along the shortest rotation (quaternion slerp) from its icosahedron position '
                         '(matched to the nearest triangle of the Schlafly packing) to its Schlafly position; in each frame '
                         'theta is the largest angle for which the turned triangles are still disjoint (bisection, '
                         'separating-axis test). Along this path theta increases monotonically from 72 deg to 72.0289 deg, '
                         'so the icosahedron minus a face is not even locally optimal. The path and its theta values are '
                         'numerical. The .glb download is an animated glTF (node rotations and one morph target per triangle).')
    data = dict(models=models, morph=morph, orbit_colors=ORBIT_COLORS, gold=GOLD)
    json.dump(data, open(os.path.join(vdir, 'n19_data.json'), 'w'))
    for m in models: print(m['id'], m['verification'], m['glb_bytes'])
    print('morph', mrep, anim_bytes, 'matching phi', phi)

if __name__ == '__main__':
    main()
