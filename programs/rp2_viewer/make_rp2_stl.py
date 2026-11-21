#!/usr/bin/env python3
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Write binary STL copies of the RP2 viewer models (GitHub's file view renders .stl in 3D, without color).

Each spherical triangle (and its antipode) becomes a closed solid tile between radii 0.975 and 1.0;
each tile is shrunk slightly toward its center so that neighboring triangles stay distinguishable
without color.  The translucent sphere, borders and vertex dots of the .glb files are left out.
Reads docs/viewer/rp2_data.json (written by make_rp2_glb.py).
Usage: make_rp2_stl.py [viewer_dir]"""
import json, os, struct, sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from make_rp2_glb import tri_shell, nrm   # noqa: E402

R_OUT, R_IN, SUB, INSET = 1.0, 0.975, 16, 0.045

def inset(T, lam=INSET):
    T = np.array(T, float)
    c = nrm(T.sum(axis=1))
    return np.stack([nrm(T[:, k] + lam * (c - T[:, k])) for k in range(3)], axis=1)

def cap(center, ang, nr=20, nphi=96):
    """closed slab over the spherical cap of angular radius ang about center."""
    c = nrm(np.array(center, float))
    a = nrm(np.cross(c, [1, 0, 0] if abs(c[0]) < 0.9 else [0, 1, 0])); b = np.cross(c, a)
    pts = [c]
    for i in range(1, nr + 1):
        t = ang * i / nr
        for j in range(nphi):
            ph = 2 * np.pi * j / nphi
            pts.append(np.cos(t) * c + np.sin(t) * (np.cos(ph) * a + np.sin(ph) * b))
    pts = np.array(pts); n = len(pts)
    ring = lambda i, j: 1 + (i - 1) * nphi + (j % nphi)
    tris = [(0, ring(1, j), ring(1, j + 1)) for j in range(nphi)]
    for i in range(1, nr):
        for j in range(nphi):
            p, q, r, s = ring(i, j), ring(i + 1, j), ring(i + 1, j + 1), ring(i, j + 1)
            tris += [(p, q, r), (p, r, s)]
    V = np.r_[pts * R_OUT, pts * R_IN]
    I = []
    for x, y, z in tris:
        I += [x, y, z, n + x, n + z, n + y]
    for j in range(nphi):
        u, v = ring(nr, j), ring(nr, j + 1)
        I += [u, n + u, v, v, n + u, n + v]
    return V, np.array(I)

def model_mesh(m):
    parts = []
    for entry in m['draw']:
        for lift in (0, 1):
            Ts = [np.array(T, float) for T in entry[lift]]
            if m['id'] == 'rp2_n1_hemisphere':
                c = nrm(sum(T.sum(axis=1) for T in Ts))
                parts.append(cap(c, np.pi / 2 - 0.035))
            else:
                for T in Ts:
                    V, _, I = tri_shell(inset(T), radius=R_OUT, r_in=R_IN, sub=SUB)
                    parts.append((V, I))
    V, F, base = [], [], 0
    for v, i in parts:
        V.append(v); F.append(i.reshape(-1, 3) + base); base += len(v)
    V, F = np.concatenate(V), np.concatenate(F)
    # orient every face outward-ish consistently: tri_shell/cap emit outer faces CCW seen from outside
    return V, F

def write_stl(path, V, F, name):
    tri = V[F]
    nrm_ = np.cross(tri[:, 1] - tri[:, 0], tri[:, 2] - tri[:, 0])
    nrm_ /= np.maximum(np.linalg.norm(nrm_, axis=1, keepdims=True), 1e-30)
    rec = np.zeros(len(F), dtype=[('n', '<f4', 3), ('v', '<f4', (3, 3)), ('a', '<u2')])
    rec['n'] = nrm_; rec['v'] = tri
    with open(path, 'wb') as f:
        f.write(name.encode()[:80].ljust(80, b' '))
        f.write(struct.pack('<I', len(F)))
        f.write(rec.tobytes())
    return os.path.getsize(path)

def main():
    vdir = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', '..', 'docs', 'viewer'))
    data = json.load(open(os.path.join(vdir, 'rp2_data.json')))
    out = {}
    for m in data['models']:
        V, F = model_mesh(m)
        path = os.path.join(vdir, 'models', m['id'] + '.stl')
        out[m['id']] = (write_stl(path, V, F, f"{m['id']} RP2 triangle packing (sphere-packing repo)"), len(F))
        print(m['id'], *out[m['id']])
    return out

if __name__ == '__main__':
    main()
