#!/usr/bin/env python3
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Orders of the symmetry groups in the summary table of the announcement (column |G|).

For each packing, |G| is the number of isometries of the sphere (elements of O(3), rotations and reflections) that map
the set of tiles onto itself.  The packings are rebuilt from the coordinates and constructions in the paper and the
repository (Lean definitions, results/*.json, programs/squares/n4_exact.py); the group is found by brute force:
every candidate isometry sends three consecutive vertices of tile 0 to three consecutive vertices of some tile (in
either direction), and is kept if it maps every tile onto a tile.  Tolerance 1e-7.

Usage:  python3 programs/symmetry/symmetry_orders.py      (needs numpy and mpmath)
"""
import itertools
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'programs', 'squares'))
TOL = 1e-7


def bisect(f, a, b):
    fa = f(a)
    for _ in range(200):
        m = (a + b) / 2
        if (f(m) > 0) == (fa > 0):
            a = m
        else:
            b = m
    return (a + b) / 2


def matches(V, tiles):
    return any(len(T) == len(V) and all(np.min(np.linalg.norm(T - v, axis=1)) < TOL for v in V) for T in tiles)


def group(tiles):
    tiles = [np.array(t, float) for t in tiles]
    t0 = tiles[0]
    d = len(t0)
    Vi = np.linalg.inv(np.array(t0[:3]).T)
    gs = []
    for T in tiles:
        if len(T) != d:
            continue
        for s in range(d):
            for dr in (1, -1):
                g = np.array([T[(s + dr * k) % d] for k in range(3)]).T @ Vi
                if np.linalg.norm(g @ g.T - np.eye(3)) > 1e-6:
                    continue
                if all(matches((g @ t.T).T, tiles) for t in tiles) and not any(np.linalg.norm(g - h) < 1e-6 for h in gs):
                    gs.append(g)
    return gs


def report(name, tiles):
    gs = group(tiles)
    rot = sum(1 for g in gs if np.linalg.det(g) > 0)
    print(f'{name:52s} |G| = {len(gs):3d}   (rotations {rot}, improper {len(gs) - rot})')
    return len(gs)


def rotz(a):
    return np.array([[np.cos(a), -np.sin(a), 0], [np.sin(a), np.cos(a), 0], [0, 0, 1]])


def unit(v):
    v = np.array(v, float)
    return v / np.linalg.norm(v)


def ngon_config(centers, d, R=0.35):
    """d-gons at the given centers, each with an edge midpoint pointing at its nearest neighboring center."""
    cs = [unit(c) for c in centers]
    tiles = []
    for i, c in enumerate(cs):
        dots = [(c @ cj, j) for j, cj in enumerate(cs) if j != i]
        mx = max(dots)[0]
        j = [j for dd, j in dots if abs(dd - mx) < 1e-9][0]
        t = unit(cs[j] - (cs[j] @ c) * c)
        e2 = np.cross(c, t)
        tiles.append(np.array([np.cos(R) * c + np.sin(R) * (np.cos(2 * np.pi * (k + .5) / d) * t + np.sin(2 * np.pi * (k + .5) / d) * e2)
                               for k in range(d)]))
    return tiles


def lune_packings(d):
    """Three d-gons in 120-degree lunes at the optimal radius (d odd: A, B; d even: prism)."""
    m = d // 2
    R = np.arctan(np.sqrt(1 - 2 * np.cos(2 * np.pi * m / d)) / np.cos(np.pi / d))
    r = np.arctan(np.cos(np.pi / d) * np.tan(R))
    lam = np.arccos(min(1.0, np.sin(r) / np.sin(np.pi / 3)))
    n1 = np.array([-np.sin(np.pi / 3), np.cos(np.pi / 3), 0])
    n2 = np.array([-np.sin(np.pi / 3), -np.cos(np.pi / 3), 0])
    out = {}
    for sgn in ([1, -1] if d % 2 else [1]):
        L = sgn * lam
        c = np.array([np.cos(L), 0, np.sin(L)])
        n = np.array([-np.sin(L), 0, np.cos(L)])
        e = np.array([0, 1., 0])
        g = n1 - (n1 @ c) * c
        for gg in (g, -g):
            ang = np.arctan2(gg @ e, gg @ n)
            for off in (np.pi / d, 0):
                V = np.array([np.cos(R) * c + np.sin(R) * (np.cos(ang + off + 2 * np.pi * k / d) * n + np.sin(ang + off + 2 * np.pi * k / d) * e)
                              for k in range(d)])
                if (V @ n1).max() <= 1e-7 and (V @ n2).max() <= 1e-7:
                    out[sgn] = V
    if d % 2 == 0:
        return {'prism': [(rotz(2 * np.pi * k / 3) @ out[1].T).T for k in range(3)]}
    A, B = out[1], out[-1]
    return {'A': [(rotz(2 * np.pi * k / 3) @ A.T).T for k in range(3)],
            'B': [A, (rotz(2 * np.pi / 3) @ A.T).T, (rotz(4 * np.pi / 3) @ B.T).T]}


def main():
    s2, s3, s5, s6, s33 = (np.sqrt(x) for x in (2, 3, 5, 6, 33))
    X, Y, Z = np.eye(3)
    # N = 3 triangles, N = 4
    B0 = np.array([s2 / 3, -s6 / 3, -1 / 3]); B1 = np.array([s2 / 3, s6 / 3, -1 / 3]); B2 = np.array([-2 * s2 / 3, 0, -1 / 3])
    P = np.array([0, 0, 1.]); flip = lambda B: B * np.array([1, 1, -1])
    T = [[P, B0, B1], [P, B1, B2], [P, B2, B0]]
    report('triangles N=3 Class I', T)
    report('triangles N=3 Class II', [[-P, flip(B1), flip(B0)], T[1], T[2]])
    # saddles and anti-optima (Lean coordinates)
    c = bisect(lambda c: 4 * c**4 - 8 * c**3 + 4 * c**2 + 2 * c - 1, -0.5, 0.0)
    CA = c / (1 - c); S = np.sqrt(1 - c * c); SA = np.sqrt(1 - CA**2)
    Xs = CA * c / (2 * c * c - 1); Ys = CA * S / (2 * c * c - 1); Zs = np.sqrt((1 - CA) / 2)
    report('triangles N=3 saddle 1 (polar pair + tilted, C1)',
           [np.array([[0, 0, 1], [SA * c, -SA * S, CA], [SA, 0, CA]]), np.array([[0, 0, 1], [SA, 0, CA], [SA * c, SA * S, CA]]),
            np.array([[c, -S, 0], [Xs, Ys, Zs], [Xs, Ys, -Zs]])])
    rho = (s33 - 1) / 8; z = np.sqrt((15 + s33) / 32)
    report('triangles N=3 saddle 2 (turbine, C3h)',
           [np.array([[-.5, s3 / 2, 0], [rho, 0, z], [rho, 0, -z]]), np.array([[-.5, -s3 / 2, 0], [-rho / 2, rho * s3 / 2, z], [-rho / 2, rho * s3 / 2, -z]]),
            np.array([[1, 0, 0], [-rho / 2, -rho * s3 / 2, z], [-rho / 2, -rho * s3 / 2, -z]])])
    U0 = np.array([[1, 0, -2], [1, s3, 1], [1, -s3, 1]]) / s5
    report('triangles N=3 anti-optimum (three upright, C3v belt)', [U0, (rotz(2 * np.pi / 3) @ U0.T).T, (rotz(4 * np.pi / 3) @ U0.T).T])
    c3 = bisect(lambda c: 4 * c**3 - 5 * c**2 + 2 * c + 2, -0.9, 0.0); th3 = np.arccos(c3); a = np.arccos(c3 / (1 - c3))
    Pt = lambda lon: np.array([np.sin(a) * np.cos(lon), np.sin(a) * np.sin(lon), np.cos(a)])
    R = np.arccos(np.sqrt((1 + c3) / (3 * (1 - c3))))
    cen = np.array([-1, 0, 0.]); n = np.array([0, 0, 1.]); e = np.array([0, -1., 0])
    T0 = np.array([np.cos(R) * cen + np.sin(R) * (np.cos(np.pi + 2 * np.pi * k / 3) * n + np.sin(np.pi + 2 * np.pi * k / 3) * e) for k in range(3)])
    report('triangles N=3 anti-optimum (polar pair + upright, Cs)', [np.array([P, Pt(0), Pt(th3)]), np.array([P, Pt(0), Pt(-th3)]), T0])
    report('triangles N=4 tetrahedron', T + [[B0, B1, B2]])
    # N = 5
    r3 = s3 / 2
    TN = [[r3 * np.cos(2 * np.pi * k / 3), r3 * np.sin(2 * np.pi * k / 3), .5] for k in range(3)]
    E0 = np.array([[r3, .5, 0], [s3 / 8, -5 / 8, .75], [s3 / 8, -5 / 8, -.75]])
    report('triangles N=5', [TN, [[x, y, -zz] for x, y, zz in TN]] + [(rotz(2 * np.pi * m / 3) @ E0.T).T for m in range(3)])
    d6 = json.load(open(os.path.join(ROOT, 'results', 'n6', 'n6_best.json')))
    report('triangles N=6 (results/n6/n6_best.json)', [np.array(v) for v in d6['vertices']])
    allf = [[Z * sz, sx * X, sy * Y] for sz in (1, -1) for sx in (1, -1) for sy in (1, -1)]
    report('triangles N=7 octahedron minus a face (conjecture)', allf[:-1])
    for phi in (0, 45, 17.3):
        up = [[Z, sx * X, sy * Y] for sx in (1, -1) for sy in (1, -1)]
        lo = [[-Z, rotz(np.deg2rad(phi)) @ (sx * X), rotz(np.deg2rad(phi)) @ (sy * Y)] for sx in (1, -1) for sy in (1, -1)]
        report(f'triangles N=8 twisted octahedron, twist {phi} deg', up + lo)
    # icosahedron, dodecahedron
    ph = (1 + s5) / 2
    ico = []
    for s1 in (1, -1):
        for s2_ in (1, -1):
            ico += [[0, s1, s2_ * ph], [s1, s2_ * ph, 0], [s2_ * ph, 0, s1]]
    icou = [unit(v) for v in ico]
    faces = [[icou[i] for i in f] for f in itertools.combinations(range(12), 3)
             if all(abs(icou[i] @ icou[j] - 1 / s5) < 1e-9 for i, j in itertools.combinations(f, 2))]
    report('triangles N=20 icosahedron', faces)
    report('triangles N=19 icosahedron minus a face (not optimal)', faces[1:])
    print('triangles N=19 packing found: |G| = 3 (programs/n19_triangles/sym.py: C3 rotation, no mirror)')
    # squares
    cube = [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]]
    tet = [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]
    h = None
    d4 = None
    try:
        import n4_exact as ne
        d4 = [np.array([[float(x) for x in v] for v in q]) for q in ne.candidate()]
    except Exception as ex:  # mpmath missing
        print('n4_exact unavailable:', ex)
    for d, N, tiles in [(4, 'N=6 cube', ngon_config(cube, 4)), (4, 'N=5 cube minus a face', ngon_config(cube, 4)[1:])]:
        report(f'squares {N}', tiles)
    if d4:
        report('squares N=4 D2d (programs/squares/n4_exact.py)', d4)
    for d in (4, 6):
        r = lune_packings(d)
        report(f'{d}-gons N=3 prism', r['prism'])
    for d in (3, 5, 7, 9):
        r = lune_packings(d)
        report(f'{d}-gons N=3 packing A', r['A'])
        report(f'{d}-gons N=3 packing B', r['B'])
    for d in (3, 6, 9):
        report(f'{d}-gons N=4 tetrahedron', ngon_config(tet, d))
    for d in (8, 12):
        report(f'{d}-gons N=5 cube minus a face', ngon_config(cube, d)[1:])
        report(f'{d}-gons N=6 cube', ngon_config(cube, d))
    for d in (5, 10):
        report(f'{d}-gons N=12 dodecahedron', ngon_config(ico, d))
        report(f'{d}-gons N=11 dodecahedron minus a face', ngon_config(ico, d)[1:])


if __name__ == '__main__':
    main()
