# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Verify the 19-triangle packing certificate in ico19_packing.json.  Pure Python, no dependencies.

Checks:
  1. every vertex is a unit vector;
  2. every triangle is equilateral with the stated side (so the stated angle theta);
  3. for every pair (i, j) the stored unit normal n satisfies n.v > 0 for all vertices v of
     triangle i and n.w < 0 for all vertices w of triangle j, i.e. the great circle n.x = 0
     strictly separates the two (convex) triangles.
"""
import json, math, sys, itertools

path = sys.argv[1] if len(sys.argv) > 1 else 'ico19_packing.json'
d = json.load(open(path))
T, seps = d['triangles'], d['separators']
dot = lambda a, b: sum(x*y for x, y in zip(a, b))

N = len(T)
unit_err = max(abs(dot(v, v) - 1) for t in T for v in t)
sides = [math.degrees(math.acos(dot(t[a], t[b]))) for t in T for a, b in ((0, 1), (1, 2), (0, 2))]
side = sum(sides)/len(sides)
side_err = max(abs(s - side) for s in sides)
ca = math.cos(math.radians(side))
theta = math.degrees(math.acos(ca/(1 + ca)))       # cos(side) = cos(theta)/(1 - cos(theta))

seen, worst = set(), float('inf')
for i, j, *n in seps:
    i, j = int(i), int(j)
    assert abs(dot(n, n) - 1) < 1e-12
    m = min(min(dot(n, v) for v in T[i]), min(-dot(n, w) for w in T[j]))
    worst = min(worst, m)
    seen.add((i, j))
all_pairs = set(itertools.combinations(range(N), 2))

print('triangles:', N)
print('max |v|^2 - 1      : %.2e' % unit_err)
print('side (deg)         : %.10f   max deviation %.2e' % (side, side_err))
print('theta (deg)        : %.10f   (icosahedron: 72)' % theta)
print('pairs certified    : %d of %d' % (len(seen & all_pairs), len(all_pairs)))
print('smallest margin    : %.3e  (must be > 0)' % worst)
ok = unit_err < 1e-12 and side_err < 1e-9 and seen >= all_pairs and worst > 0 and theta > 72
print('VALID PACKING with theta > 72 deg' if ok else 'CERTIFICATE FAILED')
