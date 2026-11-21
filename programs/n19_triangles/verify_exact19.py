# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Independent exact check (Python fractions) of the rational 19-triangle packing in exact19.json."""
import json, itertools
from fractions import Fraction as Fr
d = json.load(open('exact19.json'))
T = [[[Fr(*x) for x in v] for v in t] for t in d['tris']]
c = Fr(*d['c'])
dot = lambda u, v: sum(a * b for a, b in zip(u, v))
cross = lambda u, v: [u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0]]
for t in T:
    assert all(dot(v, v) == 1 for v in t)
    assert dot(t[0], t[1]) == dot(t[1], t[2]) == dot(t[2], t[0]) == c
    assert dot(cross(t[0], t[1]), t[2]) > 0
for i, j in itertools.combinations(range(19), 2):
    n = d['normals'][f'{i},{j}']
    assert all(dot(n, v) > 0 for v in T[i]) and all(dot(n, w) < 0 for w in T[j])
assert 5 * c * c < 1        # c < 1/sqrt5, i.e. theta > 72 deg
import math
print('OK: 19 exact unit-vertex equilateral triangles, edge cos', c, ', cos theta =', c / (1 + c),
      ', theta = %.10f deg' % math.degrees(math.acos(c / (1 + c))))
