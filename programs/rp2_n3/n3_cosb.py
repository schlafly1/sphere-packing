# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Exact check: a shared pair T1 = E, T2 = Rx(b) (both containing axis e1) can only pack if cos b <= 0.
If cos b > 0 the point x below lies in int T1 and int T2 (in the octant model interiors are {x : R^T x > 0}).
  sin b >= 0: x = (1, cb - e sb, sb + e cb),  e = cb/2
  sin b <  0: x = (1, -sb + e cb, cb + e sb), e = cb/2   (written with s = -sb > 0)
"""
import sympy as sp
c, s = sp.symbols('c s', positive=True)         # c = cos b > 0, s = |sin b| >= 0 (s = 0 also ok by continuity of the formulas)
res = {}
for name, sb in (('sin b >= 0', s), ('sin b < 0', -s)):
    cb = c; e = c / 2
    x = sp.Matrix([1, cb - e*sb, sb + e*cb]) if name == 'sin b >= 0' else sp.Matrix([1, -sb + e*cb, cb + e*sb])
    R2 = sp.Matrix([[1, 0, 0], [0, cb, -sb], [0, sb, cb]])
    vals = list(x) + list(R2.T * x)
    vals = [sp.simplify(v.subs(s**2, 1 - c**2)) for v in vals]
    res[name] = [str(v) for v in vals]
    print(name, vals)
print('each entry is positive for 0 < c <= 1 (sqrt(1-c^2) <= 1 < 2)')
