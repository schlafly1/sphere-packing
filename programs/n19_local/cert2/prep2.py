# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Add non-lifted shared-edge alternatives: alpha = i's two shared vertices outside j's shared edge,
beta = j's two shared vertices outside i's shared edge.  Uses the float packing for signs."""
import json, sys, numpy as np
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'analysis'))
from geom import load, tris
D = json.load(open('../cert/data.json'))
th, qs = load(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'analysis', 'user_polished.json')); Ts = tris(th, qs)
def side(j, e):
    p, q, r = Ts[j][:, (e + 1) % 3], Ts[j][:, (e + 2) % 3], Ts[j][:, e]; return int(-np.sign(np.linalg.det(np.c_[p, q, r])))
sc = []
for t in D['shared']:
    i, ai, j, bj = t['i'], t['ai'], t['j'], t['bj']
    ej = 3 - bj[0] - bj[1]; ei = 3 - ai[0] - ai[1]
    alpha = [[i, a, j, ej, side(j, ej)] for a in ai]
    beta = [[j, b, i, ei, side(i, ei)] for b in bj]
    sc.append([alpha, beta])
D['sharedcons'] = sc
json.dump(D, open('data2.json', 'w'))
print(sc)
