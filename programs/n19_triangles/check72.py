# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Classify the N=19 runs: is each 72-degree result the icosahedron minus a face (by center distances)?"""
import json, glob, numpy as np
from pack import Problem
from ico import ico_faces
P = Problem(19, 's2')
F = ico_faces(); C = np.array([T.sum(1) for T in F]); C /= np.linalg.norm(C, axis=1)[:, None]
sig = lambda C: np.sort(np.round((C @ C.T)[np.triu_indices(len(C), 1)], 6))
ref = sig(C[:19])
for f in sorted(glob.glob('*.jsonl')):
    out = []
    for l in open(f):
        r = json.loads(l)
        if abs(r['theta_deg'] - 72) > 1e-6: out.append(round(r['theta_deg'], 4)); continue
        Ts = P.tris(np.deg2rad(72), np.array(r['qs']))
        Cc = np.array([T.sum(1) for T in Ts]); Cc /= np.linalg.norm(Cc, axis=1)[:, None]
        out.append('ico' if np.allclose(sig(Cc), ref, atol=1e-4) else 'other72')
    print(f, out)
