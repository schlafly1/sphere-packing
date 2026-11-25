# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'analysis'))
import json, glob, numpy as np
from pack import Problem
P = Problem(19, 's2'); TS = 72.028937739719986
def sig(r):
    Ts = P.tris(np.deg2rad(r['final_theta']), np.array(r['qs'])); C = np.array([T.sum(1) for T in Ts]); C /= np.linalg.norm(C, axis=1)[:, None]
    G = C @ C.T; return np.sort(G[np.triu_indices(19, 1)])
rows = [json.loads(l) for f in sorted(glob.glob('res_*.jsonl')) for l in open(f)]
top = [r for r in rows if abs(r['final_theta'] - TS) < 1e-6]
ref = sig(top[0]); d = [np.abs(sig(r) - ref).max() for r in top]
print(len(top), 'theta* runs; max deviation of sorted center-Gram signature from the first: %.2e' % max(d))
