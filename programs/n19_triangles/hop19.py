# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Starts for N=19: icosahedron minus one face with k triangles re-placed at random, then SLSQP."""
import numpy as np, sys, json, time
from pack import Problem, T0
from ico import ico_faces, face_quats
seed, n = int(sys.argv[1]), int(sys.argv[2])
P = Problem(19, 's2'); rng = np.random.default_rng(seed)
qs0 = face_quats(ico_faces()[:19])
out = open(f'hop19_{seed}.jsonl', 'a')
for t in range(n):
    t0 = time.time(); qs = qs0.copy()
    k = rng.integers(1, 6)
    for i in rng.choice(19, k, replace=False): qs[i] = rng.normal(size=4)
    qs += rng.normal(scale=rng.choice([0.0, 0.01, 0.05]), size=qs.shape)
    th, q, mg, res = P.solve(np.deg2rad(rng.choice([62.0, 66.0, 69.0])), qs, maxiter=1500)
    print(f'k={k} {np.degrees(th):.9f} margin {mg:.2e} it {res.nit} {time.time()-t0:.0f}s', flush=True)
    out.write(json.dumps(dict(k=int(k), theta_deg=float(np.degrees(th)), margin=float(mg), qs=q.tolist())) + '\n'); out.flush()
