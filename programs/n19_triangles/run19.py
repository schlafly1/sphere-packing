# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import numpy as np, sys, json, time
from pack import Problem, T0
from ico import ico_faces, face_quats
M = int(sys.argv[1]); mode = sys.argv[2]; seed = int(sys.argv[3]); n = int(sys.argv[4]); scale = float(sys.argv[5])
P = Problem(M, mode); rng = np.random.default_rng(seed)
F = ico_faces(); B = T0(np.deg2rad(72))
assert len(F) == 20
if mode == 's2':
    base_faces = F[:M]   # drop the last face(s)
else:
    # antipodal: pick one of each antipodal pair, drop one pair
    sel = []
    for T in F:
        c = T.sum(1)
        if not any(np.allclose(-c, F[s].sum(1)) for s in sel): sel.append(F.index(next(U for U in F if np.allclose(U.sum(1), c))))
    base_faces = [F[s] for s in sel[:M]]
qs0 = face_quats(base_faces)
P0 = P.tris(np.deg2rad(72), qs0); _, m0 = P.best_normals(np.deg2rad(72), qs0)
print('start margin at 72 deg', m0, flush=True)
out = open(f'run_{mode}{M}_{seed}.jsonl', 'a')
for t in range(n):
    t0 = time.time()
    qs = qs0 + rng.normal(scale=scale, size=qs0.shape) if scale > 0 else qs0.copy()
    if scale < 0: qs = rng.normal(size=qs0.shape)
    th, q, mg, res = P.solve(np.deg2rad(float(sys.argv[6]) if len(sys.argv) > 6 else (71.5 if scale >= 0 else 65)), qs, maxiter=1500)
    print(f'{np.degrees(th):.9f} margin {mg:.2e} it {res.nit} {res.message} {time.time()-t0:.0f}s', flush=True)
    out.write(json.dumps(dict(theta_deg=float(np.degrees(th)), margin=float(mg), qs=q.tolist())) + '\n'); out.flush()
