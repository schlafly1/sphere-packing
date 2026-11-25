# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Wider N=19 search. modes: rand, c3, nd3 (near-D3: D3-symmetric 18 + 1 random), twico (twisted icosahedron minus a face).
Ico-minus-face trap: detected by center distances; then a collective twist kick is applied and SLSQP re-run (recorded)."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'analysis'))
import numpy as np, sys, json, time
from pack import Problem, T0, quat2mat
from ico import ico_faces, face_quats
from scipy.spatial.transform import Rotation as Rot
mode, seed, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rng = np.random.default_rng(seed); P = Problem(19, 's2')
F = ico_faces(); Ci = np.array([T.sum(1) for T in F]); Ci /= np.linalg.norm(Ci, axis=1)[:, None]
sig = lambda C: np.sort(np.round((C @ C.T)[np.triu_indices(len(C), 1)], 5))
REF = sig(Ci[:19])
def q_of(R): x, y, z, w = Rot.from_matrix(R).as_quat(); return np.array([w, x, y, z])
def centers(th, qs):
    Ts = P.tris(th, qs); C = np.array([T.sum(1) for T in Ts]); return C / np.linalg.norm(C, axis=1)[:, None]
def is_ico(th, qs): return abs(np.degrees(th) - 72) < 1e-6 and np.allclose(sig(centers(th, qs)), REF, atol=1e-3)
def rotz(a): return Rot.from_rotvec([0, 0, a]).as_matrix()
def start():
    if mode == 'rand': return Rot.random(19, random_state=rng.integers(1 << 31)).as_quat()[:, [3, 0, 1, 2]], rng.uniform(55, 66)
    if mode == 'c3':   # axis z: one triangle on axis (random twist) + 6 random orbits
        qs = [q_of(rotz(rng.uniform(0, 2 * np.pi)))]
        for _ in range(6):
            R = Rot.random(random_state=rng.integers(1 << 31)).as_matrix()
            for k in range(3): qs.append(q_of(rotz(2 * np.pi * k / 3) @ R))
        return np.array(qs), rng.uniform(60, 68)
    if mode == 'nd3':  # D3 = <rotz(120), rotx(180)>: three random orbits of 6 + one random triangle
        G = [rotz(2 * np.pi * k / 3) @ m for k in range(3) for m in (np.eye(3), np.diag([1, -1, -1]))]
        qs = []
        for _ in range(3):
            R = Rot.random(random_state=rng.integers(1 << 31)).as_matrix(); qs += [q_of(g @ R) for g in G]
        qs.append(Rot.random(random_state=rng.integers(1 << 31)).as_quat()[[3, 0, 1, 2]])
        return np.array(qs), rng.uniform(60, 68)
    if mode == 'twico':  # icosahedron minus a random face, each face twisted about its center by alpha + noise, drift noise
        drop = rng.integers(20); Fs = [F[k] for k in range(20) if k != drop]; qs0 = face_quats(Fs)
        a = rng.uniform(-0.12, 0.12); out = []
        for k, q in enumerate(qs0):
            c = Fs[k].sum(1); c /= np.linalg.norm(c)
            tw = Rot.from_rotvec(c * (a + rng.normal(scale=0.02))).as_matrix()
            dr = Rot.from_rotvec(rng.normal(scale=0.03, size=3)).as_matrix()
            out.append(q_of(dr @ tw @ quat2mat(q)))
        return np.array(out), rng.uniform(68, 71.5)
def kick(th, qs, amp=0.055):
    Ts = P.tris(th, qs); out = []
    for T, q in zip(Ts, qs):
        c = T.sum(1); c /= np.linalg.norm(c)
        out.append(q_of(Rot.from_rotvec(c * (amp + rng.normal(scale=0.01)) + rng.normal(scale=0.01, size=3)).as_matrix() @ quat2mat(q)))
    return np.array(out)
out = open(f'res_{mode}_{seed}.jsonl', 'a')
for t in range(n):
    t0 = time.time(); qs, th0 = start()
    th, q, mg, res = P.solve(np.deg2rad(th0), qs, maxiter=2000); ico = is_ico(th, q); rec = dict(mode=mode, seed=seed, t=t, theta=float(np.degrees(th)), margin=float(mg), ico=bool(ico))
    if ico:
        th2, q2, mg2, _ = P.solve(np.deg2rad(71.8), kick(th, q), maxiter=2000)
        rec.update(kick_theta=float(np.degrees(th2)), kick_margin=float(mg2), kick_ico=bool(is_ico(th2, q2))); th, q = th2, q2
        if seed >= 2:   # extra escape attempts with random amplitudes and signs
            tries = 0
            while is_ico(th, q) and tries < 4:
                tries += 1; amp = rng.choice([-1, 1]) * rng.uniform(0.03, 0.15)
                th, q, mg, _ = P.solve(np.deg2rad(71.8), kick(th, q, amp), maxiter=2000)
            rec['extra_kicks'] = tries
    rec['final_theta'] = float(np.degrees(th)); rec['qs'] = q.tolist(); rec['sec'] = round(time.time() - t0, 1)
    out.write(json.dumps(rec) + '\n'); out.flush()
    print(mode, t, '%.9f' % rec['theta'], 'ico' if ico else '', '-> %.9f' % rec['final_theta'] if ico else '', rec['sec'], 's', flush=True)
