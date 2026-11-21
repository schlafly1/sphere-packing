# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Geometry for the N=19 viewer: user's packing in C3-axis-up coordinates, the icosahedron minus a face,
the matching between them, a separating-axis disjointness test, and the morph path."""
import json, os, itertools
import numpy as np
from scipy.optimize import linear_sum_assignment
from scipy.spatial.transform import Rotation as Rot, Slerp
HERE = os.path.dirname(os.path.abspath(__file__))
import sys; sys.path.insert(0, HERE)
from pack import T0, quat2mat

def nrm(v): return v / np.linalg.norm(v)
def theta_edgecos(th): c = np.cos(th); return c / (1 - c)

def frame_to(a, b):
    """rotation taking unit a to unit b"""
    v = np.cross(a, b); c = a @ b
    if np.linalg.norm(v) < 1e-14: return np.eye(3) if c > 0 else np.diag([1, -1, -1.0])
    K = np.array([[0, -v[2], v[1]], [v[2], 0, -v[0]], [-v[1], v[0], 0]])
    return np.eye(3) + K + K @ K / (1 + c)

def user_packing():
    d = json.load(open(os.path.join(HERE, 'user_polished.json')))
    th = np.radians(d['theta_deg']); R = [quat2mat(np.array(q)) for q in d['qs']]
    C = np.array([nrm(r @ T0(th).sum(1)) for r in R])
    G = C @ C.T; sig = [tuple(np.round(np.sort(G[i]), 5)) for i in range(19)]
    from collections import Counter
    cl = Counter(sig); ax = [i for i in range(19) if cl[sig[i]] == 1][0]
    A = frame_to(C[ax], np.array([0, 0, 1.0]))
    R = [A @ r for r in R]
    return th, R, ax

def ico_minus_face():
    """20 icosahedron faces as rotations of T0(72deg), one face centered at +z; returns rotations, the
    index of the face at -z (removed)."""
    p = (1 + 5 ** .5) / 2; V = []
    for s1 in (1, -1):
        for s2 in (1, -1):
            V += [(0, s1, s2 * p), (s1, s2 * p, 0), (s2 * p, 0, s1)]
    V = np.array([nrm(np.array(v, float)) for v in V]); F = []
    for a, b, c in itertools.combinations(range(12), 3):
        if all(abs(V[x] @ V[y] - 5 ** -.5) < 1e-9 for x, y in ((a, b), (b, c), (a, c))):
            T = V[[a, b, c]].T
            if np.linalg.det(T) < 0: T = T[:, [0, 2, 1]]
            F.append(T)
    A = frame_to(nrm(F[0].sum(1)), np.array([0, 0, 1.0]))
    F = [A @ T for T in F]
    B = T0(np.radians(72)); Binv = np.linalg.inv(B)
    R = []
    for T in F:
        M = T @ Binv; U, S, Vt = np.linalg.svd(M); R.append(U @ Vt)
    cz = [nrm(T.sum(1))[2] for T in F]
    hole = int(np.argmin(cz))
    return R, hole

def cones_disjoint(Ts, tol=0.0):
    """Ts: (K,3,3) vertices as columns. For all pairs return the best separation margin via SAT over
    15 candidate normals (edge-plane normals of both cones, v_i x w_j); >0 means disjoint interiors."""
    K = len(Ts); I, J = np.triu_indices(K, 1)
    A, B = Ts[I], Ts[J]                                   # (P,3,3)
    def en(T):
        return np.stack([np.cross(T[:, :, (k + 1) % 3], T[:, :, (k + 2) % 3]) for k in range(3)], 1)
    cand = [en(A), en(B)]
    cand.append(np.stack([np.cross(A[:, :, k], B[:, :, l]) for k in range(3) for l in range(3)], 1))
    N = np.concatenate(cand, 1)                            # (P,15,3)
    N = N / np.linalg.norm(N, axis=2, keepdims=True).clip(1e-300)
    da = np.einsum('pnx,pxk->pnk', N, A); db = np.einsum('pnx,pxk->pnk', N, B)
    m1 = np.minimum(da.min(2), -db.max(2)); m2 = np.minimum(-da.max(2), db.min(2))
    return np.maximum(m1, m2).max(1)                       # (P,)

def tris(th, R): B = T0(th); return np.array([r @ B for r in R])

def max_theta(R, lo=np.radians(60), hi=np.radians(72.2), it=40):
    for _ in range(it):
        mid = (lo + hi) / 2
        if cones_disjoint(tris(mid, R)).min() >= -1e-12: lo = mid
        else: hi = mid
    return lo

def matching():
    thu, Ru, ax = user_packing()
    Ri, hole = ico_minus_face()
    keep = [k for k in range(20) if k != hole]
    Cu = np.array([nrm(r @ T0(thu).sum(1)) for r in Ru])
    best = None
    for phi in np.radians(np.arange(0, 120, 0.25)):
        Z = Rot.from_rotvec([0, 0, phi]).as_matrix()
        Ci = np.array([nrm(Z @ Ri[k] @ T0(np.radians(72)).sum(1)) for k in keep])
        cost = np.arccos(np.clip(Cu @ Ci.T, -1, 1))
        r, c = linear_sum_assignment(cost)
        tot = cost[r, c].sum()
        if best is None or tot < best[0]: best = (tot, phi, c, cost[r, c].max())
    tot, phi, c, worst = best
    Z = Rot.from_rotvec([0, 0, phi]).as_matrix()
    Rico = [Z @ Ri[keep[c[i]]] for i in range(19)]
    # choose cyclic relabeling of the ico triangle closest in rotation to the user's
    P = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0.0]])   # T0 is C3-symmetric about z: T0 @ P-perm
    B = T0(np.radians(72)); out = []
    for i in range(19):
        cands = []
        for k in range(3):
            # relabel vertices cyclically: R' = R @ Rz(120k)
            Rz = Rot.from_rotvec([0, 0, 2 * np.pi * k / 3]).as_matrix()
            Rc = Rico[i] @ Rz
            ang = np.linalg.norm(Rot.from_matrix(Rc.T @ Ru[i]).as_rotvec())
            cands.append((ang, Rc))
        out.append(min(cands, key=lambda x: x[0])[1])
    return thu, Ru, ax, out, np.degrees(phi), np.degrees(worst)

if __name__ == '__main__':
    thu, Ru, ax, Rico, phi, worst = matching()
    print('user theta', np.degrees(thu), 'axis triangle', ax, 'match phi', phi, 'max center move deg', worst)
    print('user margin', cones_disjoint(tris(thu - 1e-9, Ru)).min(), 'ico margin', cones_disjoint(tris(np.radians(72) - 1e-9, Rico)).min())
    rots = [Slerp([0, 1], Rot.from_matrix([Rico[i], Ru[i]])) for i in range(19)]
    for t in np.linspace(0, 1, 11):
        R = [s([t]).as_matrix()[0] for s in rots]
        print(round(t, 2), np.degrees(max_theta(R)))
