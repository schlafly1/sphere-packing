# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import numpy as np
from pack import T0, quat2mat
def ico_faces():
    p = (1 + 5 ** .5) / 2
    V = []
    for s1 in (1, -1):
        for s2 in (1, -1):
            V += [(0, s1, s2 * p), (s1, s2 * p, 0), (s2 * p, 0, s1)]
    V = np.array(V, float); V /= np.linalg.norm(V[0])
    F = []
    n = len(V)
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                if all(abs(V[a] @ V[b] - 1 / 5 ** .5) < 1e-9 for a, b in ((i, j), (j, k), (i, k))):
                    T = V[[i, j, k]].T
                    if np.linalg.det(T) < 0: T = T[:, [0, 2, 1]]
                    F.append(T)
    return F
def mat2quat(R):
    w = np.sqrt(max(0, 1 + np.trace(R))) / 2
    if w > 1e-6:
        return np.array([w, (R[2, 1] - R[1, 2]) / (4 * w), (R[0, 2] - R[2, 0]) / (4 * w), (R[1, 0] - R[0, 1]) / (4 * w)])
    raise ValueError
def face_quats(F, th=np.deg2rad(72)):
    B = T0(th); qs = []
    for T in F:
        R = T @ np.linalg.inv(B)
        U, S, Vt = np.linalg.svd(R); R = U @ Vt
        if np.linalg.det(R) < 0: raise ValueError
        try: q = mat2quat(R)
        except ValueError:
            # rotate base by tiny amount fallback
            from scipy.spatial.transform import Rotation
            x, y, z, w = Rotation.from_matrix(R).as_quat(); q = np.array([w, x, y, z])
        qs.append(q)
    return np.array(qs)
