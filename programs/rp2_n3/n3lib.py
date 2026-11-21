# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Core numerics for RP^2, N=3, theta=90 deg: triangles are octants R e_i of rotations R."""
import numpy as np
from itertools import combinations

E = np.eye(3)

def Rx(b):
    c, s = np.cos(b), np.sin(b)
    return np.array([[1, 0, 0], [0, c, -s], [0, s, c]])

def Ry_oct(c):
    """octant with vertex e2 and wedge angle c measured from e3 toward e1: columns e2, d, d'."""
    sc, cc = np.sin(c), np.cos(c)
    return np.array([[0, sc, cc], [1, 0, 0], [0, cc, -sc]])

def Rz_oct(c):
    """octant with vertex e3, wedge angle c measured from e1 toward e2: columns e3, d, d'."""
    return np.array([[0, np.cos(c), -np.sin(c)], [0, np.sin(c), np.cos(c)], [1, 0, 0]])

def rotvec(w):
    th = np.linalg.norm(w)
    if th < 1e-15:
        return np.eye(3)
    k = w / th
    K = np.array([[0, -k[2], k[1]], [k[2], 0, -k[0]], [-k[1], k[0], 0]])
    return np.eye(3) + np.sin(th) * K + (1 - np.cos(th)) * K @ K

def lifts(R):
    return [R, -R[:, [0, 2, 1]]]

def sep_margin(A, B):
    """Largest m such that some unit n has n.A_k >= m and n.B_k <= -m (m<=0 for touching cones).
    Interiors of cone(A), cone(B) are disjoint iff m >= 0 (up to tolerance).  Computed by
    enumerating candidate extreme rays of {y >= 0, M^T y <= 0} (M = A^T B, A orthogonal)."""
    M = A.T @ B
    G = [E[i] for i in range(3)] + [-M[:, j] for j in range(3)]
    best = -np.inf
    for a, b in combinations(range(6), 2):
        y = np.cross(G[a], G[b])
        ny = np.linalg.norm(y)
        if ny < 1e-12:
            continue
        for s in (1, -1):
            yy = s * y / ny
            n = A @ yy  # A orthogonal: n unit
            val = min(min(n @ A[:, k] for k in range(3)), min(-(n @ B[:, k]) for k in range(3)))
            best = max(best, val)
    return best

def overlap_witness(A, B):
    """Positive t if interiors overlap: max t s.t. A^T B beta >= t, beta >= t, sum beta = 1."""
    from scipy.optimize import linprog
    M = A.T @ B
    # vars beta(3), t ; maximize t
    c = np.r_[0, 0, 0, -1.0]
    Aub = np.vstack([np.c_[-M, np.ones(3)], np.c_[-np.eye(3), np.ones(3)]])
    bub = np.zeros(6)
    r = linprog(c, A_ub=Aub, b_ub=bub, A_eq=[[1, 1, 1, 0]], b_eq=[1], bounds=[(None, None)] * 4)
    return -r.fun

def packing_margin(Rs):
    """min over the 12 cross pairs of lifts of the separation margin (>= -tol means packing)."""
    L = [lifts(R) for R in Rs]
    m = np.inf
    for i, j in combinations(range(len(Rs)), 2):
        for A in L[i]:
            for B in L[j]:
                m = min(m, sep_margin(A, B))
    return m

def shared_axes(A, B, tol=1e-7):
    return [(i, j) for i in range(3) for j in range(3) if abs(abs(A[:, i] @ B[:, j]) - 1) < tol]

def kind(A, B, tol=1e-7):
    return 'S' if shared_axes(A, B, tol) else 'M'

def common_vertex(Rs, tol=1e-7):
    return any(all(any(abs(abs(a @ b) - 1) < tol for b in R.T) for R in Rs[1:]) for a in Rs[0].T)

def zero_pairs(A, B, tol=1e-7):
    """index pairs (i,j) with A_i . B_j = 0 (vertex of A orthogonal to vertex of B)."""
    G = A.T @ B
    return [(i, j) for i in range(3) for j in range(3) if abs(G[i, j]) < tol]

def pattern(Rs, tol=1e-7):
    ks = [kind(Rs[i], Rs[j], tol) for i, j in [(0, 1), (0, 2), (1, 2)]]
    return ''.join(sorted(ks, reverse=True))  # 'SSS','SSM','SMM','MMM'

def classify(Rs, tol=1e-7):
    p = pattern(Rs, tol)
    if p == 'SSS':
        return 'fan' if common_vertex(Rs, tol) else 'SSS-without-common-vertex'
    return {'SMM': 'hybrid', 'MMM': 'pinwheel', 'SSM': 'SSM'}[p]
