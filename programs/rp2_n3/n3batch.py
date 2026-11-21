# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Batched separation margin (vectorized version of n3lib.sep_margin)."""
import numpy as np
from itertools import combinations
PAIRS = list(combinations(range(6), 2))

def sep_margin_batch(A, B):
    """A, B: (n,3,3) rotation-like (orthogonal) vertex matrices. Returns (n,) margins."""
    n = A.shape[0]
    M = np.einsum('nki,nkj->nij', A, B)            # A^T B
    G = np.concatenate([np.broadcast_to(np.eye(3), (n, 3, 3)), -np.transpose(M, (0, 2, 1))], axis=1)  # rows: e_i, -M[:,j]
    best = np.full(n, -np.inf)
    for a, b in PAIRS:
        y = np.cross(G[:, a], G[:, b])
        ny = np.linalg.norm(y, axis=1)
        ok = ny > 1e-12
        y = y / np.where(ok, ny, 1)[:, None]
        for s in (1, -1):
            yy = s * y
            nA = yy                                   # n.A_k = (A^T n)_k = yy_k
            nB = np.einsum('nk,nkj->nj', yy, M)        # n.B_j = (M^T yy)_j
            val = np.minimum(nA.min(axis=1), (-nB).min(axis=1))
            val = np.where(ok, val, -np.inf)
            best = np.maximum(best, val)
    return best

def lifts_batch(R):
    return [R, -R[:, :, [0, 2, 1]]]

def packing_margin_batch(Rs):
    L = [lifts_batch(R) for R in Rs]
    m = np.full(Rs[0].shape[0], np.inf)
    for i, j in combinations(range(len(Rs)), 2):
        for A in L[i]:
            for B in L[j]:
                m = np.minimum(m, sep_margin_batch(A, B))
    return m
