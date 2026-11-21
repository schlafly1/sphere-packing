# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Explicit parametrization of the M-pair varieties (vectorized).

An M pair (A,B) satisfies A_i . B_j = 0 for some vertex indices (Lean: rp2_pairwise_classification,
types A/B).  With T1 = E fixed, a frame R with R[i,j]=0 (column j orthogonal to e_i) is
  c = cos(a) u + sin(a) v   (u,v orthonormal basis of e_i^perp),
  R[:,j] = c, R[:,j+1] = cos(t) p + sin(t) q, R[:,j+2] = c x R[:,j+1]   (p,q basis of c^perp).
A further linear condition  w . R[:,n] = 0  is solved in closed form for a or t (two roots).
"""
import numpy as np

def unit(x): return x / np.linalg.norm(x, axis=-1, keepdims=True)

def perp_basis(c):
    """orthonormal p, q spanning c^perp (vectorized, c: (N,3))."""
    a = np.where(np.abs(c[:, :1]) < 0.9, np.array([[1.0, 0, 0]]), np.array([[0, 1.0, 0]]))
    p = unit(np.cross(c, a)); q = np.cross(c, p)
    return p, q

def plane_basis(i, N):
    e = np.eye(3); u = np.broadcast_to(e[(i + 1) % 3], (N, 3)); v = np.broadcast_to(e[(i + 2) % 3], (N, 3))
    return u, v

def build(j, c, t):
    N = c.shape[0]
    p, q = perp_basis(c)
    s = np.cos(t)[:, None] * p + np.sin(t)[:, None] * q
    R = np.empty((N, 3, 3))
    R[:, :, j] = c; R[:, :, (j + 1) % 3] = s; R[:, :, (j + 2) % 3] = np.cross(c, s)
    return R

def solve_angle(wA, wB, root):
    """solve wA cos x + wB sin x = 0: x = atan2(-wA, wB) (+ pi for root 1)."""
    return np.arctan2(-wA, wB) + np.pi * root

def frame_ij(i, j, a, t):
    u, v = plane_basis(i, a.shape[0])
    c = np.cos(a)[:, None] * u + np.sin(a)[:, None] * v
    return build(j, c, t)

def frame_ij_with(i, j, w, n, free, root):
    """frame with R[i,j]=0 and w.R[:,n]=0; 'free' is the remaining free angle."""
    N = w.shape[0]
    u, v = plane_basis(i, N)
    if n == j:   # solve for a, t free
        a = solve_angle(np.einsum('nk,nk->n', w, u), np.einsum('nk,nk->n', w, v), root)
        return frame_ij(i, j, a, free)
    a = free
    c = np.cos(a)[:, None] * u + np.sin(a)[:, None] * v
    p, q = perp_basis(c)
    if n == (j + 1) % 3:
        P, Q = p, q
    else:                         # column c x s(t) = cos t (c x p) + sin t (c x q)
        P, Q = np.cross(c, p), np.cross(c, q)
    t = solve_angle(np.einsum('nk,nk->n', w, P), np.einsum('nk,nk->n', w, Q), root)
    return build(j, c, t)
