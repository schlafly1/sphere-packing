# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Pair-wise relative-pose tools for N=4 squares (circumradius RT).
Relative pose of pair (i,j): d = centre distance; a_i = ccw angle (about c_i) from u_ij (unit tangent at c_i towards c_j)
to square i's vertex-0 direction; a_j likewise with u_ji.  Angles mod 90 deg.
Canonical pose: c_i = e_z, u_ij = e_x; c_j = (sin d, 0, cos d), u_ji = (-cos d, 0, sin d).
Motion facts: changing d by dd = rotation of square j about e_y by dd (displacement <= dd); changing a_k by da =
rotation about c_k (displacement <= da*sin RT).
MARGIN m(d,a_i,a_j) = max over candidate points p of min over the 8 edge circles of signed angular distance
(>0 => p interior to both).  If m > max(A_i, A_j), where A_k bounds the total displacement of square k, the pair
overlaps for every pose in the set.  Similarly SEP = plane separation margin: if SEP > A_i + A_j the pair is
certainly disjoint.
PairTable: lazily-filled grid table (dict cache, persisted with save/load) of (m, sep) at grid poses with steps
(gd, ga); lookup adds the grid offset to the displacement budget."""
import numpy as np, itertools, pickle, os
import n4_far as F
_PR = np.array(list(itertools.combinations(range(8), 2))); _TR = np.array(list(itertools.combinations(range(8), 3)))
def local_normals(RT):
    V = np.array([[np.sin(RT)*np.cos(k*np.pi/2), np.sin(RT)*np.sin(k*np.pi/2), np.cos(RT)] for k in range(4)])
    N = np.cross(V, np.roll(V, -1, 0)); return V, N/np.linalg.norm(N, axis=1)[:,None]
def canon_frames(d, ai, aj):
    Fi = F.Rz(ai)
    c = np.array([np.sin(d), 0, np.cos(d)]); u = np.array([-np.cos(d), 0, np.sin(d)])
    e1 = np.cos(aj)*u + np.sin(aj)*np.cross(c, u); return Fi, np.column_stack([e1, np.cross(c, e1), c])
def margin(Fi, Fj, RT):
    V, Nl = local_normals(RT); N = np.vstack([Nl @ Fi.T, Nl @ Fj.T])
    a, b, c = N[_TR[:,0]], N[_TR[:,1]], N[_TR[:,2]]
    p = np.cross(a-b, a-c); nn = np.linalg.norm(p, axis=1); p = p[nn > 1e-12]/nn[nn > 1e-12,None]
    q = N[_PR[:,0]] + N[_PR[:,1]]; q = q[np.linalg.norm(q, axis=1) > 1e-12]; q /= np.linalg.norm(q, axis=1)[:,None]
    P = np.vstack([p, -p, q, N, Fi[:,2], Fj[:,2]])
    return float(np.arcsin(np.clip((P @ N.T).min(1), -1, 1)).max())
def separation(Fi, Fj, RT):
    """max over SAT candidate planes of min(angular gap of i below plane, of j above plane)"""
    V, _ = local_normals(RT); A = V @ Fi.T; B = V @ Fj.T
    C = [np.cross(A[k], A[(k+1)%4]) for k in range(4)] + [np.cross(B[k], B[(k+1)%4]) for k in range(4)] + [np.cross(a, b) for a in A for b in B]
    C = np.array(C); nn = np.linalg.norm(C, axis=1); C = C[nn > 1e-12]/nn[nn > 1e-12,None]; C = np.vstack([C, -C])
    gi = np.arcsin(np.clip(-(C @ A.T).max(1), -1, 1)); gj = np.arcsin(np.clip((C @ B.T).min(1), -1, 1))
    return float(np.minimum(gi, gj).max())     # >0: separated; budget per side is that gap
def rel_pose(Fi, Fj):
    ci, cj = Fi[:,2], Fj[:,2]; d = np.arccos(np.clip(ci@cj, -1, 1))
    def ang(F0, c, other):
        u = other - (other@c)*c; u /= np.linalg.norm(u); e1 = F0[:,0]
        return np.arctan2(e1 @ np.cross(c, u), e1 @ u) % (np.pi/2)
    return d, ang(Fi, ci, cj), ang(Fj, cj, ci)
class PairTable:
    def __init__(self, RT, gd=np.radians(0.05), ga=np.radians(0.1)):
        self.RT, self.gd, self.ga, self.c = RT, gd, ga, {}; self.hits = self.miss = 0
    def entry(self, kd, ka, kb):
        key = (kd, ka % self.na, kb % self.na)
        if key in self.c: self.hits += 1; return self.c[key]
        self.miss += 1; Fi, Fj = canon_frames(kd*self.gd, key[1]*self.ga, key[2]*self.ga)
        v = (margin(Fi, Fj, self.RT), separation(Fi, Fj, self.RT)); self.c[key] = v; return v
    @property
    def na(self): return int(round((np.pi/2)/self.ga))
    def classify(self, Fi, Fj, Ai, Aj):
        """'overlap' / 'free' / None (ambiguous), sound given displacement budgets Ai, Aj of the two squares"""
        d, a, b = rel_pose(Fi, Fj)
        if not np.isfinite([d, a, b]).all() or d < 1e-6: return None   # degenerate pose: undecided (sound)
        kd, ka, kb = round(d/self.gd), round(a/self.ga), round(b/self.ga)
        sR = np.sin(self.RT); oi = abs(a - ka*self.ga)*sR; oj = abs(d - kd*self.gd) + abs(b - kb*self.ga)*sR
        m, s = self.entry(kd, ka, kb); TOL = 1e-12
        if m > max(Ai + oi, Aj + oj) + TOL: return 'overlap'
        if s > (Ai + oi) + (Aj + oj) + TOL: return 'free'
        return None
    def save(self, fn): pickle.dump((self.RT, self.gd, self.ga, self.c), open(fn, 'wb'))
    def load(self, fn):
        if os.path.exists(fn):
            RT, gd, ga, c = pickle.load(open(fn, 'rb'))
            if (RT, gd, ga) == (self.RT, self.gd, self.ga): self.c.update(c)
