# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Numerical packings of congruent equilateral spherical triangles.
mode 'rp2' : M triangles Q_k T0 plus antipodes -Q_k T0 (2M on S^2), antipodally symmetric.
mode 's2'  : M independent triangles on S^2.
Disjoint interiors of two triangles <=> the cones are separated by a plane through 0 (convex cones),
so each pair carries an explicit unit normal n with n.v >= 0 on one triangle and n.w <= 0 on the other.
Maximize theta (vertex angle)."""
import numpy as np
from scipy.optimize import minimize

def T0(th):
    c = np.cos(th)
    cR = np.sqrt((1 + c) / (3 * (1 - c))); sR = np.sqrt(max(1 - cR * cR, 0))
    ang = 2 * np.pi * np.arange(3) / 3
    return np.stack([sR * np.cos(ang), sR * np.sin(ang), cR * np.ones(3)])  # columns = vertices

def edge_cos(th):
    c = np.cos(th); return c / (1 - c)

def quat2mat(q):
    q = q / np.linalg.norm(q); w, x, y, z = q
    return np.array([[1 - 2 * (y * y + z * z), 2 * (x * y - z * w), 2 * (x * z + y * w)],
                     [2 * (x * y + z * w), 1 - 2 * (x * x + z * z), 2 * (y * z - x * w)],
                     [2 * (x * z - y * w), 2 * (y * z + x * w), 1 - 2 * (x * x + y * y)]])

class Problem:
    def __init__(self, M, mode):
        self.M, self.mode = M, mode
        K = 2 * M if mode == 'rp2' else M
        self.K = K
        if mode == 'rp2':
            sig = lambda a: (a + M) % (2 * M)
            pairs = []
            for a in range(K):
                for b in range(a + 1, K):
                    if (a, b) <= tuple(sorted((sig(a), sig(b)))):
                        pairs.append((a, b))
        else:
            pairs = [(a, b) for a in range(K) for b in range(a + 1, K)]
        self.pairs = pairs; self.P = len(pairs)
        self.nv = 1 + 4 * M + 3 * self.P

    def unpack(self, x):
        M = self.M
        return x[0], x[1:1 + 4 * M].reshape(M, 4), x[1 + 4 * M:].reshape(self.P, 3)

    def tris(self, th, qs):
        B = T0(th); out = []
        for q in qs:
            out.append(quat2mat(q) @ B)
        if self.mode == 'rp2':
            out = out + [-T for T in out]
        return out

    def owner(self, a):  # (rotation index, sign)
        return (a % self.M, 1 if a < self.M else -1) if self.mode == 'rp2' else (a, 1)

    def cons(self, x):
        th, qs, ns = self.unpack(x)
        Ts = self.tris(th, qs); c = []
        for p, (a, b) in enumerate(self.pairs):
            n = ns[p]
            c.extend(n @ Ts[a]); c.extend(-(n @ Ts[b]))
        return np.array(c)

    def cons_jac(self, x):
        th, qs, ns = self.unpack(x)
        M = self.M; B = T0(th); h = 1e-7
        dB = (T0(th + h) - T0(th - h)) / (2 * h)
        Rs = [quat2mat(q) for q in qs]
        dR = []
        for q in qs:
            d = []
            for j in range(4):
                e = np.zeros(4); e[j] = 1e-7
                d.append((quat2mat(q + e) - quat2mat(q - e)) / 2e-7)
            dR.append(d)
        J = np.zeros((6 * self.P, self.nv))
        r = 0
        for p, (a, b) in enumerate(self.pairs):
            n = ns[p]
            for tri, s0 in ((a, 1), (b, -1)):
                k, sg = self.owner(tri); s = s0 * sg
                V = Rs[k] @ B
                for v in range(3):
                    J[r, 0] = s * n @ (Rs[k] @ dB[:, v])
                    for j in range(4):
                        J[r, 1 + 4 * k + j] = s * n @ (dR[k][j] @ B[:, v])
                    J[r, 1 + 4 * M + 3 * p:1 + 4 * M + 3 * p + 3] = s * V[:, v]
                    r += 1
        return J

    def eq(self, x):
        th, qs, ns = self.unpack(x)
        return np.r_[(ns * ns).sum(1) - 1, (qs * qs).sum(1) - 1]

    def eq_jac(self, x):
        th, qs, ns = self.unpack(x); M = self.M
        J = np.zeros((self.P + M, self.nv))
        for p in range(self.P):
            J[p, 1 + 4 * M + 3 * p:1 + 4 * M + 3 * p + 3] = 2 * ns[p]
        for k in range(M):
            J[self.P + k, 1 + 4 * k:1 + 4 * k + 4] = 2 * qs[k]
        return J

    def best_normals(self, th, qs):
        """for each pair, the SAT candidate normal with the largest margin."""
        Ts = self.tris(th, qs); ns = []; worst = np.inf
        for a, b in self.pairs:
            A, Bm = Ts[a], Ts[b]
            cands = [np.cross(A[:, i], A[:, j]) for i in range(3) for j in range(3) if i != j] + \
                    [np.cross(Bm[:, i], Bm[:, j]) for i in range(3) for j in range(3) if i != j] + \
                    [s * np.cross(A[:, i], Bm[:, j]) for i in range(3) for j in range(3) for s in (1, -1)]
            best, bn = -np.inf, None
            for n in cands:
                l = np.linalg.norm(n)
                if l < 1e-12: continue
                n = n / l
                m = min((n @ A).min(), (-(n @ Bm)).min())
                if m > best: best, bn = m, n
            ns.append(bn); worst = min(worst, best)
        return np.array(ns), worst

    def solve(self, th0, qs0, maxiter=400):
        ns, _ = self.best_normals(th0, qs0)
        x0 = np.r_[th0, np.asarray(qs0).ravel(), ns.ravel()]
        lb = [np.deg2rad(61)] + [-2] * (self.nv - 1); ub = [np.deg2rad(150)] + [2] * (self.nv - 1)
        res = minimize(lambda x: -x[0], x0, jac=lambda x: np.r_[-1, np.zeros(self.nv - 1)], method='SLSQP',
                       bounds=list(zip(lb, ub)),
                       constraints=[dict(type='ineq', fun=self.cons, jac=self.cons_jac),
                                    dict(type='eq', fun=self.eq, jac=self.eq_jac)],
                       options=dict(maxiter=maxiter, ftol=1e-13))
        th, qs, _ = self.unpack(res.x)
        qs = qs / np.linalg.norm(qs, axis=1, keepdims=True)
        _, margin = self.best_normals(th, qs)  # independent check (exact SAT)
        return th, qs, margin, res
