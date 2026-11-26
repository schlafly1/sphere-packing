# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Python mirror of the Lean Taylor-model (TM) arithmetic: polys truncated at degree 2 plus an
# integer bound b with |F - eval p| <= b r^3 whenever |x_j| <= r <= 1/RD.
import polys as P
RD = 6666
def pw(k): return RD ** k
def cdv(a, k): return (a + pw(k) - 1) // pw(k)
def N0(p): return sum(cdv(abs(c), len(m)) for m, c in p.items())
def hiB(p, q):
    s = 0
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            d = len(m1) + len(m2)
            if d >= 3: s += cdv(abs(c1 * c2), d - 3)
    return s
def mulTr(p, q):
    r = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            if len(m1) + len(m2) <= 2:
                m = tuple(sorted(m1 + m2)); r[m] = r.get(m, 0) + c1 * c2
    return r
def tmul(A, B):
    (p, b), (q, c) = A, B
    return (mulTr(p, q), hiB(p, q) + N0(p) * c + N0(q) * b + cdv(b * c, 3))
def tadd(A, B): return (P.padd(A[0], B[0]), A[1] + B[1])
def tsub(A, B): return (P.psub(A[0], B[0]), A[1] + B[1])
def vTM(i, k): return [(p, 0) for p in P.vertP(i, k)]
def crossT(u, v): return [tsub(tmul(u[1], v[2]), tmul(u[2], v[1])), tsub(tmul(u[2], v[0]), tmul(u[0], v[2])), tsub(tmul(u[0], v[1]), tmul(u[1], v[0]))]
def dotT(u, v): return tadd(tadd(tmul(u[0], v[0]), tmul(u[1], v[1])), tmul(u[2], v[2]))
def consTM(J, E, I, A): return dotT(crossT(vTM(J, (E + 1) % 3), vTM(J, (E + 2) % 3)), vTM(I, A))
