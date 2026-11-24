#!/usr/bin/env python3
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Contact completeness for the two N = 3 saddles (exact SymPy check).

The Lean file lean/SphereTriangles/N3Saddles.lean proves first-order stationarity of the two
N = 3 saddle packings with a Farkas certificate on a *listed* set of contacts:

  Saddle 1 (C_s pass, cos theta = root of 4c^4 - 8c^3 + 4c^2 + 2c - 1 in (-1/2, 0)), five contacts
  (s1Cv/s1Ck/s1Cu/s1Cuk/s1Cw/s1Cwk):
    NP     vertex T1.v0 on edge T0.(v2,v0)
    south  vertex T1.v1 on edge T0.(v2,v0)
    apex   vertex T2.v0 on edge T0.(v0,v1)
    eastV  vertex T1.v2 on edge T2.(v1,v2)
    northE vertex T2.v1 on edge T1.(v2,v0)
  Saddle 2 (C_3h turbine, cos a = (1 - sqrt 33)/16), three contacts (s2ContactPath):
    vertex T(k+2).v0 on edge Tk.(v1,v2), k = 0, 1, 2.

Lean does not prove that these are *all* the tight contacts. This script checks that, using the
exact vertex coordinates of n3Saddle1Packing and n3Saddle2Packing. For every ordered pair of
distinct triangles it examines

  * all 54 vertex-edge pairs (3 triangles x 3 vertices x 2 other triangles x 3 edges): is the
    vertex on the great circle of the edge, and if so on the closed arc, at an endpoint, or off
    the arc; and is any vertex in the open interior of another triangle;
  * all 27 unordered edge-edge pairs: coplanar (same great circle), or crossing at a point
    interior to both arcs.

Zero tests are exact: a quantity whose 80-digit value is below 1e-50 is accepted as zero only if its
numerator reduces to 0 modulo the defining relations of the coordinates (a lex Groebner basis);
otherwise the script reports it as unresolved and fails. Signs of nonzero quantities are read from
the 80-digit evaluation (all of them are far above the working precision; the smallest is printed).

Exit status 0 and "CONTACT COMPLETENESS: PASS" mean: the tight incidences are exactly those generated
by the listed Lean contacts (for Saddle 1, the shared edge of T0 and T1, i.e. NP and south, plus
apex, eastV, northE), every other zero lies off the arc, no vertex lies in another triangle's open
interior, and no two edges cross.

Usage:  python3 programs/n3_saddles/contact_completeness.py
"""
import itertools
import sys

import mpmath
import sympy as sp

mpmath.mp.dps = 80
ZERO_TOL = mpmath.mpf(10) ** -50


class Field:
    """Exact coordinates: rational functions of symbols subject to polynomial relations."""

    def __init__(self, name, symbols, values, relations):
        self.name = name
        self.symbols = symbols
        self.values = values                      # symbol -> mpf
        self.G = sp.groebner(relations, *symbols, order="lex")
        self.min_nonzero = None
        self.unresolved = []

    def num(self, q):
        return sp.N(q.subs(self.values), 80) if q.free_symbols else sp.N(q, 80)

    def is_zero(self, q, what=""):
        q = sp.together(sp.expand(q))
        v = mpmath.mpf(str(self.num(q)))
        if abs(v) > ZERO_TOL:
            if self.min_nonzero is None or abs(v) < self.min_nonzero:
                self.min_nonzero = abs(v)
            return False
        P, _ = sp.fraction(q)
        P = sp.expand(P)
        if P == 0 or self.G.reduce(P)[1] == 0:
            return True
        self.unresolved.append(what)
        return True  # treated as zero but recorded; the run then fails

    def sign(self, q, what=""):
        if self.is_zero(q, what):
            return 0
        return 1 if self.num(sp.together(q)) > 0 else -1


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def edge(T, k):
    """Edge k of T is opposite vertex k: (v_{k+1}, v_{k+2}); inward normal v_{k+1} x v_{k+2}."""
    return (k + 1) % 3, (k + 2) % 3


def sweep(F, tris, edge_cos):
    out = []
    w = out.append
    w(f"== {F.name} ==")
    ok = True
    # sanity: unit vertices, equilateral with the stated edge cosine, positive orientation
    for i, T in enumerate(tris):
        for k in range(3):
            if not F.is_zero(dot(T[k], T[k]) - 1, f"unit T{i}.v{k}"):
                ok = False; w(f"  T{i}.v{k} not a unit vector")
            if not F.is_zero(dot(T[k], T[(k + 1) % 3]) - edge_cos, f"edge T{i}"):
                ok = False; w(f"  T{i} edge {k} has the wrong cosine")
        if F.sign(dot(T[0], cross(T[1], T[2]))) <= 0:
            ok = False; w(f"  T{i} not positively oriented")
    w("  vertices: unit, equilateral at the stated edge cosine, positively oriented: "
      + ("yes" if ok else "NO"))

    tight, coincide, offarc = [], [], []
    for i, j in itertools.permutations(range(3), 2):
        for vk in range(3):
            v = tris[i][vk]
            gs = []
            for ek in range(3):
                a_i, b_i = edge(tris[j], ek)
                a, b = tris[j][a_i], tris[j][b_i]
                n = cross(a, b)
                tag = f"T{i}.v{vk} vs T{j}.(v{a_i},v{b_i})"
                g = F.sign(dot(n, v), tag)
                gs.append(g)
                if g != 0:
                    continue
                at_a = all(F.is_zero(v[t] - a[t], tag) for t in range(3))
                at_b = all(F.is_zero(v[t] - b[t], tag) for t in range(3))
                if at_a or at_b:
                    coincide.append((tag, f"= T{j}.v{a_i if at_a else b_i}"))
                    continue
                s1 = F.sign(dot(cross(a, v), n), tag)
                s2 = F.sign(dot(cross(v, b), n), tag)
                if s1 > 0 and s2 > 0:
                    tight.append(tag)
                else:
                    offarc.append(tag)
            if all(g > 0 for g in gs):
                ok = False
                w(f"  OVERLAP: T{i}.v{vk} in the open interior of T{j}")
    w(f"  vertex-edge pairs examined: {6 * 9}")
    w(f"  vertex in the interior of an edge arc ({len(tight)}):")
    for t in tight:
        w(f"    {t}")
    w(f"  vertex equal to an endpoint of the edge ({len(coincide)}):")
    for t, e in coincide:
        w(f"    {t}  ({t.split(' vs ')[0]} {e})")
    w(f"  on the great circle of the edge but off the arc, not binding ({len(offarc)}):")
    for t in offarc:
        w(f"    {t}")

    coplanar, crossings = [], []
    for i, j in itertools.combinations(range(3), 2):
        for e1 in range(3):
            for e2 in range(3):
                a1, b1 = (tris[i][x] for x in edge(tris[i], e1))
                a2, b2 = (tris[j][x] for x in edge(tris[j], e2))
                n1, n2 = cross(a1, b1), cross(a2, b2)
                m = cross(n1, n2)
                tag = f"T{i}.e{e1} / T{j}.e{e2}"
                if all(F.is_zero(m[t], tag) for t in range(3)):
                    coplanar.append(tag)
                    continue
                for sgn in (1, -1):
                    p = [sgn * x for x in m]
                    inside = (F.sign(dot(cross(a1, p), n1)) > 0 and F.sign(dot(cross(p, b1), n1)) > 0
                              and F.sign(dot(cross(a2, p), n2)) > 0 and F.sign(dot(cross(p, b2), n2)) > 0)
                    if inside:
                        crossings.append(tag)
    w(f"  edge-edge pairs examined: 27; on a common great circle: {len(coplanar)} {coplanar}")
    w(f"  edge-edge crossings at points interior to both arcs: {len(crossings)} {crossings}")
    if crossings:
        ok = False
    if F.unresolved:
        ok = False
        w(f"  UNRESOLVED numerical zeros (not certified exactly): {F.unresolved}")
    w(f"  smallest nonzero |quantity| seen: {mpmath.nstr(F.min_nonzero, 5)}")
    return ok, tight, coincide, offarc, coplanar, out


def saddle1():
    c, S, SA, Z = sp.symbols("c S SA Z")
    quartic = 4 * c**4 - 8 * c**3 + 4 * c**2 + 2 * c - 1
    croot = [r for r in sp.Poly(quartic, c).real_roots() if -0.5 < r.evalf(30) < 0]
    assert len(croot) == 1
    cv = mpmath.mpf(str(sp.N(croot[0], 90)))
    ca = c / (1 - c)
    vals = {c: cv}
    vals[S] = mpmath.sqrt(1 - cv**2)
    cav = cv / (1 - cv)
    vals[SA] = mpmath.sqrt(1 - cav**2)
    vals[Z] = mpmath.sqrt((1 - cav) / 2)
    vals = {k: sp.Float(str(v), 80) for k, v in vals.items()}
    rel = [quartic, S**2 - (1 - c**2), (1 - c)**2 * SA**2 - (1 - 2 * c), 2 * (1 - c) * Z**2 - (1 - 2 * c)]
    F = Field("Saddle 1 (C_s pass), n3Saddle1Packing", [Z, SA, S, c], vals, rel)
    X = ca * c / (2 * c**2 - 1)
    Y = ca * S / (2 * c**2 - 1)
    T0 = [[0, 0, 1], [SA * c, -SA * S, ca], [SA, 0, ca]]
    T1 = [[0, 0, 1], [SA, 0, ca], [SA * c, SA * S, ca]]
    T2 = [[c, -S, 0], [X, Y, Z], [X, Y, -Z]]
    return F, [T0, T1, T2], ca, float(sp.N(sp.acos(croot[0]) * 180 / sp.pi, 15))


def saddle2():
    r3, r33, z = sp.symbols("r3 r33 z")
    vals = {r3: sp.sqrt(3).evalf(80), r33: sp.sqrt(33).evalf(80),
            z: sp.sqrt((15 + sp.sqrt(33)) / 32).evalf(80)}
    rel = [r3**2 - 3, r33**2 - 33, 32 * z**2 - (15 + r33)]
    F = Field("Saddle 2 (C_3h turbine), n3Saddle2Packing", [z, r33, r3], vals, rel)
    rho = (r33 - 1) / 8
    T2 = [[1, 0, 0], [-rho / 2, -rho * r3 / 2, z], [-rho / 2, -rho * r3 / 2, -z]]
    T0 = [[-sp.Rational(1, 2), r3 / 2, 0], [rho, 0, z], [rho, 0, -z]]
    T1 = [[-sp.Rational(1, 2), -r3 / 2, 0], [-rho / 2, rho * r3 / 2, z], [-rho / 2, rho * r3 / 2, -z]]
    ca = (1 - r33) / 16
    cae = (1 - sp.sqrt(33)) / 16
    return F, [T0, T1, T2], ca, float(sp.N(sp.acos(cae / (1 + cae)) * 180 / sp.pi, 15))


def main():
    allok = True
    # Saddle 1
    F, tris, ca, th = saddle1()
    ok, tight, coin, off, cop, out = sweep(F, tris, ca)
    print("\n".join(out))
    print(f"  theta = {th:.8f} deg")
    lean1 = {"T1.v2 vs T2.(v1,v2)", "T2.v1 vs T1.(v2,v0)", "T2.v0 vs T0.(v0,v1)"}  # eastV, northE, apex
    # NP and south: T1.v0 = T0.v0 and T1.v1 = T0.v2, i.e. T0 and T1 share the edge on the 0-meridian.
    shared = {("T1.v0", "T0.v0"), ("T1.v1", "T0.v2")}
    coin_pairs = set()
    for t, e in coin:
        a = t.split(" vs ")[0]
        b = e.split("= ")[1]
        coin_pairs.add(tuple(sorted((a, b))))
    exp_pairs = {tuple(sorted(p)) for p in shared}
    good1 = set(tight) == lean1 and coin_pairs == exp_pairs
    print(f"  interior incidences = Lean apex, eastV, northE: {set(tight) == lean1}")
    print(f"  coincident vertices = the shared T0/T1 edge (Lean NP, south): {coin_pairs == exp_pairs}"
          f"  {sorted(coin_pairs)}")
    allok &= ok and good1
    print()
    # Saddle 2
    F, tris, ca, th = saddle2()
    ok, tight, coin, off, cop, out = sweep(F, tris, ca)
    print("\n".join(out))
    print(f"  theta = {th:.8f} deg")
    lean2 = {"T2.v0 vs T0.(v1,v2)", "T0.v0 vs T1.(v1,v2)", "T1.v0 vs T2.(v1,v2)"}
    good2 = set(tight) == lean2 and not coin
    print(f"  interior incidences = Lean contacts k = 0, 1, 2: {set(tight) == lean2}; "
          f"coincident vertices: {len(coin)}")
    allok &= ok and good2
    print()
    print("CONTACT COMPLETENESS: " + ("PASS" if allok else "FAIL"))
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
