# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
n5_exact_verify.py - exact verification that 5 congruent equilateral spherical
triangles with interior angle arccos(-1/7) pack the unit sphere without
overlapping (the C3h / K_{2,3} configuration of docs/n5.md).

All vertex coordinates lie in Q(sqrt3).  Every sign is decided exactly: an
element a + b*sqrt3 (a, b rational) is reduced to canonical form and its sign
determined by comparing a^2 with 3 b^2 in Q.  No floating point is used for
(1)-(3).  The script then re-checks everything with python-flint arb balls at
100 digits (if flint is importable).

Interior-disjointness argument: each triangle has circumradius 60 deg < 90 deg,
so it lies in an open hemisphere and is the intersection of that hemisphere
with three half-spaces through the origin (a convex spherical polygon).  If a
plane through the origin with normal n has n.v >= 0 at every vertex of T1 and
n.v <= 0 at every vertex of T2, then by convexity T1 lies in {n.x >= 0} and
T2 in {n.x <= 0}, so their interiors are disjoint.
"""
import itertools, sys
from fractions import Fraction as Q
import sympy as sp

S3 = sp.sqrt(3)


def canon(e):
    """Return (a, b) rationals with e == a + b*sqrt3, exactly."""
    e = sp.expand(sp.radsimp(sp.nsimplify(e) if False else e))
    p = sp.Poly(e, S3)          # polynomial in sqrt3; reduce sqrt3^2 = 3
    a = b = sp.Integer(0)
    for (k,), c in p.terms():
        c = sp.Rational(c)
        if k % 2 == 0: a += c * 3 ** (k // 2)
        else: b += c * 3 ** (k // 2)
    assert sp.simplify(e - (a + b * S3)) == 0
    return a, b


def sign(e):
    a, b = canon(e)
    if a == 0 and b == 0: return 0
    if a >= 0 and b >= 0: return 1
    if a <= 0 and b <= 0: return -1
    # opposite signs: compare a^2 and 3b^2
    if a > 0: return 1 if a * a > 3 * b * b else -1
    return 1 if 3 * b * b > a * a else -1


def V(x, y, z): return sp.Matrix([x, y, z])
def dot(u, v): return sp.expand((u.T * v)[0])
def cross(u, v): return u.cross(v).applyfunc(sp.expand)


def Rz(k):  # rotation by 120k deg about z, exact
    c, s = [(1, 0), (-sp.Rational(1, 2), S3 / 2), (-sp.Rational(1, 2), -S3 / 2)][k % 3]
    return sp.Matrix([[c, -s, 0], [s, c, 0], [0, 0, 1]])

# --- configuration ---------------------------------------------------------
h = sp.Rational(1, 2)
north = [V(S3 / 2 * c, S3 / 2 * s, h) for c, s in [(S3 / 2, h), (-S3 / 2, h), (0, -1)]]  # colat 60, az 30,150,270
south = [V(v[0], v[1], -v[2]) for v in north]
E0 = [V(h, S3 / 2, 0), V(h, -S3 / 4, sp.Rational(3, 4)), V(h, -S3 / 4, -sp.Rational(3, 4))]  # centred at +x
T = {"N": north, "S": south}
for k in range(3):
    T[f"E{k}"] = [(Rz(k) * v).applyfunc(sp.expand) for v in E0]

centres = {"N": V(0, 0, 1), "S": V(0, 0, -1)}
for k in range(3): centres[f"E{k}"] = (Rz(k) * V(1, 0, 0)).applyfunc(sp.expand)

ok = True
def check(cond, msg):
    global ok
    print(("PASS " if cond else "FAIL ") + msg); ok &= bool(cond)

print("Vertices (exact):")
for n, vs in T.items():
    print(" ", n, [list(v) for v in vs])

# --- (1) equilateral, angle arccos(-1/7), circumradius 60 ------------------
print("\n(1) shape")
for n, vs in T.items():
    for v in vs: check(sign(dot(v, v) - 1) == 0, f"{n}: |v| = 1 for {list(v)}")
    sides = [dot(vs[i], vs[(i + 1) % 3]) for i in range(3)]
    check(all(sign(s + sp.Rational(1, 8)) == 0 for s in sides), f"{n}: cos(side) = -1/8 for all 3 sides")
    for i in range(3):
        A, B, C = vs[i], vs[(i + 1) % 3], vs[(i + 2) % 3]
        tb = B - dot(A, B) * A; tc = C - dot(A, C) * A
        num, nb, nc = dot(tb, tc), dot(tb, tb), dot(tc, tc)
        # cos angle = num / sqrt(nb nc) = -1/7  <=>  num < 0 and 49 num^2 = nb nc
        check(sign(num) < 0 and sign(49 * num ** 2 - nb * nc) == 0, f"{n}: cos(angle at vertex {i}) = -1/7")
    c = centres[n]
    check(all(sign(dot(c, v) - h) == 0 for v in vs), f"{n}: circumradius 60 deg (c.v = 1/2), so in an open hemisphere")
    det = sp.Matrix.hstack(*vs).det()
    check(sign(det) != 0, f"{n}: vertices not coplanar with origin (non-degenerate)")

# --- (2) separating planes ---------------------------------------------------
def candidates(a, b):
    yield (centres[a] - centres[b]).applyfunc(sp.expand)   # perpendicular bisector of the centres
    for X in (T[a], T[b]):
        for i in range(3): yield cross(X[i], X[(i + 1) % 3])
    for u in T[a]:
        for v in T[b]:
            for w in T[a] + T[b]:
                if w is not u and w is not v: pass
            yield cross(u, v)
    for u, v in itertools.combinations(T[a] + T[b], 2): yield cross(u, v)

print("\n(2)-(3) separating great circles")
planes = {}
for a, b in itertools.combinations(T, 2):
    found = None
    for n in candidates(a, b):
        if all(sign(x) == 0 for x in n): continue
        sa = [sign(dot(n, v)) for v in T[a]]; sb = [sign(dot(n, v)) for v in T[b]]
        for s in (1, -1):
            if all(x * s >= 0 for x in sa) and all(x * s <= 0 for x in sb):
                nn = n * s
                zeros = (sum(x == 0 for x in sa), sum(x == 0 for x in sb))
                key = (-(zeros[0] + zeros[1]),)  # prefer planes showing contact
                if found is None or key < found[0]: found = (key, nn, zeros)
    check(found is not None, f"pair {a}-{b}: separating plane exists")
    if found:
        _, nn, (za, zb) = found
        planes[(a, b)] = nn
        if za >= 2 and zb >= 2: rel = "TOUCH along a shared edge segment (2 vertices of each on the plane)"
        elif za + zb >= 1: rel = f"touch at vertex/edge ({za}+{zb} vertices on plane)"
        else: rel = "strictly separated"
        strict = None
        if za + zb > 0:      # also look for a strictly separating plane (all signs nonzero)
            cl = [c for c in candidates(a, b) if not all(sign(x) == 0 for x in c)]
            for c in cl + [(c1 + c2).applyfunc(sp.expand) for c1, c2 in itertools.combinations(cl, 2)] + [(c1 + e * c2).applyfunc(sp.expand) for e in (sp.Rational(1, 10), -sp.Rational(1, 10)) for c1 in cl[:1] for c2 in cl[1:]] + [(c1 + e * V(0, 0, 1)).applyfunc(sp.expand) for e in (sp.Rational(1, 10), -sp.Rational(1, 10)) for c1 in cl[:1]] + [(c1 + e * cross(V(0, 0, 1), c1)).applyfunc(sp.expand) for e in (sp.Rational(1, 10), -sp.Rational(1, 10)) for c1 in cl[:1]]:
                sa = [sign(dot(c, v)) for v in T[a]]; sb = [sign(dot(c, v)) for v in T[b]]
                for s_ in (1, -1):
                    if all(x * s_ > 0 for x in sa) and all(x * s_ < 0 for x in sb): strict = c * s_; break
                if strict is not None: break
        if strict is not None:
            print(f"   strict n = {list(strict)};  {a}: {[sign(dot(strict, v)) for v in T[a]]}  {b}: {[sign(dot(strict, v)) for v in T[b]]}  -> strictly separated")
            planes[(a, b, 'strict')] = strict
        print(f"   n = {list(nn)};  {a}: {[sign(dot(nn, v)) for v in T[a]]}  {b}: {[sign(dot(nn, v)) for v in T[b]]}  -> {rel}")

# Contact check independent of the chosen plane: do the triangles share a point?
print("\n(3) contacts (exact): shared boundary points between pairs")
def on_segment(p, A, B):
    # p on great-circle arc AB (arc < 180): p in plane(A,B), and p.cross with A,B oriented
    n = cross(A, B)
    return sign(dot(n, p)) == 0 and all(sign(x) >= 0 for x in [dot(cross(A, p), n), dot(cross(p, B), n)])
contacts = {}
for a, b in itertools.combinations(T, 2):
    pts = []
    for X, Y in ((T[a], T[b]), (T[b], T[a])):
        for p in X:
            for i in range(3):
                if on_segment(p, Y[i], Y[(i + 1) % 3]): pts.append(list(p))
    contacts[(a, b)] = pts
    print(f"   {a}-{b}: {len(pts)} vertex-on-edge incidences" + (" (contact)" if pts else " (no contact)"))
nc = sum(1 for v in contacts.values() if v)
check(nc == 6, f"exactly 6 touching pairs (K_2,3: N,S each touch E0,E1,E2), found {nc}")
check(all(not contacts[p] and (p[0], p[1], 'strict') in planes for p in [("N", "S"), ("E0", "E1"), ("E0", "E2"), ("E1", "E2")]),
      "N-S and E-E pairs strictly separated (exact strictly separating plane exhibited)")

# --- arb double-check ---------------------------------------------------------
print("\narb (100 digits) double-check")
try:
    from flint import arb, ctx
    ctx.dps = 100
    def A(e): return arb(str(sp.N(e, 130)))   # 130-digit decimal; balls absorb the 1e-130 rounding
    def asg(e):
        x = A(e) if not isinstance(e, arb) else e
        if x > 0: return 1
        if x < 0: return -1
        return 0  # contains 0 at 100 digits; exact check above says it is exactly 0
    agree = True
    for n, vs in T.items():
        for i in range(3):
            P, Bv, C = vs[i], vs[(i + 1) % 3], vs[(i + 2) % 3]
            tb = Bv - dot(P, Bv) * P; tc = C - dot(P, C) * P
            c = A(dot(tb, tc)) / (A(dot(tb, tb)) * A(dot(tc, tc))).sqrt()
            agree &= abs(c + arb(1) / 7) < arb(10) ** -95
    for key, nn in planes.items():
        a, b = key[0], key[1]
        for v in T[a]: agree &= asg(dot(nn, v)) >= 0
        for v in T[b]: agree &= asg(dot(nn, v)) <= 0
    check(agree, "arb 100-digit: angles = -1/7 within 1e-95, all plane signs consistent")
    th = (arb(-1) / 7).acos() * 180 / arb.pi()
    print("   arccos(-1/7) in degrees =", th.str(40))
except ImportError as e:
    print("   flint not available:", e); ok = False

print("\nOVERALL:", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
