# Interval certificate: the best known N=19 triangle packing is a strict local maximum of theta (24 Nov 2026, PST)

Directory: `programs/n19_local/cert`. Rerun: `./run_cert.sh` (about 3 s; `--prep` also regenerates `data.json`).
Interval library: python-flint 0.9.0 (Arb ball arithmetic, 450-bit precision); set `PY` to a Python that has it. Verdict printed at the end of `verify.log`: **ALL CHECKS PASSED**.

## Statement
Let x* be Schlafly's N=19 packing (repo `programs/n19_triangles/user_polished.json`, polished). There are a packing x*
of 19 congruent equilateral spherical triangles with
theta* in [72.028937739719986429691236619794503184232084119573743784460704884520015786796043 +/- 2.3e-79] deg
(edge cosine in [0.446208175870307603670712921105026177805402933373440597485775522096351867984728 +/- 4.8e-81],
cos theta* in [0.308536615485378404255639798128840546844802784903714593584709570608145210090408 +/- 3.0e-81], see `cert_result.json`),
and a neighborhood N of x* such that every packing of 19 congruent equilateral triangles in N that is not a rotation
of x* has theta < theta*. ("Packing" = pairwise disjoint interiors = for each pair a nonzero n with n.v >= 0 at the
vertices of one triangle and n.w <= 0 at the other, the repo convention.)

## Model and coordinates (exact)
- Reference triangle with vertices e_k + u(1,1,1) (k = 0,1,2). Its edge cosine is c(u) = (3u^2+2u)/(3u^2+2u+1),
  which increases with u, so maximizing theta means minimizing u. Rational vertices, no square roots.
- Triangle i: X_ik = Cnum(w_i) Q_i (e_k + u(1,1,1)). Here Q_i is the exact rational rotation of an integer quaternion
  (entries about 1e15, in `data.json`), and Cnum(w) = (1-|w|^2)I + 2ww^T + 2[w]x, which is (1+|w|^2) times the
  Cayley rotation.
- Gauge: w_0 = 0. Every configuration near x* is rotated into this slice by undoing triangle 0's rotation.
- All constraints are homogeneous in the vertex vectors, so the positive scale factors do not affect any sign.
  Everything is a polynomial; first and second derivatives come from exact jets evaluated in ball arithmetic.
- Variables: u, w_1..w_18, and eta in R^6 (the lifted separating normals n = n0 + eta1 u1 + eta2 u2 of the three
  shared-edge pairs). That is 61 variables.
- Active constraints h >= 0, 60 in all:
  - 45 vertex-on-edge constraints s*det(p,q,v);
  - 12 lifted constraints n.v at the four vertices of the three shared edges;
  - 3 vertex-to-vertex constraints, one of the two end planes of the separating pencil. This choice gives 2^3 = 8
    branches.

## What is computed rigorously (verify.py)
(a) **Exact KKT point.** The KKT system for branch (0,0,0) is grad u = sum lambda_k grad h_k (61 equations) and
    h_k = 0 (60 equations). It has 121 unknowns (x and lambda).
    - Krawczyk test on a box of radius 1e-60 around the Newton point: ||I - Y J(X)||_inf <= 3.0e-56, and
      K(X) is inside int X.
    - Hence the box contains exactly one exact solution (x*, lambda*), and the KKT Jacobian is nonsingular on the box.
    - Negative control: shifting one coordinate of the center by 1e-58 makes the test fail.
    - theta* enclosure: see above. It agrees with the earlier, independent 100-digit polish in another
      parametrization (polish_mp.py) to all 70 digits compared.

(b) **Modeling step.** Let U be the box |u - u*| <= 2e-4, |w_i - w_i*|_inf <= 2e-4. Everything below is checked on U
    with balls:
  - (b1) Vertex-on-edge constraints are necessary on U. For each of the 45, the vertex is strictly inside the other
    two edge half-spaces of the other triangle (90 strict inequalities). So if h < 0, the vertex is a strictly
    positive combination of the other triangle's vertices. For a separating n this forces n.v = 0, then n is
    orthogonal to all three vertices, so n = 0, a contradiction. This also covers the edge-edge overlap pairs, which
    have two such constraints.
  - (b2) The vertex-to-vertex disjunction is necessary on U (crossing-segment lemma). For each of the three pairs:
    - the far endpoint b1 of B's pencil edge is strictly on the non-A side of A's pencil edge line;
    - the far endpoint a1 of A's pencil edge is strictly on the non-B side of B's line;
    - all four points lie in the open hemisphere around the contact.
    In the gnomonic chart, great circles become lines and the signs of det and n.x are preserved. If both options
    were negative, the two edge segments would cross at an interior point of both. Any weak separating line must
    vanish there, hence on all four endpoints, which contradicts the strict sides. So disjointness implies
    option 0 >= 0 or option 1 >= 0, which puts the packing in the union of the 8 branch sets.
  - (b3) All 135 non-active pairs are strictly separated on U by fixed rational normals (all 6 vertex signs strict;
    smallest lower bound of an unnormalized margin 0.0048).
  - (b4) Coincidences:
    - For each vertex-to-vertex pair, both vertices lie on the circle of a third triangle's edge (by two
      vertex-on-edge equations) and on the option plane (by that equation). That circle is transversal to both option
      planes on U, and the two vertices have positive dot product. So on the zero set of either branch's equations
      the two vertices coincide and both options vanish.
    - For each shared edge, one pair of endpoints coincides by the same third-circle lemma at x*. The other pair
      coincides because both points lie on the n* circle at the same edge length from the common vertex, and
      cos(A1,B1) = 1 +/- 1e-12 > cos(2*edge) = -0.60.
  - (b5) x* is a packing. All 36 active pairs have explicit separating planes (an edge plane, or n* for the shared
    edges). The touching vertices lie on the plane by the exact equations, and the remaining vertices are strictly on
    the correct sides. With (b3), all 171 pairs are certified.

(c) **Multipliers and LICQ, all 8 branches.**
  - For each branch, the 61x60 system G_b^T lambda = grad u is consistent (see A2 below). It is solved with Arb on 60
    of its equations; the solve succeeding certifies that the 60 gradients are independent (LICQ).
  - All 60 multipliers are > 0 in every branch (smallest >= 0.0010779 in this scaling), so complementarity is strict.
    Branch 0 agrees with the Krawczyk enclosure.

(d) **Second order, all 8 branches.**
  - The critical cone is null(G_b). It is 1-dimensional and the same for all branches (checked), with d_u = 0.
  - sum_k lambda_k d^T Hess(h_k) d / |d|^2 lies in [-0.0277340407580 +/- 5e-14] < 0. With L = u - sum lambda h this is
    d^T Hess(L) d > 0, the second-order condition for the strict minimum of u.
  - The value is the same in every branch, as it must be. It equals the second derivative of u along the common
    contact curve.

## What rests on argument rather than computation
- A1. The elementary lemmas in (b1), (b2), (b4): positive-combination, segment crossing in the gnomonic chart,
  two distinct great circles meet in +-X, and equal arc length on a circle. Each is short; its numerical hypotheses
  are the interval checks above.
- A2. Consistency of the overdetermined multiplier systems for branches other than (0,0,0):
  - By (b4), on U the zero sets of the branch-0 and branch-b equations coincide.
  - By LICQ and the implicit function theorem, each zero set is a smooth curve in the gauge slice.
  - So null(G_0(x*)) = null(G_b(x*)) and the row spaces agree. grad u lies in that row space by (a).
  - The interval residual of the dropped equation contains 0 (|.| < 5e-115), consistent with this.
- A3. Shared edges, qualitative step. At x* the separating normal of each shared-edge pair is unique up to positive
  scale (the coincidences in (b4) force n to be orthogonal to both shared vertices). By compactness, every separating
  normal at a packing near x* is close to n*, so it can be scaled to n0 + eta1 u1 + eta2 u2 with eta near eta*. Hence,
  near x*, the packings lie in the projection of the union over the 8 branches of the lifted sets S_b. This step gives
  no explicit radius.
- A4. The optimization theorem. Second-order sufficient conditions for smooth inequality-constrained problems
  (Nocedal & Wright, *Numerical Optimization*, 2nd ed., Thm 12.6; no constraint qualification needed):
  - If (x*, lambda*) is a KKT point and w^T Hess L w > 0 for all nonzero w in the critical cone, then x* is a strict
    local minimizer.
  - Apply it to each of the 8 smooth problems: min u subject to h^b >= 0 in (u, w, eta).
  - Strict complementarity makes the critical cone null(G_b) = span(d).
  - A strict local min on each of finitely many closed sets containing x* is a strict local min on their union. With
    A3 and the gauge slice, this gives the statement. The "up to SO(3)" comes from the slice, and different eta for
    the same x do not matter.
  - The final neighborhood N is qualitative: it is the intersection of the Thm 12.6 neighborhoods, U, and the A3
    neighborhood. The checks on U are quantitative, but a radius for N is not computed.

Not in Lean. The float classification of contacts (prep.py) is only a hypothesis generator. Every property the proof
uses is re-checked in balls, so a missed contact would make (b3) fail and a wrong sign would make (b1) or (b5) fail.

## Files and run times
- `prep.py` (float: contact lists, integer quaternions, non-active normals) -> `data.json`, 1.3 s
- `model.py` (exact polynomial model, Arb jets)
- `newton.py` -> `xtilde.json` (Newton point, 130 digits; residual 2e-135 after 4 steps), 1.3 s
- `verify.py` -> `verify.log`, `cert_result.json`, 1.7 s (Krawczyk 0.4 s)
- `run_cert.sh` (all stages); `run_all.log`, 2.6 s wall total
