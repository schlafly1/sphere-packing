# N=19 triangles: is the icosahedron minus a face locally optimal?  (20 Nov 2026, PST)

Short answer: **no.** It is not locally optimal, and the gain is **first order**: there are packings at
distance O(t) from the icosahedron minus a face with theta = 72 deg + c*t + O(t^2), c > 0.

## Status of claims
| Claim | Status |
|---|---|
| Explicit family P(t), 0 < t <= 1/200, P(0) = icosahedron minus a face, every P(t) a packing of 19 congruent equilateral triangles with theta(t) > 72 deg, theta(t) = 72 deg + 0.33302 deg * t + O(t^2) | **Proved by exact arithmetic** (rationals and Q(sqrt 5)), `verify_exact.py`; *not yet in Lean* |
| Hence the icosahedron minus a face is not locally optimal, and the improvement is linear in the displacement | follows from the row above (exact computation, not Lean) |
| First-order improving directions form an open cone (LP strictly feasible: every contact opens at first order while theta grows) | numerical LP (`lp3.py`, `refine.py`, `global2.py`); the exact check above confirms one direction |
| Slerp path from the icosahedron minus a face to Schlafly's packing: largest feasible theta increases linearly, ~72 + 0.02876*s deg, s in [0,1] (slope same at s = 1e-4 and s = 1) | numerical (float SAT test, tolerance 1e-12); not certified |
| So Schlafly's packing is connected to the icosahedron by a continuous family of packings with theta > 72 | numerical for the whole path; proved (exactly) only for the initial segment P(t) |

## Tight-contact structure of the icosahedron minus a face (theta = 72 deg)
- 19 faces, 12 vertices.  Hole = face centered at -(1,1,1) in the standard frame (vertices cyclic permutations
  of (0, +-1, +-phi)); C3 axis (1,1,1); top triangle (on the axis) opposite the hole; six C3 orbits of three.
- Contacts: **27 edge contacts** (30 edges minus the 3 hole edges) and **54 vertex-only contacts**
  (5 non-adjacent pairs at each of 12 vertices = 60, minus 6 at the three hole vertices, which have 4 triangles
  and a 72 deg gap).  The other 90 pairs are strictly separated.
- First-order constraint at an edge contact (normal n of the edge plane, positive on i): n.(da_i - da_j) >= 0 at
  both shared vertices (the plane may move freely).  At a vertex-only contact the allowed separating planes form
  a 72-degree pencil through the vertex; to first order the constraint is "n.(dp_i - dp_j) >= 0 for one of the two
  end planes", and each end plane is the plane of an edge of i or j through the vertex (a disjunction).
- Counting: 27*2 = 54 edge inequalities vs 57 - 3 = 54 rotational degrees of freedom + 1 (theta).
- Caution: `n19geom.cones_disjoint` returns a *feasibility* margin, not the max margin; pairs containing an
  antipodal vertex pair (v, -v) show margin ~0 at the icosahedron although they are well separated.

## The perturbation (exact)
Standard frame, unnormalized vertices with |u|^2 = K = phi + 2.  p0 = (1, phi, 0) (first vertex of the top face),
a = (1,1,1) x p0, Sigma(x,y,z) = (z,x,y), G_i = exact icosahedral rotation (entries in {0, +-1/2, +-phi/2,
+-(phi-1)/2, +-1}) taking the top face to face i, Cnum(r)v = (1-|r|^2)v + 2(r.v)r + 2 r x v.

    v_{i,k}(t) = Cnum(t W_i) G_i Sigma^k Cnum(t a / 500) p0,      unit vertex = v / (sqrt K * (1+t^2|W_i|^2)(1+t^2|a|^2/500^2))

- Growth: Cnum(t a/500) turns p0 away from the axis, so the reference triangle {p, Sigma p, Sigma^2 p} grows;
  edge cosine c(t) = p.Sigma p / (K (1+t^2|a|^2/500^2)^2) < 1/sqrt 5 for t > 0; phi*den^2 - p.Sigma p has zero constant term and linear coefficient 0.041888... > 0, so c(t) = 1/sqrt5 - 0.01158 t + O(t^2).
- W_i: rational vectors (denominator 4096), C3-equivariant (W_{sigma i} = Sigma W_i), in `family_exact.json`.
- Separating normals: n0 + t*dn for the 81 contacts (n0 = cross product of two icosahedron vertices, dn rational),
  fixed rational normals for the 90 other pairs.
- Exact check (`verify_exact.py 1/200`): 1026 sign conditions; 756 are positive at t = 0, 270 vanish at t = 0
  with strictly positive linear coefficient (every contact opens at first order); positivity on (0, 1/200] by
  q0 - sum |q_k| T0^k > 0 with phi bracketed by rationals; exact polynomial identities for unit length and
  equilateral; orientation; edge cosine < 1/sqrt 5.  t = 1/200 fails (bound) at t = 1/100.
- theta(1/200) = 72.0016651 deg (approx); vertices move by about 0.8 deg at t = 1/200.

### Geometric description
Every triangle **twists about its own center in the same sense at nearly the same rate** (about 1 rad per unit t
for all 19, from 0.93 to 1.13), and most also drift toward the hole (the axis triangle only twists).
Schlafly's counterexample has the same pattern relative to the icosahedron: all 19 twist in the same sense by
0.050-0.063 rad (2.9-3.6 deg), drift 0-0.05 rad, mostly toward the hole, one ring of three drifting away
(`desc_user.py`).  A uniform twist alone is a first-order flex of the edge contacts (overlap is second order:
two triangles sharing an edge, both rotated by alpha about their centers, overlap by 2r(1 - cos alpha)); the
drift into the hole turns it into strict first-order room, which the growth uses.
Consistent with `rhomb.py` (one triangle next to the hole cannot move alone): the motion is collective.

## Lean plan (not started; box is busy as an N=5 worker, ~4 GB free)
Target theorem (new file, e.g. `lean/SphereTriangles/N19Local.lean`, local branch only):

    theorem ico19_not_locally_optimal : ∀ ε > 0, ∃ c < RP2.cIco, ∃ T : Fin 19 → SphericalTriangle,
      (∀ i, (T i).IsEquilateralWithEdgeCos c) ∧ (∀ i j, i ≠ j → DisjointInteriors (T i) (T j)) ∧
      ∀ i k, dist ((T i).v k) (icoFace i k) < ε

Route (reflective, no native_decide needed): polynomials in t over Z[phi] (integers after scaling t), computable
add/mul with an `eval` homomorphism into ℝ (phi = goldenRatio, phi^2 = phi + 1), vertices defined as evals;
identities (unit, equilateral) by `decide +kernel` on normalized coefficient lists; a checker
`posOn p T0 : Bool` with a soundness lemma (phi bracketed by rationals) for the 1026 sign conditions;
`disjoint_of_plane_separates` for disjointness; continuity of the rational vertex functions at t = 0 for the
epsilon statement.  Estimate: ~500 lines + generator, compile minutes.

## Files (/workspace/ico19_local)
model.py (standard frame), lp1.py / lp2.py (first-order LP in the n19geom frame), lp3.py, refine.py, global2.py
(C3 LP in the standard frame), mkdata.py -> family_exact.json, verify_exact.py (+ verify_exact_1_200.log),
describe.py, desc_user.py, slerp_small.py.  Python: /workspace/cad-venv/bin/python (scipy); verify_exact.py is
pure Python (python3).
