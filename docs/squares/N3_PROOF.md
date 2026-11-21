# N=3 congruent spherical squares — optimality (proved, global)

> **Status in this repository.** The $N=3$ bound and uniqueness for congruent
> spherical squares are Lean theorems in `lean/SphereTriangles/SquaresN3.lean`
> (`n3_squares_bound`, `n3_squares_attained`, `n3_squares_equality_centres`,
> and the spin constraint in `SquaresN3Spin.lean`), with only the standard
> axioms. This note is a development source for `manuscripts/squares.md`.
> Scripts and certificates live under `programs/squares/` and `results/squares/`.

**Optimum:** R* = arccos(1/√7) = arctan(√6) ≈ 67.7923457014035°, side = 2·arcsin(√(3/7)) ≈ 81.7867893°,
inradius exactly 60°, interior angle ≈ 138.5904°, density = 3·area/(4π) ≈ 0.8098396315.

**Configuration:** the radial projection of the three lateral faces of the inscribed right triangular prism
whose lateral faces are Euclidean squares (vertices (√(4/7)·cos(60°+120°k), √(4/7)·sin(60°+120°k), ±√(3/7))).
Centers on a great circle at 120°, spin 45° (edges along meridians). Each pair shares a **full edge**
(the earlier "vertex–vertex contact / vertex to North Pole" description was inaccurate).

**Proof.** (1) A regular spherical square of circumradius R contains the open cap of radius r, tan r = tan R/√2.
(2) Disjoint interiors ⇒ disjoint caps ⇒ pairwise center distance ≥ 2r. (3) |c₁+c₂+c₃|² ≥ 0 ⇒ some cᵢ·cⱼ ≥ −1/2,
i.e. some distance ≤ 120° ⇒ r ≤ 60° ⇒ tan R ≤ √6. (4) Equality forces centers equilateral on a great circle, caps
pairwise tangent at arc midpoints, which must be edge midpoints of both squares with a common edge great circle;
this fixes all spins ⇒ the prism configuration, unique up to isometry.

Verification: `python3 programs/squares/n3_proof.py` → `results/squares/n3_certificate.json` (50-digit mpmath identities, area check
3·square + 2·cap triangle = 4π, programs/squares/sq.py SAT depth 5e-16 at R* and >0 at R*+1e-9, 20k random configs at R*+1e-6 all overlap).
A local KKT certificate / far B&B is unnecessary since the bound is global; same inscribed-cap+Tammes trick
works whenever the inscribed caps of the candidate realise the Tammes optimum (N=3,4,6,12 Tammes-tight cases).
