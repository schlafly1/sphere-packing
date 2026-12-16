/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Packings of n congruent equilateral spherical triangles, and congruence to an explicit vertex
array. Generalizes SphereTriangles.FiveTrianglePacking. Copied from the approved statement draft
/var/tmp/n6plan/scratch/N6Statement.lean (namespace N6Plan → N6, using the vendored
SphereTriangles.Basic definitions, which are identical to the draft's copies).
-/

import N6.SphereTriangles.Basic

namespace N6

open SphereTriangles

/-- A packing of n congruent equilateral spherical triangles with edge cosine cos_a
(generalizes FiveTrianglePacking). -/
structure TrianglePacking (n : ℕ) (cos_a : ℝ) where
  triangles : Fin n → SphericalTriangle
  equilateral : ∀ i, (triangles i).IsEquilateralWithEdgeCos cos_a
  pairwise_disjoint : ∀ i j, i ≠ j → DisjointInteriors (triangles i) (triangles j)

/-- P is carried onto the vertex array V by an isometry of ℝ³ fixing 0 (proper or not),
a relabeling of the triangles and a relabeling of each triangle's vertices
(CongruentPacking of SphereTriangles/Theorem.lean, with an explicit target array). -/
def CongruentToVerts {n : ℕ} {c : ℝ} (P : TrianglePacking n c) (V : Fin n → Fin 3 → Vec3) : Prop :=
  ∃ (R : Vec3 → Vec3) (_ : ∀ u w, dot (R u) (R w) = dot u w)
    (σ : Equiv.Perm (Fin n)) (τ : Fin n → Equiv.Perm (Fin 3)),
    ∀ i k, V (σ i) (τ i k) = R ((P.triangles i).v k)

/-- Edge cosine of the equilateral spherical triangle with interior angle θ. -/
noncomputable def edgeCosOfAngle (θ : ℝ) : ℝ := Real.cos θ / (1 - Real.cos θ)

end N6
