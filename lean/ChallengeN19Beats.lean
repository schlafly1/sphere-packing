/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Real.Basic
public meta import Mathlib.Data.Real.Basic
public import Mathlib.Data.Real.Sqrt
public meta import Mathlib.Data.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public meta import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public meta import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Nineteen equilateral triangles: a packing better than the icosahedron minus a face

This is the light Comparator statement file for `n19opt_beats_ico` alone (see `comparator_n19_beats.json`).
The full collar theorems are in `ChallengeN19.lean`.

The theorem is proved in the library `N19Opt` (standard axioms only; no `native_decide`).
The decimal `θ ≈ 72.0289377397°` is a numerical conversion of the Lean angle
`arccos(cFeas/(1+cFeas))`, not a Lean decimal theorem. The definitions below are those of
`N19Opt` and `SphereTriangles.Basic` (same names, namespaces, and bodies).
-/

@[expose] public section

namespace SphereTriangles

/-- A point in Euclidean 3-space ℝ³. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Standard Euclidean dot product on ℝ³. -/
def dot (u v : Vec3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard 3D cross product u × v. -/
def cross (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0]

/-- Scalar triple product det(u, v, w) = ⟨u × v, w⟩. -/
def det3 (u v w : Vec3) : ℝ :=
  dot (cross u v) w

/-- The unit 2-sphere S² ⊂ ℝ³. -/
def UnitSphere : Set Vec3 :=
  {x : Vec3 | dot x x = 1}

/-- A spherical triangle on S² represented by an ordered triple of positively oriented
    unit vertices (v₀, v₁, v₂) lying in an open hemisphere (det(v₀, v₁, v₂) > 0). -/
structure SphericalTriangle where
  v : Fin 3 → Vec3
  unit_vertices : ∀ k : Fin 3, dot (v k) (v k) = 1
  pos_oriented : det3 (v 0) (v 1) (v 2) > 0

namespace SphericalTriangle

/-- The three unnormalized inward-pointing edge normals n_k = v_{k+1} × v_{k+2}. -/
def edgeNormal (T : SphericalTriangle) (k : Fin 3) : Vec3 :=
  Fin.cases (cross (T.v 1) (T.v 2))
    (Fin.cases (cross (T.v 2) (T.v 0)) (fun _ => cross (T.v 0) (T.v 1))) k

/-- The open interior int(T) ⊂ S² is the intersection of S² with the three open
    linear half-spaces ⟨n_k, x⟩ > 0. -/
def openInterior (T : SphericalTriangle) : Set Vec3 :=
  {x ∈ UnitSphere | ∀ k : Fin 3, dot (T.edgeNormal k) x > 0}

/-- A spherical triangle is equilateral with edge cosine `cos_a = cos(a)` if every pair
    of distinct vertices has inner product `cos_a`. By the spherical law of cosines,
    an interior vertex angle `θ ∈ (π/3, 2π/3)` corresponds to `cos_a = cos θ / (1 - cos θ)`. -/
def IsEquilateralWithEdgeCos (T : SphericalTriangle) (cos_a : ℝ) : Prop :=
  dot (T.v 0) (T.v 1) = cos_a ∧
  dot (T.v 1) (T.v 2) = cos_a ∧
  dot (T.v 2) (T.v 0) = cos_a

end SphericalTriangle

/-- Two spherical triangles have disjoint open interiors on S². -/
def DisjointInteriors (T₁ T₂ : SphericalTriangle) : Prop :=
  Disjoint T₁.openInterior T₂.openInterior

namespace N19Opt

open Real
open SphericalTriangle

noncomputable section

/-- Edge cosine of the explicit packing of `Feasible.lean`. -/
def cFeas : ℝ := 116786553478667440805644624741411372747268971643207001691362126000000000000000000000 / 261731092781706387695154940854749776173997647751628054318391231447083630670567637921

/-- **The explicit N = 19 packing beats the icosahedron minus a face.** Nineteen congruent
  equilateral spherical triangles with pairwise disjoint interiors, edge cosine `cFeas < 1/√5`,
  and vertex angle above `72°`. -/
theorem n19opt_beats_ico :
    (∃ T : Fin 19 → SphericalTriangle,
      (∀ i, (T i).IsEquilateralWithEdgeCos cFeas) ∧ ∀ i j, i ≠ j → DisjointInteriors (T i) (T j)) ∧
    cFeas < 1 / Real.sqrt 5 ∧ 2 * π / 5 < Real.arccos (cFeas / (1 + cFeas)) := by
  sorry

end

end N19Opt
end SphereTriangles
