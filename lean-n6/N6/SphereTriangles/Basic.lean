/- Vendored from schlafly1/sphere-packing lean/SphereTriangles/Basic.lean at commit 7cac3e1
   (ported from Lean v4.35.0-rc2 with the module system to v4.36.0 without it: removed
   'module', 'public meta import' and '@[expose] public section'; 'public import' -> 'import';
   imports renamed SphereTriangles.* -> N6.SphereTriangles.*). Otherwise unchanged. -/
/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Basic definitions for congruent equilateral spherical triangles on the unit sphere S²
as intersections of three linear half-spaces in ℝ³, together with the separating-plane
lemmas for interior disjointness.
-/


import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse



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

@[simp] theorem edgeNormal_zero (T : SphericalTriangle) :
    T.edgeNormal 0 = cross (T.v 1) (T.v 2) := rfl

@[simp] theorem edgeNormal_one (T : SphericalTriangle) :
    T.edgeNormal 1 = cross (T.v 2) (T.v 0) := rfl

@[simp] theorem edgeNormal_two (T : SphericalTriangle) :
    T.edgeNormal 2 = cross (T.v 0) (T.v 1) := rfl

/-- The closed spherical triangle T ⊂ S² is the intersection of S² with the three
    closed linear half-spaces ⟨n_k, x⟩ ≥ 0. -/
def closedRegion (T : SphericalTriangle) : Set Vec3 :=
  {x ∈ UnitSphere | ∀ k : Fin 3, dot (T.edgeNormal k) x ≥ 0}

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

theorem DisjointInteriors.symm {T₁ T₂ : SphericalTriangle}
    (h : DisjointInteriors T₁ T₂) : DisjointInteriors T₂ T₁ :=
  Disjoint.symm h

/-- **3D Cramer / Dual-Basis Identity**:
    For any vectors `v₀, v₁, v₂, n, x ∈ ℝ³`, expanding `x` in the basis `(v₀, v₁, v₂)` via
    the dual cross-product basis `(v₁ × v₂, v₂ × v₀, v₀ × v₁)` yields the polynomial identity
    `det3 v₀ v₁ v₂ * ⟨n, x⟩ = ⟨v₁ × v₂, x⟩ ⟨n, v₀⟩ + ⟨v₂ × v₀, x⟩ ⟨n, v₁⟩ + ⟨v₀ × v₁, x⟩ ⟨n, v₂⟩`. -/
theorem cramer3_identity (v₀ v₁ v₂ n x : Vec3) :
    det3 v₀ v₁ v₂ * dot n x =
      dot (cross v₁ v₂) x * dot n v₀ +
      dot (cross v₂ v₀) x * dot n v₁ +
      dot (cross v₀ v₁) x * dot n v₂ := by
  unfold det3 dot cross
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

/-- If `⟨n, T.v j⟩ ≤ 0` for all three vertices of `T`, then `⟨n, x⟩ ≤ 0` for every `x ∈ int(T)`. -/
theorem dot_nonpos_of_mem_openInterior
    (T : SphericalTriangle) (n : Vec3)
    (hsep : ∀ j : Fin 3, dot n (T.v j) ≤ 0)
    {x : Vec3} (hx : x ∈ T.openInterior) :
    dot n x ≤ 0 := by
  have hdet : det3 (T.v 0) (T.v 1) (T.v 2) > 0 := T.pos_oriented
  have ht₀ : dot (T.edgeNormal 0) x > 0 := hx.2 0
  have ht₁ : dot (T.edgeNormal 1) x > 0 := hx.2 1
  have ht₂ : dot (T.edgeNormal 2) x > 0 := hx.2 2
  have hs₀ : dot n (T.v 0) ≤ 0 := hsep 0
  have hs₁ : dot n (T.v 1) ≤ 0 := hsep 1
  have hs₂ : dot n (T.v 2) ≤ 0 := hsep 2
  have hid := cramer3_identity (T.v 0) (T.v 1) (T.v 2) n x
  have h0 : dot (cross (T.v 1) (T.v 2)) x * dot n (T.v 0) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht₀) hs₀
  have h1 : dot (cross (T.v 2) (T.v 0)) x * dot n (T.v 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht₁) hs₁
  have h2 : dot (cross (T.v 0) (T.v 1)) x * dot n (T.v 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht₂) hs₂
  have hprod : det3 (T.v 0) (T.v 1) (T.v 2) * dot n x ≤ 0 := by linarith
  by_contra hpos
  push_neg at hpos
  have : det3 (T.v 0) (T.v 1) (T.v 2) * dot n x > 0 := mul_pos hdet hpos
  linarith

/-- If `⟨n, T.v i⟩ > 0` for all three vertices of `T`, then `⟨n, x⟩ > 0` for every `x ∈ int(T)`. -/
theorem dot_pos_of_mem_openInterior
    (T : SphericalTriangle) (n : Vec3)
    (hpos : ∀ i : Fin 3, dot n (T.v i) > 0)
    {x : Vec3} (hx : x ∈ T.openInterior) :
    dot n x > 0 := by
  have hdet : det3 (T.v 0) (T.v 1) (T.v 2) > 0 := T.pos_oriented
  have ht₀ : dot (T.edgeNormal 0) x > 0 := hx.2 0
  have ht₁ : dot (T.edgeNormal 1) x > 0 := hx.2 1
  have ht₂ : dot (T.edgeNormal 2) x > 0 := hx.2 2
  have hs₀ : dot n (T.v 0) > 0 := hpos 0
  have hs₁ : dot n (T.v 1) > 0 := hpos 1
  have hs₂ : dot n (T.v 2) > 0 := hpos 2
  have hid := cramer3_identity (T.v 0) (T.v 1) (T.v 2) n x
  have h0 : dot (cross (T.v 1) (T.v 2)) x * dot n (T.v 0) > 0 := mul_pos ht₀ hs₀
  have h1 : dot (cross (T.v 2) (T.v 0)) x * dot n (T.v 1) > 0 := mul_pos ht₁ hs₁
  have h2 : dot (cross (T.v 0) (T.v 1)) x * dot n (T.v 2) > 0 := mul_pos ht₂ hs₂
  have hprod : det3 (T.v 0) (T.v 1) (T.v 2) * dot n x > 0 := by linarith
  by_contra hle
  push_neg at hle
  have : det3 (T.v 0) (T.v 1) (T.v 2) * dot n x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hdet) hle
  linarith

/-- **Linear Half-Space Separation Lemma**:
    Because every point `x ∈ int(T₂)` is a strictly positive linear combination of the
    vertices `T₂.v 0, T₂.v 1, T₂.v 2` scaled to `S²`, if there exists an edge normal
    `n = T₁.edgeNormal k` of `T₁` such that `⟨n, T₂.v j⟩ ≤ 0` for all `j ∈ {0, 1, 2}`,
    then `int(T₁) ∩ int(T₂) = ∅`. -/
theorem disjoint_of_edge_separates
    (T₁ T₂ : SphericalTriangle) (k : Fin 3)
    (hsep : ∀ j : Fin 3, dot (T₁.edgeNormal k) (T₂.v j) ≤ 0) :
    DisjointInteriors T₁ T₂ := by
  rw [DisjointInteriors, Set.disjoint_left]
  intro x hx₁ hx₂
  have hpos : dot (T₁.edgeNormal k) x > 0 := hx₁.2 k
  have hnonpos : dot (T₁.edgeNormal k) x ≤ 0 :=
    dot_nonpos_of_mem_openInterior T₂ (T₁.edgeNormal k) hsep hx₂
  linarith

/-- **General Linear Hyperplane Separation Lemma**:
    If a plane through the origin with normal `n` has `⟨n, T₁.v i⟩ > 0` for all vertices of `T₁`
    and `⟨n, T₂.v j⟩ ≤ 0` for all vertices of `T₂`, then `int(T₁) ∩ int(T₂) = ∅`. -/
theorem disjoint_of_plane_separates
    (T₁ T₂ : SphericalTriangle) (n : Vec3)
    (h₁ : ∀ i : Fin 3, dot n (T₁.v i) > 0)
    (h₂ : ∀ j : Fin 3, dot n (T₂.v j) ≤ 0) :
    DisjointInteriors T₁ T₂ := by
  rw [DisjointInteriors, Set.disjoint_left]
  intro x hx₁ hx₂
  have hpos : dot n x > 0 := dot_pos_of_mem_openInterior T₁ n h₁ hx₁
  have hnonpos : dot n x ≤ 0 := dot_nonpos_of_mem_openInterior T₂ n h₂ hx₂
  linarith

/-- A packing of 5 congruent equilateral spherical triangles on S² with edge cosine `cos_a`. -/
structure FiveTrianglePacking (cos_a : ℝ) where
  triangles : Fin 5 → SphericalTriangle
  equilateral : ∀ i : Fin 5, (triangles i).IsEquilateralWithEdgeCos cos_a
  pairwise_disjoint : ∀ i j : Fin 5, i ≠ j → DisjointInteriors (triangles i) (triangles j)

/-- A packing of 3 congruent equilateral spherical triangles on S² with edge cosine `cos_a`. -/
structure ThreeTrianglePacking (cos_a : ℝ) where
  triangles : Fin 3 → SphericalTriangle
  equilateral : ∀ i : Fin 3, (triangles i).IsEquilateralWithEdgeCos cos_a
  pairwise_disjoint : ∀ i j : Fin 3, i ≠ j → DisjointInteriors (triangles i) (triangles j)

end SphereTriangles

