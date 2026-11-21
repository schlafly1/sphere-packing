/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Basic vector algebra on ℝ³ (raw `Vec3 := Fin 3 → ℝ`), in the style of the
three-triangle formalization: dot and cross products, the scalar triple product,
Lagrange's identity, the vector Cramer identity, and coordinates in an orthonormal frame.
-/
module

public import Mathlib.Analysis.LocallyConvex.Separation
public meta import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public meta import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public meta import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Real.Sqrt
public meta import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public meta import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public meta import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public meta import Mathlib.Tactic.Positivity

@[expose] public section

namespace PentagonN3

open Fin.CommRing

/-- A point of Euclidean 3-space. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Standard Euclidean dot product on ℝ³. -/
def dot (u v : Vec3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard cross product `u × v`. -/
def cross (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Scalar triple product `det(u, v, w) = ⟨u × v, w⟩`. -/
def det3 (u v w : Vec3) : ℝ := dot (cross u v) w

/-- The unit sphere `S² ⊂ ℝ³`. -/
def UnitSphere : Set Vec3 := {x | dot x x = 1}

/-- The vector `x a + y b + z c`. -/
def comb (x y z : ℝ) (a b c : Vec3) : Vec3 := fun i => x * a i + y * b i + z * c i

@[simp] lemma cross_apply_zero (u v : Vec3) : cross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp] lemma cross_apply_one (u v : Vec3) : cross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp] lemma cross_apply_two (u v : Vec3) : cross u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

lemma dot_comm (u v : Vec3) : dot u v = dot v u := by unfold dot; ring

lemma dot_self_nonneg (u : Vec3) : 0 ≤ dot u u := by
  unfold dot; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

lemma dot_add_right (u v w : Vec3) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Pi.add_apply]; ring

lemma dot_smul_right (u v : Vec3) (s : ℝ) : dot u (s • v) = s * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

lemma dot_smul_left (u v : Vec3) (s : ℝ) : dot (s • u) v = s * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

lemma dot_neg_left (u v : Vec3) : dot (-u) v = -dot u v := by
  simp only [dot, Pi.neg_apply]; ring

lemma dot_neg_right (u v : Vec3) : dot u (-v) = -dot u v := by
  simp only [dot, Pi.neg_apply]; ring

lemma cross_swap (u v : Vec3) : cross v u = -cross u v := by
  funext i; fin_cases i <;> simp [cross] <;> ring

lemma dot_cross_swap (n u v : Vec3) : dot n (cross v u) = -dot n (cross u v) := by
  rw [cross_swap, dot_neg_right]

/-- Cyclic symmetry of the triple product: `⟨a × b, c⟩ = ⟨a, b × c⟩`. -/
lemma det3_eq_dot_cross (a b c : Vec3) : det3 a b c = dot a (cross b c) := by
  simp [det3, dot, cross]; ring

/-- Lagrange's identity `⟨a × b, c × d⟩ = ⟨a, c⟩⟨b, d⟩ - ⟨a, d⟩⟨b, c⟩`. -/
lemma lagrange (a b c d : Vec3) :
    dot (cross a b) (cross c d) = dot a c * dot b d - dot a d * dot b c := by
  simp [dot, cross]; ring

/-- `(a × b) × (b × c) = det(a, b, c) b`. -/
lemma cross_cross_shared (a b c : Vec3) :
    cross (cross a b) (cross b c) = det3 a b c • b := by
  funext i; fin_cases i <;> simp [cross, det3, dot] <;> ring

/-- Vector Cramer identity:
`det(a, b, c) n = ⟨n, b × c⟩ a + ⟨n, c × a⟩ b + ⟨n, a × b⟩ c`. -/
lemma cramer (a b c n : Vec3) :
    det3 a b c • n = dot n (cross b c) • a + dot n (cross c a) • b + dot n (cross a b) • c := by
  funext i; fin_cases i <;> simp [cross, det3, dot] <;> ring

lemma eq_zero_of_dot_self_eq_zero (v : Vec3) (h : dot v v = 0) : v = 0 := by
  unfold dot at h
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- An orthonormal, positively oriented frame `(a, b, c)` of ℝ³. -/
structure Frame where
  a : Vec3
  b : Vec3
  c : Vec3
  aa : dot a a = 1
  bb : dot b b = 1
  cc : dot c c = 1
  ab : dot a b = 0
  bc : dot b c = 0
  ac : dot a c = 0
  pos : det3 a b c = 1

/-- Inner products of vectors written in an orthonormal frame. -/
lemma dot_comb_comb (F : Frame) (x y z x' y' z' : ℝ) :
    dot (comb x y z F.a F.b F.c) (comb x' y' z' F.a F.b F.c) = x * x' + y * y' + z * z' := by
  have h1 := F.aa; have h2 := F.bb; have h3 := F.cc
  have h4 := F.ab; have h5 := F.bc; have h6 := F.ac
  unfold dot comb at *
  linear_combination (x * x') * h1 + (y * y') * h2 + (z * z') * h3 + (x * y' + y * x') * h4 +
    (y * z' + z * y') * h5 + (x * z' + z * x') * h6

/-- Triple products of vectors written in a frame. -/
lemma det3_comb (a b c : Vec3) (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    det3 (comb x₀ y₀ z₀ a b c) (comb x₁ y₁ z₁ a b c) (comb x₂ y₂ z₂ a b c) =
      (x₀ * (y₁ * z₂ - z₁ * y₂) - y₀ * (x₁ * z₂ - z₁ * x₂) + z₀ * (x₁ * y₂ - y₁ * x₂)) *
        det3 a b c := by
  simp [det3, dot, cross, comb]; ring

lemma comb_c (F : Frame) : comb 0 0 1 F.a F.b F.c = F.c := by
  funext i; simp [comb]

/-- Rescaling a nonzero vector to the unit sphere. -/
lemma normalize_unit (w : Vec3) (hw : 0 < dot w w) :
    dot ((Real.sqrt (dot w w))⁻¹ • w) ((Real.sqrt (dot w w))⁻¹ • w) = 1 := by
  rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hw.le]
  exact inv_mul_cancel₀ hw.ne'

end PentagonN3
