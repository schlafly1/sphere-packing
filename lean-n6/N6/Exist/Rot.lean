/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Rotations of ℝ³ (orthogonal, det 1) and how they act on dot, det3 and cross.
-/
import N6.Defs

namespace N6

open Real SphereTriangles Matrix

/-- `linear_combination e`, or with the opposite sign (goal sides may be swapped by simp). -/
macro "lc " e:term : tactic =>
  `(tactic| first | ring1 | linear_combination (norm := ring1) (exp := 1) $e | linear_combination (norm := ring1) (exp := 1) (-1 : ℝ) * ($e))

/-- A rotation: orthogonal with determinant 1. -/
def IsRot (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop := Mᵀ * M = 1 ∧ M * Mᵀ = 1 ∧ M.det = 1

theorem dot_eq_dotProduct (x y : Vec3) : dot x y = x ⬝ᵥ y := by
  simp [dot, dotProduct, Fin.sum_univ_three]

theorem det3_eq_det (u v w : Vec3) : det3 u v w = (Matrix.of ![u, v, w]).det := by
  simp [det3, dot, cross, Matrix.det_fin_three]; ring

theorem det3_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (u v w : Vec3) :
    det3 (M *ᵥ u) (M *ᵥ v) (M *ᵥ w) = M.det * det3 u v w := by
  rw [det3_eq_det, det3_eq_det]
  have : Matrix.of ![M *ᵥ u, M *ᵥ v, M *ᵥ w] = Matrix.of ![u, v, w] * Mᵀ := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  rw [this, det_mul, det_transpose, mul_comm]

theorem dot_mulVec_transpose (M : Matrix (Fin 3) (Fin 3) ℝ) (a w : Vec3) :
    dot a (Mᵀ *ᵥ w) = dot (M *ᵥ a) w := by
  rw [dot_eq_dotProduct, dot_eq_dotProduct, dotProduct_mulVec, vecMul_transpose]

namespace IsRot

variable {M N : Matrix (Fin 3) (Fin 3) ℝ}

theorem dot (h : IsRot M) (u v : Vec3) : SphereTriangles.dot (M *ᵥ u) (M *ᵥ v) = SphereTriangles.dot u v := by
  rw [← dot_mulVec_transpose, mulVec_mulVec, h.1, one_mulVec]

theorem det3 (h : IsRot M) (u v w : Vec3) :
    SphereTriangles.det3 (M *ᵥ u) (M *ᵥ v) (M *ᵥ w) = SphereTriangles.det3 u v w := by
  rw [det3_mulVec, h.2.2, one_mul]

theorem det3' (h : IsRot M) (u v w : Vec3) :
    SphereTriangles.det3 (M *ᵥ u) (M *ᵥ v) w = SphereTriangles.det3 u v (Mᵀ *ᵥ w) := by
  conv_lhs => rw [show w = M *ᵥ (Mᵀ *ᵥ w) by rw [mulVec_mulVec, h.2.1, one_mulVec]]
  exact h.det3 u v _

theorem cross (h : IsRot M) (x y : Vec3) :
    SphereTriangles.cross (M *ᵥ x) (M *ᵥ y) = M *ᵥ SphereTriangles.cross x y := by
  have key : ∀ w, SphereTriangles.dot (SphereTriangles.cross (M *ᵥ x) (M *ᵥ y)) w =
      SphereTriangles.dot (M *ᵥ SphereTriangles.cross x y) w := by
    intro w
    show SphereTriangles.det3 _ _ w = _
    rw [h.det3', ← dot_mulVec_transpose]; rfl
  funext i
  fin_cases i
  · simpa [SphereTriangles.dot] using key ![1, 0, 0]
  · simpa [SphereTriangles.dot] using key ![0, 1, 0]
  · simpa [SphereTriangles.dot] using key ![0, 0, 1]

theorem mul (hM : IsRot M) (hN : IsRot N) : IsRot (M * N) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, hM.1, Matrix.one_mul, hN.1]
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc N, hN.2.1, Matrix.one_mul, hM.2.1]
  · rw [det_mul, hM.2.2, hN.2.2, one_mul]

theorem one : IsRot (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

end IsRot

theorem isRot_rotY (a : ℝ) : IsRot (rotY a) := by
  have h := sin_sq_add_cos_sq a
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotY, Matrix.mul_apply, Fin.sum_univ_three] <;> lc h
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotY, Matrix.mul_apply, Fin.sum_univ_three] <;> lc h
  · simp [rotY, Matrix.det_fin_three]; lc h

theorem isRot_rotZ (a : ℝ) : IsRot (rotZ a) := by
  have h := sin_sq_add_cos_sq a
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three] <;> lc h
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three] <;> lc h
  · simp [rotZ, Matrix.det_fin_three]; lc h

theorem isRot_R0 (t φ : ℝ) : IsRot (R0 t φ) := (isRot_rotY t).mul (isRot_rotZ φ)

theorem rotZ_add (a b : ℝ) : rotZ a * rotZ b = rotZ (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three, cos_add, sin_add] <;> ring

theorem rotZ_two_pi : rotZ (2 * π) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ]

theorem rotZ_add_two_pi (a : ℝ) : rotZ (a + 2 * π) = rotZ a := by
  rw [← rotZ_add, rotZ_two_pi, Matrix.mul_one]

/-- The half-turn 2uuᵀ - I about a horizontal unit axis (u₀, u₁, 0). -/
noncomputable def C2u (u0 u1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => 2 * (![u0, u1, 0] : Vec3) i * (![u0, u1, 0] : Vec3) j - if i = j then 1 else 0

theorem isRot_C2u {u0 u1 : ℝ} (hu : u0 ^ 2 + u1 ^ 2 = 1) : IsRot (C2u u0 u1) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [C2u, Matrix.mul_apply, Fin.sum_univ_three]
    · lc (4*u0^2) * hu
    · lc (4*u0*u1) * hu
    · lc (4*u0*u1) * hu
    · lc (4*u1^2) * hu
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [C2u, Matrix.mul_apply, Fin.sum_univ_three]
    · lc (4*u0^2) * hu
    · lc (4*u0*u1) * hu
    · lc (4*u0*u1) * hu
    · lc (4*u1^2) * hu
  · simp [C2u, Matrix.det_fin_three]; lc 2 * hu

theorem C2u_rotZ_C2u {u0 u1 : ℝ} (hu : u0 ^ 2 + u1 ^ 2 = 1) (a : ℝ) :
    C2u u0 u1 * rotZ a * C2u u0 u1 = rotZ (-a) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [C2u, rotZ, Matrix.mul_apply, Fin.sum_univ_three]
  · lc (4*cos a*u0^2) * hu
  · lc (4*cos a*u0*u1 + 2*sin a) * hu
  · lc (4*cos a*u0*u1 - 2*sin a) * hu
  · lc (4*cos a*u1^2) * hu

theorem cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; ring

theorem sin_two_pi_div_three : sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

/-- rotZ(120°) ∘ (half-turn about u) is the half-turn about rotZ(60°) u. -/
theorem rotZ120_C2u {u0 u1 : ℝ} (hu : u0 ^ 2 + u1 ^ 2 = 1) :
    rotZ (2 * π / 3) * C2u u0 u1 = C2u (u0 / 2 - √3 / 2 * u1) (√3 / 2 * u0 + u1 / 2) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [C2u, rotZ, Matrix.mul_apply, Fin.sum_univ_three, cos_two_pi_div_three,
      sin_two_pi_div_three]
  all_goals first
    | lc (-3/2) * hu + (-u1^2/2) * h3
    | lc (-√3/2) * hu + (u0*u1/2) * h3
    | lc (√3/2) * hu + (u0*u1/2) * h3
    | lc (-√3^2/2) * hu + (u1^2/2 - 1/2) * h3

theorem rot60_unit {u0 u1 : ℝ} (hu : u0 ^ 2 + u1 ^ 2 = 1) :
    (u0 / 2 - √3 / 2 * u1) ^ 2 + (√3 / 2 * u0 + u1 / 2) ^ 2 = 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (√3^2/4 + 1/4) * hu + (1/4) * h3

/-- dot(m, H a) for the half-turn H about a horizontal axis w. -/
theorem dot_C2u (w0 w1 : ℝ) (m a : Vec3) :
    dot m (C2u w0 w1 *ᵥ a) = 2 * (w0 * m 0 + w1 * m 1) * (w0 * a 0 + w1 * a 1) - dot m a := by
  simp [dot, C2u, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

end N6
