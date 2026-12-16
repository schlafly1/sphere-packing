/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
a2, matrix ZYZ Euler angles and the symmetries of tri(c): every rotation matrix is
Rz(ψ) Ry(t) Rz(σ) with t ∈ [0, π]; Rz(2π/3) cycles the vertices of tri(c), so σ reduces to
[0, 2π/3) after a cyclic relabeling; ψ reduces to [0, 2π); the mirror y ↦ -y conjugates
Rz(a) to Rz(-a), fixes Ry(t), and maps tri(c) to itself with vertices p ↦ -p.
-/
import N6.Global.Cap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.ToIntervalMod

namespace N6.Global

open Real SphereTriangles Matrix

def ex : Vec3 := ![1, 0, 0]
def ey : Vec3 := ![0, 1, 0]

theorem mulVec_ex (M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : (M *ᵥ ex) i = M i 0 := by
  simp [ex, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
theorem mulVec_ey (M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : (M *ᵥ ey) i = M i 1 := by
  simp [ey, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
theorem mulVec_ez (M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : (M *ᵥ ez) i = M i 2 := by
  simp [ez, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem rotZ_add (a b : ℝ) : rotZ a * rotZ b = rotZ (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three, cos_add, sin_add] <;> ring

theorem rotY_add (a b : ℝ) : rotY a * rotY b = rotY (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotY, Matrix.mul_apply, Fin.sum_univ_three, cos_add, sin_add] <;> ring

theorem rotZ_zero : rotZ 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ]

theorem rotY_zero : rotY 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotY]

theorem rotZ_neg_mul (a : ℝ) : rotZ a * rotZ (-a) = 1 := by rw [rotZ_add, add_neg_cancel, rotZ_zero]
theorem rotY_neg_mul (a : ℝ) : rotY a * rotY (-a) = 1 := by rw [rotY_add, add_neg_cancel, rotY_zero]

theorem polar' (u : Vec3) (hu : dot u u = 1) : ∃ a d : ℝ, 0 ≤ d ∧ d ≤ π ∧
    u 0 = sin d * cos a ∧ u 1 = sin d * sin a ∧ u 2 = cos d := by
  simp only [dot] at hu
  have h2 : -1 ≤ u 2 ∧ u 2 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  let z : ℂ := ⟨u 0, u 1⟩
  have hz : ‖z‖ = sin (arccos (u 2)) := by
    rw [sin_arccos, Complex.norm_def, Complex.normSq_mk]
    congr 1; nlinarith
  refine ⟨Complex.arg z, arccos (u 2), arccos_nonneg _, arccos_le_pi _, ?_, ?_,
    (cos_arccos h2.1 h2.2).symm⟩
  · rw [← hz, Complex.norm_mul_cos_arg]
  · rw [← hz, Complex.norm_mul_sin_arg]

theorem unit_circle' (g0 g1 : ℝ) (h : g0 ^ 2 + g1 ^ 2 = 1) : ∃ b, g0 = cos b ∧ g1 = sin b := by
  let z : ℂ := ⟨g0, g1⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    rw [show g0 * g0 + g1 * g1 = 1 by nlinarith]
    simp
  refine ⟨Complex.arg z, ?_, ?_⟩
  · have := Complex.norm_mul_cos_arg z; rw [hz, one_mul] at this; exact this.symm
  · have := Complex.norm_mul_sin_arg z; rw [hz, one_mul] at this; exact this.symm

/-- ZYZ Euler angles of a rotation matrix. -/
theorem euler_mat {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsRot Q) :
    ∃ ψ t σ : ℝ, 0 ≤ t ∧ t ≤ π ∧ Q = rotZ ψ * rotY t * rotZ σ := by
  have hu : dot (Q *ᵥ ez) (Q *ᵥ ez) = 1 := by rw [hQ.dot]; simp [ez, dot]
  obtain ⟨a, d, d0, d1, u0, u1, u2⟩ := polar' _ hu
  set P := rotY (-d) * rotZ (-a) * Q with hPdef
  have hP : IsRot P := ((isRot_rotY _).mul (isRot_rotZ _)).mul hQ
  have hPz : P *ᵥ ez = ez := by
    have e : P *ᵥ ez = rotY (-d) *ᵥ (rotZ (-a) *ᵥ (Q *ᵥ ez)) := by
      rw [hPdef, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [e]
    generalize Q *ᵥ ez = w at u0 u1 u2 ⊢
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [u0, u1, u2]
    fin_cases i <;> simp [rotZ, rotY, ez, cos_neg, sin_neg]
    · linear_combination cos d * sin d * sin_sq_add_cos_sq a
    · ring
    · linear_combination sin d ^ 2 * sin_sq_add_cos_sq a + sin_sq_add_cos_sq d
  set g := P *ᵥ ex
  have gg : dot g g = 1 := by rw [hP.dot]; simp [ex, dot]
  have g2 : g 2 = 0 := by
    have h := hP.dot ex ez
    rw [hPz] at h
    have : dot g ez = g 2 := by simp [ez, dot]
    rw [← this, h]; simp [ex, ez, dot]
  obtain ⟨b, gb0, gb1⟩ := unit_circle' (g 0) (g 1) (by simp only [dot, g2] at gg; nlinarith)
  have eY : ey = cross ez ex := by funext i; fin_cases i <;> simp [cross, ey, ez, ex]
  have hPy : P *ᵥ ey = cross ez g := by rw [eY, ← hP.cross, hPz]
  have c0 : ∀ i, P i 0 = g i := fun i => (mulVec_ex P i).symm
  have c1 : ∀ i, P i 1 = cross ez g i := fun i => by rw [← hPy]; exact (mulVec_ey P i).symm
  have c2 : ∀ i, P i 2 = ez i := fun i => by rw [← hPz]; exact (mulVec_ez P i).symm
  have hPb : P = rotZ b := by
    ext i j
    fin_cases j <;> fin_cases i <;> simp [c0, c1, c2, rotZ, cross, ez, gb0, gb1, g2]
  refine ⟨a, d, b, d0, d1, ?_⟩
  rw [← hPb, hPdef]
  rw [show rotZ a * rotY d * (rotY (-d) * rotZ (-a) * Q) =
      rotZ a * (rotY d * rotY (-d)) * rotZ (-a) * Q by simp only [Matrix.mul_assoc]]
  rw [rotY_neg_mul, Matrix.mul_one, rotZ_neg_mul, Matrix.one_mul]

/-! ### Symmetries of tri(c) -/

theorem cos_2pi3 : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num
theorem sin_2pi3 : sin (2 * π / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

theorem rotZ_triC (c : ℝ) (p : Fin 3) : rotZ (2 * π / 3) *ᵥ triC c p = triC c (p + 1) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [rotZ, cos_2pi3, sin_2pi3, triC]
  generalize Real.sqrt ((1 - c) * 2 / 3) = s
  generalize Real.sqrt (1 - s ^ 2) = k
  generalize Real.sqrt 3 = t at h3 ⊢
  fin_cases p <;> fin_cases i <;> simp <;>
    first | ring1 | linear_combination (s / 4) * h3 | linear_combination (-(s / 4)) * h3

theorem rotZ_neg_triC (c : ℝ) (p : Fin 3) : rotZ (-(2 * π / 3)) *ᵥ triC c p = triC c (p - 1) := by
  have h := rotZ_triC c (p - 1)
  rw [sub_add_cancel] at h
  rw [← h, Matrix.mulVec_mulVec, rotZ_add, neg_add_cancel, rotZ_zero, Matrix.one_mulVec]

theorem rotZ_int_triC (c : ℝ) (n : ℤ) :
    ∃ r : Fin 3, ∀ p, rotZ (n * (2 * π / 3)) *ᵥ triC c p = triC c (p + r) := by
  induction n using Int.induction_on with
  | zero => exact ⟨0, fun p => by simp [rotZ_zero]⟩
  | succ i ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r + 1, fun p => ?_⟩
    rw [show ((i + 1 : ℤ) : ℝ) * (2 * π / 3) = ((i : ℤ) : ℝ) * (2 * π / 3) + 2 * π / 3 by push_cast; ring,
      ← rotZ_add, ← Matrix.mulVec_mulVec, rotZ_triC, hr]
    congr 1; abel
  | pred i ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r - 1, fun p => ?_⟩
    rw [show ((-i - 1 : ℤ) : ℝ) * (2 * π / 3) = (-i : ℤ) * (2 * π / 3) + -(2 * π / 3) by
      push_cast; ring, ← rotZ_add, ← Matrix.mulVec_mulVec, rotZ_neg_triC, hr]
    congr 1; abel

/-- Spin reduction: σ can be taken in [0, 2π/3) after a cyclic relabeling. -/
theorem spin_reduce (c σ : ℝ) : ∃ σ' r, 0 ≤ σ' ∧ σ' < 2 * π / 3 ∧
    ∀ p : Fin 3, rotZ σ *ᵥ triC c p = rotZ σ' *ᵥ triC c (p + r) := by
  have hα : 0 < 2 * π / 3 := by positivity
  obtain ⟨r, hr⟩ := rotZ_int_triC c (toIcoDiv hα 0 σ)
  refine ⟨toIcoMod hα 0 σ, r, ?_, ?_, fun p => ?_⟩
  · exact (toIcoMod_mem_Ico hα 0 σ).1
  · have := (toIcoMod_mem_Ico hα 0 σ).2; simpa using this
  · have e : σ = toIcoMod hα 0 σ + (toIcoDiv hα 0 σ : ℤ) * (2 * π / 3) := by
      rw [toIcoMod, zsmul_eq_mul]; ring
    conv_lhs => rw [e]
    rw [← rotZ_add, ← Matrix.mulVec_mulVec, hr]

theorem rotZ_periodic (x : ℝ) (n : ℤ) : rotZ (x + n * (2 * π)) = rotZ x := by
  simp only [rotZ, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- ψ can be taken in [0, 2π). -/
theorem psi_reduce (ψ : ℝ) : ∃ ψ', 0 ≤ ψ' ∧ ψ' < 2 * π ∧ rotZ ψ = rotZ ψ' := by
  have hα : 0 < 2 * π := by positivity
  refine ⟨toIcoMod hα 0 ψ, (toIcoMod_mem_Ico hα 0 ψ).1, by simpa using (toIcoMod_mem_Ico hα 0 ψ).2,
    ?_⟩
  have e : ψ = toIcoMod hα 0 ψ + (toIcoDiv hα 0 ψ : ℤ) * (2 * π) := by
    rw [toIcoMod, zsmul_eq_mul]; ring
  conv_lhs => rw [e]
  exact rotZ_periodic _ _

/-! ### The mirror y ↦ -y -/

def mirM : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 1]

theorem mirM_rotZ (a : ℝ) : mirM * rotZ a = rotZ (-a) * mirM := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mirM, rotZ, Matrix.mul_apply, Fin.sum_univ_three, cos_neg, sin_neg]

theorem mirM_rotY (t : ℝ) : mirM * rotY t = rotY t * mirM := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mirM, rotY, Matrix.mul_apply, Fin.sum_univ_three]

theorem mirM_triC (c : ℝ) (p : Fin 3) : mirM *ᵥ triC c p = triC c (-p) := by
  funext i
  fin_cases p <;> fin_cases i <;> simp [mirM, triC, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem mirM_dot (x y : Vec3) : dot (mirM *ᵥ x) (mirM *ᵥ y) = dot x y := by
  simp [mirM, dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Centre of the pose Rz(ψ) Ry(t) Rz(σ). -/
theorem pose_ez (ψ t σ : ℝ) :
    (rotZ ψ * rotY t * rotZ σ) *ᵥ ez = ![sin t * cos ψ, sin t * sin ψ, cos t] := by
  funext i
  fin_cases i <;> simp [rotZ, rotY, ez, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.mul_apply] <;> ring

end N6.Global
