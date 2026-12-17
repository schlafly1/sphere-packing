/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Copy for N6Pure (namespace N6.FinalP) of N6/Final/D3.lean, unchanged except for imports and namespace.
Not imported by N6. See N6Pure/README.md.
-/
/-
The D3 symmetry of q*(6): frameD3 k = g_k · R0 with g_k ∈ {1, r, r², c, r c, r² c} (r = Rz(2π/3), c = the C2
rotation), and g_aᵀ g_b = g_{piT a b}. So the rotation Sa a = g_aᵀ maps frame b to frame piT a b, and
triangle a to triangle 0.
-/
import N6Pure.Final.Nest

namespace N6.FinalP

open Real SphereTriangles Matrix N6.Global

noncomputable def r1 : Matrix (Fin 3) (Fin 3) ℝ := rotZ (2 * π / 3)
noncomputable def r2 : Matrix (Fin 3) (Fin 3) ℝ := rotZ (4 * π / 3)
noncomputable def cc : Matrix (Fin 3) (Fin 3) ℝ := C2 starParam.1 starParam.2.1 starParam.2.2
noncomputable def R0s : Matrix (Fin 3) (Fin 3) ℝ := R0 starParam.2.1 starParam.2.2

noncomputable def gD : Fin 6 → Matrix (Fin 3) (Fin 3) ℝ := ![1, r1, r2, cc, r1 * cc, r2 * cc]

theorem frameD3_g (k : Fin 6) : frameD3 k = gD k * R0s := by
  fin_cases k <;> simp [frameD3, gD, r1, r2, cc, R0s, Matrix.mul_assoc]

theorem rr11 : r1 * r1 = r2 := by rw [r1, r2, rotZ_add]; congr 1; ring
theorem rr12 : r1 * r2 = 1 := by
  rw [r1, r2, rotZ_add, ← rotZ_zero, ← rotZ_periodic 0 1]; congr 1; push_cast; ring
theorem rr21 : r2 * r1 = 1 := by
  rw [r1, r2, rotZ_add, ← rotZ_zero, ← rotZ_periodic 0 1]; congr 1; push_cast; ring
theorem rr22 : r2 * r2 = r1 := by
  rw [r1, r2, rotZ_add, ← rotZ_periodic (2 * π / 3) 1]; congr 1; push_cast; ring
theorem r1T : r1ᵀ = r2 := by
  rw [r1, r2, N6.Tab.rotZ_transpose, ← rotZ_periodic (-(2 * π / 3)) 1]; congr 1; push_cast; ring
theorem r2T : r2ᵀ = r1 := by
  rw [r1, r2, N6.Tab.rotZ_transpose, ← rotZ_periodic (-(4 * π / 3)) 1]; congr 1; push_cast; ring

theorem ccT : ccᵀ = cc := by
  ext i j; simp only [cc, C2, Matrix.transpose_apply]; rw [eq_comm]; ring_nf; simp [eq_comm]

theorem isRot_cc : IsRot cc := by
  have h3 : frameD3 3 = cc * R0s := by rw [frameD3_g]; rfl
  have hR : IsRot R0s := isRot_R0 _ _
  have hc : cc = frameD3 3 * R0sᵀ := by
    rw [h3, Matrix.mul_assoc, hR.2.1, Matrix.mul_one]
  rw [hc]; exact (N6.Global.C6.isRot_frameD3' 3).mul (isRot_transpose (isRot_R0 _ _))

theorem cc_cc : cc * cc = 1 := by
  have := isRot_cc.1; rwa [ccT] at this

theorem unit_aux (x y : ℝ) (h : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0) :
    (y / Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 + (-x / Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 = 1 := by
  have hpos : 0 < x ^ 2 + y ^ 2 := Real.sqrt_ne_zero'.mp h
  rw [div_pow, div_pow, neg_sq, Real.sq_sqrt hpos.le]
  field_simp; ring

theorem c2_z : c2Axis starParam.1 starParam.2.1 starParam.2.2 2 = 0 := by simp [c2Axis]

/-- The C2 axis is a horizontal unit vector. -/
theorem c2_unit : c2Axis starParam.1 starParam.2.1 starParam.2.2 0 ^ 2 +
    c2Axis starParam.1 starParam.2.1 starParam.2.2 1 ^ 2 = 1 := by
  simp only [c2Axis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine unit_aux _ _ ?_
  intro h0
  have hu : ∀ i, c2Axis starParam.1 starParam.2.1 starParam.2.2 i = 0 := by
    intro i; fin_cases i <;> simp [c2Axis, h0]
  have hcc : cc = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [cc, C2, hu]
  have hd := isRot_cc.2.2
  rw [hcc] at hd
  simp [Matrix.det_neg] at hd
  norm_num at hd

theorem cc_rotZ (a : ℝ) : cc * rotZ a = rotZ (-a) * cc := by
  have h := c2_unit
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cc, C2, rotZ, Matrix.mul_apply, Fin.sum_univ_three, c2_z, cos_neg, sin_neg] <;>
    first | ring1 | linear_combination (2 * sin a) * h | linear_combination (-2 * sin a) * h

theorem cc_r1 : cc * r1 = r2 * cc := by
  rw [r1, cc_rotZ, r2, ← rotZ_periodic (-(2 * π / 3)) 1]; congr 2; push_cast; ring
theorem cc_r2 : cc * r2 = r1 * cc := by
  rw [r2, cc_rotZ, r1, ← rotZ_periodic (-(4 * π / 3)) 1]; congr 2; push_cast; ring

theorem rr11' (X : Matrix (Fin 3) (Fin 3) ℝ) : r1 * (r1 * X) = r2 * X := by rw [← Matrix.mul_assoc, rr11]
theorem rr12' (X : Matrix (Fin 3) (Fin 3) ℝ) : r1 * (r2 * X) = X := by rw [← Matrix.mul_assoc, rr12, Matrix.one_mul]
theorem rr21' (X : Matrix (Fin 3) (Fin 3) ℝ) : r2 * (r1 * X) = X := by rw [← Matrix.mul_assoc, rr21, Matrix.one_mul]
theorem rr22' (X : Matrix (Fin 3) (Fin 3) ℝ) : r2 * (r2 * X) = r1 * X := by rw [← Matrix.mul_assoc, rr22]
theorem cc_cc' (X : Matrix (Fin 3) (Fin 3) ℝ) : cc * (cc * X) = X := by rw [← Matrix.mul_assoc, cc_cc, Matrix.one_mul]
theorem cc_r1' (X : Matrix (Fin 3) (Fin 3) ℝ) : cc * (r1 * X) = r2 * (cc * X) := by
  rw [← Matrix.mul_assoc, cc_r1, Matrix.mul_assoc]
theorem cc_r2' (X : Matrix (Fin 3) (Fin 3) ℝ) : cc * (r2 * X) = r1 * (cc * X) := by
  rw [← Matrix.mul_assoc, cc_r2, Matrix.mul_assoc]

/-- g_aᵀ g_b = g_{piT a b}. -/
def piT : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![2, 0, 1, 5, 3, 4], ![1, 2, 0, 4, 5, 3], ![3, 5, 4, 0, 2, 1], ![4, 3, 5, 1, 0, 2],
    ![5, 4, 3, 2, 1, 0]]

theorem gD_mul (a b : Fin 6) : (gD a)ᵀ * gD b = gD (piT a b) := by
  fin_cases a <;> fin_cases b <;>
    simp [gD, piT, Matrix.transpose_mul, r1T, r2T, ccT, Matrix.mul_assoc, rr11, rr12, rr21, rr22, cc_cc, cc_r1,
      cc_r2, rr11', rr12', rr21', rr22', cc_cc', cc_r1', cc_r2']

theorem isRot_gD (k : Fin 6) : IsRot (gD k) := by
  have h1 : IsRot r1 := isRot_rotZ _
  have h2 : IsRot r2 := isRot_rotZ _
  fin_cases k
  · exact IsRot.one
  · exact h1
  · exact h2
  · exact isRot_cc
  · exact h1.mul isRot_cc
  · exact h2.mul isRot_cc

theorem piT_self (a : Fin 6) : piT a a = 0 := by fin_cases a <;> rfl
theorem piT_inj (a : Fin 6) : Function.Injective (piT a) := by
  fin_cases a <;> decide

/-- The symmetry taking triangle a to triangle 0. -/
noncomputable def Sa (a : Fin 6) : Matrix (Fin 3) (Fin 3) ℝ := (gD a)ᵀ

theorem isRot_Sa (a : Fin 6) : IsRot (Sa a) := isRot_transpose (isRot_gD a)

theorem Sa_frame (a b : Fin 6) : Sa a * frameD3 b = frameD3 (piT a b) := by
  rw [Sa, frameD3_g, frameD3_g, ← Matrix.mul_assoc, gD_mul]

end N6.FinalP
