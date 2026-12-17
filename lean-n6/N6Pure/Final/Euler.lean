/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Copy for N6Pure (namespace N6.FinalP) of N6/Final/Euler.lean, unchanged except for imports and namespace.
Not imported by N6. See N6Pure/README.md.
-/
/-
d2 helpers: XYZ angles of a rotation near the identity on e_z (|α|, |β| ≤ d when O₂₂ ≥ cos d), the
spin reduction of tri(c) to |γ| ≤ π/3, and the monotonicity of edgeCosOfAngle.
-/
import N6Pure.Final.D3
import N6.Psatz.Taylor

namespace N6.FinalP

open Real SphereTriangles Matrix N6.Global

theorem rotX_zero : rotX 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotX]

theorem deg25 : deg 2.5 = π / 72 := by unfold deg; norm_num; ring
theorem deg60 : deg 60 = π / 3 := by unfold deg; ring

theorem dot_mulVec_T (u v : Vec3) (M : Matrix (Fin 3) (Fin 3) ℝ) : dot u (M *ᵥ v) = dot (Mᵀ *ᵥ u) v := by
  simp only [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply]; ring

theorem dot_orth {M : Matrix (Fin 3) (Fin 3) ℝ} (h : Mᵀ * M = 1) (u w : Vec3) :
    dot (M *ᵥ u) (M *ᵥ w) = dot u w := by
  rw [dot_mulVec_T, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

theorem dot_ez_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) : dot ez (M *ᵥ ez) = M 2 2 := by
  simp [ez, dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem fix_ez {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : IsRot P) (hz : P *ᵥ ez = ez) : ∃ γ, P = rotZ γ := by
  have c2 : ∀ i, P i 2 = ez i := fun i => by rw [← hz]; exact (mulVec_ez P i).symm
  have e02 : P 0 2 = 0 := by simpa [ez] using c2 0
  have e12 : P 1 2 = 0 := by simpa [ez] using c2 1
  have e22 : P 2 2 = 1 := by simpa [ez] using c2 2
  have a00 := congrFun (congrFun hP.1 0) 0
  have a01 := congrFun (congrFun hP.1 0) 1
  have a11 := congrFun (congrFun hP.1 1) 1
  have b22 := congrFun (congrFun hP.2.1 2) 2
  have h3 := hP.2.2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 3) ≠ 1 by decide)] at a00 a01 a11 b22
  rw [Matrix.det_fin_three, e02, e12, e22] at h3
  rw [e22] at b22
  have z20 : P 2 0 = 0 := by nlinarith [sq_nonneg (P 2 0), sq_nonneg (P 2 1)]
  have z21 : P 2 1 = 0 := by nlinarith [sq_nonneg (P 2 0), sq_nonneg (P 2 1)]
  rw [z20] at a00 h3
  rw [z21] at a11 h3
  obtain ⟨γ, hc, hs⟩ := unit_circle' (P 0 0) (P 1 0) (by nlinarith)
  have hA : (P 1 1 - P 0 0) ^ 2 + (P 0 1 + P 1 0) ^ 2 = 0 := by nlinarith
  have q1 : (P 1 1 - P 0 0) ^ 2 = 0 := by nlinarith [sq_nonneg (P 1 1 - P 0 0), sq_nonneg (P 0 1 + P 1 0)]
  have q2 : (P 0 1 + P 1 0) ^ 2 = 0 := by nlinarith [sq_nonneg (P 1 1 - P 0 0), sq_nonneg (P 0 1 + P 1 0)]
  have r1' : P 1 1 = P 0 0 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 q1; linarith
  have r2' : P 0 1 = -P 1 0 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 q2; linarith
  refine ⟨γ, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZ, r1', r2', hc, hs, z20, z21, e02, e12, e22]

theorem arcsin_abs_le {y d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ π / 2) (h : y ^ 2 ≤ sin d ^ 2) : |arcsin y| ≤ d := by
  have hs : 0 ≤ sin d := sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith [pi_pos])
  have hy := abs_le_of_sq_le_sq' h hs
  rw [abs_le]; constructor
  · have := Real.arcsin_le_arcsin hy.1
    rw [Real.arcsin_neg, Real.arcsin_sin (by linarith) hd] at this; linarith
  · have := Real.arcsin_le_arcsin hy.2
    rwa [Real.arcsin_sin (by linarith) hd] at this

/-- XYZ angles: a rotation with O₂₂ ≥ cos d is rotX α · rotY β · rotZ γ with |α|, |β| ≤ d. -/
theorem xyz_of {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : IsRot O) {d : ℝ} (hd0 : 0 ≤ d) (hd : d < π / 2)
    (hb : cos d ≤ O 2 2) : ∃ α β γ, |α| ≤ d ∧ |β| ≤ d ∧ O = rotX α * rotY β * rotZ γ := by
  set u := O *ᵥ ez with hu
  have uu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h := hO.dot ez ez
    rw [← hu] at h
    simp only [dot] at h
    have e : ez 0 * ez 0 + ez 1 * ez 1 + ez 2 * ez 2 = 1 := by simp [ez]
    nlinarith
  have u2 : u 2 = O 2 2 := mulVec_ez O 2
  have cd : 0 < cos d := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hd⟩
  have sd : sin d ^ 2 = 1 - cos d ^ 2 := by rw [← sin_sq_add_cos_sq d]; ring
  have hu2 : cos d ≤ u 2 := u2 ▸ hb
  have hu2p : 0 < u 2 := lt_of_lt_of_le cd hu2
  have hc2 : cos d ^ 2 ≤ u 2 ^ 2 := by nlinarith
  set s := Real.sqrt (u 1 ^ 2 + u 2 ^ 2) with hsdef
  have spos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have ss : s ^ 2 = u 1 ^ 2 + u 2 ^ 2 := Real.sq_sqrt (by positivity)
  have s1 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u 0)]
  have u0b : u 0 ^ 2 ≤ sin d ^ 2 := by nlinarith
  have u0m : -1 ≤ u 0 ∧ u 0 ≤ 1 :=
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (u 1)] : u 0 ^ 2 ≤ 1 ^ 2) zero_le_one
  set β := arcsin (u 0)
  have hsb : sin β = u 0 := Real.sin_arcsin u0m.1 u0m.2
  have hcb : cos β = s := by
    rw [Real.cos_arcsin, hsdef]; congr 1; linarith
  have hy : (-u 1 / s) ^ 2 ≤ sin d ^ 2 := by
    rw [div_pow, neg_sq, div_le_iff₀ (by positivity), sd, ss]
    nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (cos d)]
  have ym : -1 ≤ -u 1 / s ∧ -u 1 / s ≤ 1 := by
    have := abs_le_of_sq_le_sq' (le_trans hy (by nlinarith [sin_sq_add_cos_sq d]) : (-u 1 / s) ^ 2 ≤ 1 ^ 2) zero_le_one
    exact this
  set α := arcsin (-u 1 / s)
  have hsa : sin α = -u 1 / s := Real.sin_arcsin ym.1 ym.2
  have hca : cos α = u 2 / s := by
    rw [Real.cos_arcsin]
    rw [show 1 - (-u 1 / s) ^ 2 = (u 2 / s) ^ 2 by field_simp; nlinarith]
    exact Real.sqrt_sq (by positivity)
  have hα : |α| ≤ d := arcsin_abs_le hd0 hd.le hy
  have hβ : |β| ≤ d := arcsin_abs_le hd0 hd.le u0b
  set M := rotX α * rotY β with hM
  have hMr : IsRot M := (N6.Psatz.isRot_rotX _).mul (isRot_rotY _)
  have hMe : M *ᵥ ez = u := by
    funext i
    fin_cases i <;>
      simp [hM, rotX, rotY, ez, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, hsa, hca,
        hsb, hcb] <;> field_simp <;> ring
  have hPr : IsRot (Mᵀ * O) := (isRot_transpose hMr).mul hO
  have hPz : (Mᵀ * O) *ᵥ ez = ez := by
    rw [← Matrix.mulVec_mulVec, ← hu, ← hMe, Matrix.mulVec_mulVec, hMr.1, Matrix.one_mulVec]
  obtain ⟨γ, hγ⟩ := fix_ez hPr hPz
  refine ⟨α, β, γ, hα, hβ, ?_⟩
  rw [← hγ, ← Matrix.mul_assoc, hMr.2.1, Matrix.one_mul]

/-- Spin reduction of tri(c) to |γ| ≤ π/3. -/
theorem spin60 (c γ : ℝ) : ∃ γ' r, |γ'| ≤ π / 3 ∧
    ∀ p : Fin 3, rotZ γ *ᵥ triC c p = rotZ γ' *ᵥ triC c (p + r) := by
  obtain ⟨σ', r, h0, h1, h⟩ := spin_reduce c γ
  by_cases hs : σ' ≤ π / 3
  · exact ⟨σ', r, by rw [abs_le]; constructor <;> linarith [pi_pos], h⟩
  · refine ⟨σ' - 2 * π / 3, r + 1, by rw [abs_le]; constructor <;> linarith, fun p => ?_⟩
    rw [h, show rotZ σ' = rotZ (σ' - 2 * π / 3) * rotZ (2 * π / 3) by rw [rotZ_add]; congr 1; ring,
      ← Matrix.mulVec_mulVec, rotZ_triC, add_assoc]

/-- Body parameters of a rotation near e_z acting on tri(c) (identity ↦ 0). -/
theorem params_of {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : IsRot O) (c : ℝ) (hb : cos (deg 2.5) ≤ O 2 2) :
    ∃ (t : ℝ × ℝ × ℝ) (r : Fin 3), (|t.1| ≤ deg 2.5 ∧ |t.2.1| ≤ deg 2.5 ∧ |t.2.2| ≤ deg 60) ∧
      (O = 1 → t = 0 ∧ r = 0) ∧
      ∀ q, O *ᵥ triC c q = (rotX t.1 * rotY t.2.1 * rotZ t.2.2) *ᵥ triC c (q + r) := by
  rw [deg25, deg60] at *
  by_cases h1 : O = 1
  · refine ⟨0, 0, ?_, fun _ => ⟨rfl, rfl⟩, fun q => ?_⟩
    · simp only [Prod.fst_zero, Prod.snd_zero, abs_zero]
      exact ⟨by positivity, by positivity, by positivity⟩
    · simp [h1, rotX_zero, rotY_zero, rotZ_zero]
  · obtain ⟨α, β, γ, ha, hb', hO'⟩ := xyz_of hO (d := π / 72) (by positivity) (by linarith [pi_pos]) hb
    obtain ⟨γ', r, hg, hr⟩ := spin60 c γ
    refine ⟨(α, β, γ'), r, ⟨ha, hb', hg⟩, fun h => absurd h h1, fun q => ?_⟩
    rw [hO', ← Matrix.mulVec_mulVec, hr, Matrix.mulVec_mulVec]

theorem edgeCos_lt {θ1 θ2 : ℝ} (h0 : 0 < θ1) (h : θ1 < θ2) (h2 : θ2 ≤ π) :
    edgeCosOfAngle θ2 < edgeCosOfAngle θ1 := by
  have c12 : cos θ2 < cos θ1 := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le h2 h
  have c1 : cos θ1 < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (h.le.trans h2) h0; rwa [cos_zero] at this
  unfold edgeCosOfAngle
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

end N6.FinalP
