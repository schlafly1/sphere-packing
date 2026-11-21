/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Specializations: `n = 3, 4, 5, 6`.

* `n = 3`: `R* = arctan(2√2) = arccos(1/3)`; two congruence classes.
* `n = 4`: `R* = arctan √6 = arccos(1/√7)`; unique.
* `n = 5`: `R* = arctan 2`; two congruence classes.
* `n = 6`: `R* = arctan 2`, inradius `π/3`; unique.
-/
module

public import NGonN3.Uniqueness
public meta import NGonN3.Uniqueness

@[expose] public section

namespace NGonN3

noncomputable section

open Real

lemma cn_three : cn 3 = 1 / 2 := by
  unfold cn; rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, cos_pi_div_three]

lemma cn_four : cn 4 = √2 / 2 := by
  unfold cn; rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, cos_pi_div_four]

lemma cn_five : cn 5 = (1 + √5) / 4 := by
  unfold cn; rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, cos_pi_div_five]

lemma cn_six : cn 6 = √3 / 2 := by
  unfold cn; rw [show ((6 : ℕ) : ℝ) = 6 by norm_num, cos_pi_div_six]

/-! ### `n = 3` -/

theorem tauStar_three : tauStar 3 = 2 * √2 := by
  rw [tauStar_odd (n := 3) ⟨1, rfl⟩, cn_three]; norm_num; ring

theorem Rstar_three : Rstar 3 = arctan (2 * √2) := by unfold Rstar; rw [tauStar_three]

theorem Rstar_three_arccos : Rstar 3 = arccos (1 / 3) := by
  rw [Rstar_three, arccos_eq_arctan (by norm_num)]
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs : √(1 - (1 / 3 : ℝ) ^ 2) = 2 * √2 / 3 := by
    rw [show (1 : ℝ) - (1 / 3) ^ 2 = (2 * √2 / 3) ^ 2 by linear_combination (-4 / 9 : ℝ) * h2]
    exact sqrt_sq (by positivity)
  rw [hs]; ring_nf

/-! ### `n = 4` -/

theorem tauStar_four : tauStar 4 = √6 := by
  rw [tauStar_even (by norm_num) ⟨2, rfl⟩, cn_four]
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h6 : √6 = √2 * √3 := by rw [← sqrt_mul (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < √2 / 2 := by positivity
  rw [div_eq_iff hpos.ne', h6]
  linear_combination (-√3 / 2) * h2

theorem Rstar_four : Rstar 4 = arctan √6 := by unfold Rstar; rw [tauStar_four]

theorem Rstar_four_arccos : Rstar 4 = arccos (1 / √7) := by
  rw [Rstar_four, arccos_eq_arctan (by positivity)]
  congr 1
  rw [div_pow, one_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 7),
    show (1 : ℝ) - 1 / 7 = 6 / 7 by norm_num, div_div_eq_mul_div, div_one,
    ← sqrt_mul (by norm_num : (0 : ℝ) ≤ 6 / 7)]
  norm_num

/-! ### `n = 5` -/

theorem tauStar_five : tauStar 5 = 2 := by
  rw [tauStar_odd (n := 5) ⟨2, rfl⟩, cn_five]
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have hs : √(1 + 2 * ((1 + √5) / 4)) = (1 + √5) / 2 := by
    rw [show 1 + 2 * ((1 + √5) / 4) = ((1 + √5) / 2) ^ 2 by linear_combination (-1 / 4 : ℝ) * h5]
    exact sqrt_sq (by positivity)
  rw [hs]
  have : (0 : ℝ) < 1 + √5 := by positivity
  field_simp; ring

theorem Rstar_five : Rstar 5 = arctan 2 := by unfold Rstar; rw [tauStar_five]

/-! ### `n = 6` -/

theorem tauStar_six : tauStar 6 = 2 := by
  rw [tauStar_even (by norm_num) ⟨3, rfl⟩, cn_six]
  have : (0 : ℝ) < √3 := by positivity
  field_simp

theorem Rstar_six : Rstar 6 = arctan 2 := by unfold Rstar; rw [tauStar_six]

theorem inradius_Rstar_six : inradius 6 (Rstar 6) = π / 3 :=
  inradius_Rstar_even (by norm_num) ⟨3, rfl⟩

/-! ### Congruence classes for small `n` -/

/-- `n = 3`: exactly two congruence classes of optimal packings. -/
theorem n3_three_classes :
    (∀ pk : ThreeNGonPacking 3 (Rstar 3),
      pk.Congruent (modelA le_rfl) ∨ pk.Congruent (modelB le_rfl)) ∧
      ¬ (modelA (n := 3) le_rfl).Congruent (modelB le_rfl) :=
  ⟨n3_classes le_rfl, n3_odd_A_not_congr_B le_rfl ⟨1, rfl⟩⟩

/-- `n = 4`: the optimal packing is unique. -/
theorem n3_four_unique (pk : ThreeNGonPacking 4 (Rstar 4)) :
    pk.Congruent (modelA (by norm_num)) :=
  n3_even_unique _ ⟨2, rfl⟩ pk

/-- `n = 5`: exactly two congruence classes of optimal packings. -/
theorem n3_five_classes :
    (∀ pk : ThreeNGonPacking 5 (Rstar 5),
      pk.Congruent (modelA (by norm_num)) ∨ pk.Congruent (modelB (by norm_num))) ∧
      ¬ (modelA (n := 5) (by norm_num)).Congruent (modelB (by norm_num)) :=
  ⟨n3_classes _, n3_odd_A_not_congr_B _ ⟨2, rfl⟩⟩

/-- `n = 6`: the optimal packing is unique. -/
theorem n3_six_unique (pk : ThreeNGonPacking 6 (Rstar 6)) :
    pk.Congruent (modelA (by norm_num)) :=
  n3_even_unique _ ⟨3, rfl⟩ pk

end

end NGonN3
