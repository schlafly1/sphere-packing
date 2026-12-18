/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.Basic

/-! # Four squares, exact optimality: shrinking

Shrinking every square about its centre keeps a packing a packing (`FourSquares.IsPacking4.shrink`).
Here this is put in terms of circumradii:

* `packing_mono`: a packing at circumradius `R` is a packing at every `R' ∈ (0, R]` (same centres and
  frames);
* `packing_at_of_le_circumradius`: a packing with parameters `(s, t)` is a packing at every
  `R ∈ (0, circumradius s t]`, `R < π/2`.

So a packing at any `R ≥ R*` gives, with the same centres and frames, a packing at `R_d < R*` (where the
global certificate applies) and at `R*` (where the local certificate applies).  Everything here is
proved (standard axioms only). -/

namespace FourSqExact

open Real SphereTriangles SquaresN3 FourSquares

lemma sqrt_two_pos' : (0 : ℝ) < √2 := sqrt_pos.2 (by norm_num)

/-- `tan` is monotone on `(-π/2, π/2)` (non-strict form). -/
lemma tan_le_tan {x y : ℝ} (hx : -(π / 2) < x) (hy : y < π / 2) (hxy : x ≤ y) : tan x ≤ tan y := by
  rcases hxy.lt_or_eq with h | h
  · exact (tan_lt_tan_of_lt_of_lt_pi_div_two hx hy h).le
  · rw [h]

/-- The inradius ratio is monotone in `R`: `s(R') t(R) ≤ s(R) t(R')` for `R' ≤ R`. -/
lemma shrink_ratio {R R' : ℝ} (h0 : 0 < R') (hle : R' ≤ R) (h1 : R < π / 2) :
    sOf R' * tOf R ≤ sOf R * tOf R' := by
  rw [sOf_eq, sOf_eq]
  have htan : tan R' ≤ tan R := tan_le_tan (by linarith [pi_pos]) h1 hle
  have hd : tan R' / √2 ≤ tan R / √2 := div_le_div_of_nonneg_right htan sqrt_two_pos'.le
  have hp : 0 ≤ tOf R' * tOf R := (mul_pos (tOf_pos R') (tOf_pos R)).le
  nlinarith [mul_le_mul_of_nonneg_left hd hp]

/-- **Monotonicity.** A packing at circumradius `R` is a packing at every smaller `R' > 0`. -/
theorem packing_mono {R R' : ℝ} (h0 : 0 < R') (hle : R' ≤ R) (h1 : R < π / 2)
    {Q : Fin 4 → RegSquare} (hQ : Packing4At R Q) : Packing4At R' Q :=
  IsPacking4.shrink (sOf_pos (h0.trans_le hle) h1) (sOf_pos h0 (hle.trans_lt h1))
    (tOf_pos R).le (tOf_pos R').le (shrink_ratio h0 hle h1) hQ

/-- From `R ≤ circumradius s t` to `tan R · t ≤ √2 · s` (`FourSquares.tan_le_of_RT_le` with a general
    `R ∈ (0, π/2)` in place of `R_T`). -/
lemma tan_le_of_le_circumradius {R s t : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2) (hs : 0 < s)
    (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1) (h : R ≤ circumradius s t) :
    tan R * t ≤ √2 * s := by
  unfold circumradius at h
  set q := √(1 + s ^ 2)
  have hq0 : 0 < q := sqrt_pos.2 (by positivity)
  have hqq : q ^ 2 = 1 + s ^ 2 := sq_sqrt (by positivity)
  set c := t / q with hc
  have hc0 : 0 ≤ c := div_nonneg ht hq0.le
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one hq0]
    nlinarith [hqq, hst, hq0, sq_nonneg s, sq_nonneg (t - q)]
  have hC : c ≤ cos R := by
    have := cos_le_cos_of_nonneg_of_le_pi hR0.le (arccos_le_pi c) h
    rwa [cos_arccos (by linarith) hc1] at this
  have hcos : 0 < cos R := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hR1⟩
  have hsin : 0 ≤ sin R := sin_nonneg_of_nonneg_of_le_pi hR0.le (by linarith [pi_pos])
  rw [tan_eq_sin_div_cos, div_mul_eq_mul_div, div_le_iff₀ hcos]
  set C := cos R
  set S := sin R
  have hSC : S ^ 2 + C ^ 2 = 1 := sin_sq_add_cos_sq R
  have ht2 : t ^ 2 = c ^ 2 * (1 + s ^ 2) := by
    rw [hc, div_pow, hqq, div_mul_cancel₀ _ (by positivity : (1 : ℝ) + s ^ 2 ≠ 0)]
  have h22 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hsq : (S * t) ^ 2 ≤ (√2 * s * C) ^ 2 := by
    have hcC : c ^ 2 ≤ C ^ 2 := by nlinarith
    have e1 : (S * t) ^ 2 = (1 - C ^ 2) * c ^ 2 * (1 + s ^ 2) := by
      have hS2 : S ^ 2 = 1 - C ^ 2 := by linarith
      rw [mul_pow, ht2, hS2]; ring
    have e2 : (√2 * s * C) ^ 2 = (1 - c ^ 2) * (1 + s ^ 2) * C ^ 2 := by
      have : (1 - c ^ 2) * (1 + s ^ 2) = 2 * s ^ 2 := by nlinarith [ht2, hst]
      rw [mul_pow, mul_pow, h22]
      linear_combination (-C ^ 2) * this
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left hcC (by positivity : (0 : ℝ) ≤ 1 + s ^ 2)
    nlinarith [this]
  have hA : 0 ≤ S * t := mul_nonneg hsin ht
  have hB : 0 ≤ √2 * s * C := by have := sqrt_two_pos'; positivity
  have := sqrt_le_sqrt hsq
  rwa [sqrt_sq hA, sqrt_sq hB] at this

/-- A packing with inradius parameters `(s, t)` is a packing at every circumradius
    `R ∈ (0, π/2)` with `R ≤ circumradius s t` (same centres and frames). -/
theorem packing_at_of_le_circumradius {R s t : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2) (hs : 0 < s)
    (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1) (h : R ≤ circumradius s t)
    {Q : Fin 4 → RegSquare} (hQ : IsPacking4 s t Q) : Packing4At R Q := by
  have hT := tan_le_of_le_circumradius hR0 hR1 hs ht hst h
  refine hQ.shrink hs (sOf_pos hR0 hR1) ht (tOf_pos R).le ?_
  -- s(R) t = t(R) (tan R / √2) t ≤ t(R) s
  rw [sOf_eq]
  have h2 : tan R * t / √2 ≤ s := by rw [div_le_iff₀ sqrt_two_pos']; linarith
  have : tOf R * (tan R / √2) * t = tOf R * (tan R * t / √2) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h2 (tOf_pos R).le
  linarith [mul_comm s (tOf R)]

/-- The circumradius of a square with `t ≥ 0` is at most `π/2`. -/
lemma circumradius_le_pi_div_two {s t : ℝ} (ht : 0 ≤ t) : circumradius s t ≤ π / 2 := by
  unfold circumradius
  exact arccos_le_pi_div_two.2 (div_nonneg ht (sqrt_nonneg _))

end FourSqExact
