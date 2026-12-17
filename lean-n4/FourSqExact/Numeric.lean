/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Four squares, exact optimality: `R_d < R*`

`R* = arctan √(1 + √5)` and `R_d = 4789308093465276 / 2⁵²` differ by about `10⁻¹⁰`.  With the rational
`c = 1361530571121 / 5000000000000 ≈ tan(R*/4)`:

* `R_d < 4 S`, where `S` is the sum of the first ten terms of the arctan series at `c`; an alternating
  series with decreasing terms, so `S ≤ arctan c` (`Antitone.alternating_series_le_tendsto`);
* `4 arctan c = arctan e` for the rational `e` given by two doublings (`Real.arctan_add`);
* `e < √(1 + √5)` (exact rational comparisons), so `arctan e < R*`.

Pure Mathlib; standard axioms only. -/

namespace FourSqExact

open Real Filter Topology Finset

/-- **`R_d < R*`.** -/
theorem Rd_lt_Rstar : Rd < Rstar := by
  set c : ℝ := 1361530571121 / 5000000000000 with hc
  have hc0 : 0 ≤ c := by rw [hc]; norm_num
  have hc1 : c < 1 := by rw [hc]; norm_num
  have hs := Real.hasSum_arctan (x := c) (by rw [Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc1)
  set f : ℕ → ℝ := fun n => c ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) with hf
  have hfa : Antitone f := by
    apply antitone_nat_of_succ_le
    intro n
    simp only [hf]
    have hp : 0 ≤ c ^ (2 * n + 1) := pow_nonneg hc0 _
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    have e : c ^ (2 * (n + 1) + 1) = c ^ (2 * n + 1) * c ^ 2 := by ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have := mul_le_mul_of_nonneg_left hc2 hp
    nlinarith
  have hfl : Tendsto (fun n => ∑ i ∈ range n, (-1) ^ i * f i) atTop (𝓝 (arctan c)) := by
    have e : (fun n => ∑ i ∈ range n, (-1) ^ i * f i) =
        fun n => ∑ i ∈ range n, (-1) ^ i * c ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
      funext n; congr 1; funext i; simp only [hf]; ring
    rw [e]; exact hs.tendsto_sum_nat
  have hlow := hfa.alternating_series_le_tendsto hfl 5
  have hRS : Rd < 4 * ∑ i ∈ range (2 * 5), (-1) ^ i * f i := by
    simp only [hf, hc, Rd]
    norm_num [Finset.sum_range_succ]
  -- 4 arctan c = arctan e
  have hd : arctan c + arctan c = arctan ((c + c) / (1 - c * c)) :=
    arctan_add (by rw [hc]; norm_num)
  set d : ℝ := (c + c) / (1 - c * c) with hdd
  have he : arctan d + arctan d = arctan ((d + d) / (1 - d * d)) :=
    arctan_add (by rw [hdd, hc]; norm_num)
  set e : ℝ := (d + d) / (1 - d * d) with hee
  have he0 : 0 ≤ e := by rw [hee, hdd, hc]; norm_num
  have he1 : 0 ≤ e ^ 2 - 1 := by rw [hee, hdd, hc]; norm_num
  have he2 : (e ^ 2 - 1) ^ 2 < 5 := by rw [hee, hdd, hc]; norm_num
  have hlt : e < √(1 + √5) := by
    rw [Real.lt_sqrt he0]
    have : e ^ 2 - 1 < √5 := by rw [Real.lt_sqrt he1]; exact he2
    linarith
  have hE : arctan e < Rstar := by
    unfold Rstar FourSquares.R0
    exact arctan_lt_arctan_iff.2 hlt
  linarith

end FourSqExact
