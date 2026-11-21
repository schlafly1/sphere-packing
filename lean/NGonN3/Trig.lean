/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Elementary trigonometric facts about the angles `j π / N` (`j ∈ ℤ`), used for the vertex and
edge-normal inner products of a regular spherical `n`-gon.

* `cos_int_reduce`: `cos(jπ/N) = cos(tπ/N)` for some `0 ≤ t ≤ N` with `j ≡ ±t (mod 2N)`.
* `cos_odd_le`: for odd `j`, `cos(jπ/N) ≤ cos(π/N)` (convexity of the regular polygon).
* `cos_two_mul_ge`: `cos(2πd/N) ≥ cos(2π⌊N/2⌋/N)`, with equality only if `d ≡ ±⌊N/2⌋ (mod N)`
  (`eq_of_cos_two_mul_eq`).
* `cos_two_mul_lt_one`: `cos(2πd/N) < 1` unless `N ∣ d`.
-/
module

public import NGonN3.Basic
public meta import NGonN3.Basic

@[expose] public section

namespace NGonN3

open Real

lemma cos_int_reduce (N : ℕ) (hN : 0 < N) (j : ℤ) :
    ∃ (t : ℕ) (q : ℤ), t ≤ N ∧ (j = 2 * (N * q) + t ∨ j = 2 * (N * q) - t) ∧
      cos (j * π / N) = cos (t * π / N) := by
  have hN' : (0 : ℤ) < 2 * N := by positivity
  have hr0 : 0 ≤ j % (2 * N) := Int.emod_nonneg _ hN'.ne'
  have hr1 : j % (2 * N) < 2 * N := Int.emod_lt_of_pos _ hN'
  have hj : j = 2 * N * (j / (2 * N)) + j % (2 * N) := (Int.mul_ediv_add_emod j (2 * N)).symm
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have hcos : cos (j * π / N) = cos ((j % (2 * N) : ℤ) * π / N) := by
    have : (j : ℝ) * π / N = ((j % (2 * N) : ℤ) : ℝ) * π / N + ((j / (2 * N) : ℤ) : ℝ) * (2 * π) := by
      conv_lhs => rw [hj]
      push_cast; field_simp; ring
    rw [this, cos_add_int_mul_two_pi]
  rcases le_or_gt (j % (2 * N)) N with hle | hlt
  · refine ⟨(j % (2 * N)).toNat, j / (2 * N), by omega, Or.inl ?_, ?_⟩
    · rw [Int.toNat_of_nonneg hr0]; conv_lhs => rw [hj]
      ring
    · rw [hcos]; congr 3; exact_mod_cast (Int.toNat_of_nonneg hr0).symm
  · refine ⟨(2 * N - j % (2 * N)).toNat, j / (2 * N) + 1, by omega, Or.inr ?_, ?_⟩
    · rw [Int.toNat_of_nonneg (by omega)]; conv_lhs => rw [hj]
      ring
    · rw [hcos]
      have ht : (((2 * N - j % (2 * N)).toNat : ℕ) : ℝ) = 2 * N - ((j % (2 * N) : ℤ) : ℝ) := by
        have : (((2 * N - j % (2 * N)).toNat : ℕ) : ℤ) = 2 * N - j % (2 * N) :=
          Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [ht]
      have : (2 * (N : ℝ) - ((j % (2 * N) : ℤ) : ℝ)) * π / N =
          2 * π - ((j % (2 * N) : ℤ) : ℝ) * π / N := by
        field_simp
      rw [this, cos_two_pi_sub]

/-- For odd `j`, `cos(jπ/N) ≤ cos(π/N)`. -/
lemma cos_odd_le (N : ℕ) (hN : 0 < N) (j : ℤ) (hj : Odd j) :
    cos (j * π / N) ≤ cos (π / N) := by
  obtain ⟨t, q, ht, hjt, hc⟩ := cos_int_reduce N hN j
  rw [hc]
  have ht1 : 1 ≤ t := by
    obtain ⟨w, hw⟩ := hj
    generalize N * q = z at hjt
    omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  apply cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · rw [div_le_iff₀ hNr]; have : (t : ℝ) ≤ N := by exact_mod_cast ht
    nlinarith [pi_pos]
  · rw [div_le_div_iff_of_pos_right hNr]; have : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    nlinarith [pi_pos]

/-- `cos(2πd/N) ≥ cos(2π⌊N/2⌋/N)` for every integer `d`. -/
lemma cos_two_mul_ge (N : ℕ) (hN : 0 < N) (d : ℤ) :
    cos (2 * π * (N / 2 : ℕ) / N) ≤ cos (2 * π * d / N) := by
  obtain ⟨t, q, ht, hjt, hc⟩ := cos_int_reduce N hN (2 * d)
  have e : 2 * π * (d : ℝ) / N = ((2 * d : ℤ) : ℝ) * π / N := by push_cast; ring
  rw [e, hc]
  have ht2 : t ≤ 2 * (N / 2) := by
    generalize N * q = z at hjt
    omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : ((2 * (N / 2) : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.mul_div_le N 2)
  apply cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · rw [div_le_iff₀ hNr]; push_cast at hm; nlinarith [pi_pos]
  · rw [div_le_div_iff_of_pos_right hNr]
    have : (t : ℝ) ≤ ((2 * (N / 2) : ℕ) : ℝ) := by exact_mod_cast ht2
    push_cast at this; nlinarith [pi_pos]

/-- Equality in `cos_two_mul_ge` forces `d ≡ ±⌊N/2⌋ (mod N)`. -/
lemma eq_of_cos_two_mul_eq (N : ℕ) (hN : 0 < N) (d : ℤ)
    (h : cos (2 * π * d / N) = cos (2 * π * (N / 2 : ℕ) / N)) :
    ∃ q : ℤ, d = N * q + (N / 2 : ℕ) ∨ d = N * q - (N / 2 : ℕ) := by
  obtain ⟨t, q, ht, hjt, hc⟩ := cos_int_reduce N hN (2 * d)
  have e : 2 * π * (d : ℝ) / N = ((2 * d : ℤ) : ℝ) * π / N := by push_cast; ring
  rw [e, hc] at h
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : ((2 * (N / 2) : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.mul_div_le N 2)
  push_cast at hm
  have hinj := injOn_cos (x₁ := t * π / N) (x₂ := 2 * π * ((N / 2 : ℕ) : ℝ) / N)
    ⟨by positivity, by
      rw [div_le_iff₀ hNr]; have : (t : ℝ) ≤ N := by exact_mod_cast ht
      nlinarith [pi_pos]⟩
    ⟨by positivity, by rw [div_le_iff₀ hNr]; nlinarith [pi_pos]⟩ h
  have htm : (t : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) := by
    field_simp at hinj
    have := pi_pos
    nlinarith
  have htm' : t = 2 * (N / 2) := by exact_mod_cast htm
  refine ⟨q, ?_⟩
  rcases hjt with h1 | h1
  · left; push_cast [htm'] at h1 ⊢; linarith
  · right; push_cast [htm'] at h1 ⊢; linarith

/-- `cos(2πd/N) < 1` unless `N ∣ d`. -/
lemma cos_two_mul_lt_one (N : ℕ) (hN : 0 < N) (d : ℤ) (hd : ¬ (N : ℤ) ∣ d) :
    cos (2 * π * d / N) < 1 := by
  obtain ⟨t, q, ht, hjt, hc⟩ := cos_int_reduce N hN (2 * d)
  have e : 2 * π * (d : ℝ) / N = ((2 * d : ℤ) : ℝ) * π / N := by push_cast; ring
  rw [e, hc]
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hd
    refine ⟨q, ?_⟩
    rcases hjt with h1 | h1 <;> push_cast at h1 <;> linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← cos_zero]
  apply cos_lt_cos_of_nonneg_of_le_pi le_rfl
  · rw [div_le_iff₀ hNr]; have : (t : ℝ) ≤ N := by exact_mod_cast ht
    nlinarith [pi_pos]
  · have : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht0
    positivity

/-- `sin(2p) + sin(2q) - sin(2p + 2q) = 4 sin p sin q sin(p + q)`. -/
lemma sin_add_sin_sub_sin (p q : ℝ) :
    sin (2 * p) + sin (2 * q) - sin (2 * p + 2 * q) = 4 * sin p * sin q * sin (p + q) := by
  rw [sin_two_mul, sin_two_mul, sin_add, sin_two_mul, sin_two_mul, cos_two_mul, cos_two_mul,
    sin_add]
  have hp := sin_sq_add_cos_sq p
  have hq := sin_sq_add_cos_sq q
  linear_combination (-4 * sin p * cos p) * hq + (-4 * sin q * cos q) * hp

end NGonN3
