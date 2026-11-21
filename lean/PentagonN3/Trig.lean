/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The exact constants `cx k`, `sy k` used for the vertices of a regular pentagon are
`cos(2πk/5)` and `sin(2πk/5)`.
-/
module

public import PentagonN3.Pentagon
public meta import PentagonN3.Pentagon

@[expose] public section

namespace PentagonN3

open Fin.CommRing

noncomputable section

lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = c1 := by
  have h : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five, c1]
  have := sqrt5_sq; unfold sqrt5 at this
  unfold sqrt5; linear_combination (1 / 8) * this

lemma sin_two_pi_div_five : Real.sin (2 * Real.pi / 5) = s1 := by
  have hpos : 0 < Real.sin (2 * Real.pi / 5) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
  have hsq : Real.sin (2 * Real.pi / 5) ^ 2 = s1 ^ 2 := by
    rw [Real.sin_sq, cos_two_pi_div_five, s1_sq, c1]
    linear_combination (-1 / 16) * sqrt5_sq
  have := s1_pos
  nlinarith [sq_nonneg (Real.sin (2 * Real.pi / 5) - s1), sq_nonneg (Real.sin (2 * Real.pi / 5) + s1)]

lemma cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = c2 := by
  have h : 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) := by ring
  rw [h, Real.cos_two_mul, cos_two_pi_div_five, c1, c2]
  linear_combination (1 / 8) * sqrt5_sq

lemma sin_four_pi_div_five : Real.sin (4 * Real.pi / 5) = s2 := by
  have h : 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) := by ring
  rw [h, Real.sin_two_mul, cos_two_pi_div_five, sin_two_pi_div_five, s2]

/-- `cx k = cos(2πk/5)`. -/
theorem cx_eq_cos (k : Fin 5) : cx k = Real.cos (2 * Real.pi * (k : ℕ) / 5) := by
  induction k using fin5_cases
  · simp
  · simp only [cx1, Fin.isValue, Fin.val_one, Nat.cast_one, mul_one]
    exact cos_two_pi_div_five.symm
  · simp only [cx2, Fin.isValue, Fin.val_two, Nat.cast_ofNat]
    rw [show 2 * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring, cos_four_pi_div_five]
  · rw [cx3, show ((3 : Fin 5) : ℕ) = 3 from rfl,
      show 2 * Real.pi * ((3 : ℕ) : ℝ) / 5 = 2 * Real.pi - 4 * Real.pi / 5 by push_cast; ring,
      Real.cos_two_pi_sub, cos_four_pi_div_five]
  · rw [cx4, show ((4 : Fin 5) : ℕ) = 4 from rfl,
      show 2 * Real.pi * ((4 : ℕ) : ℝ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 by push_cast; ring,
      Real.cos_two_pi_sub, cos_two_pi_div_five]

/-- `sy k = sin(2πk/5)`. -/
theorem sy_eq_sin (k : Fin 5) : sy k = Real.sin (2 * Real.pi * (k : ℕ) / 5) := by
  induction k using fin5_cases
  · simp
  · simp only [sy1, Fin.isValue, Fin.val_one, Nat.cast_one, mul_one]
    exact sin_two_pi_div_five.symm
  · simp only [sy2, Fin.isValue, Fin.val_two, Nat.cast_ofNat]
    rw [show 2 * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring, sin_four_pi_div_five]
  · rw [sy3, show ((3 : Fin 5) : ℕ) = 3 from rfl,
      show 2 * Real.pi * ((3 : ℕ) : ℝ) / 5 = 2 * Real.pi - 4 * Real.pi / 5 by push_cast; ring,
      Real.sin_two_pi_sub, sin_four_pi_div_five]
  · rw [sy4, show ((4 : Fin 5) : ℕ) = 4 from rfl,
      show 2 * Real.pi * ((4 : ℕ) : ℝ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 by push_cast; ring,
      Real.sin_two_pi_sub, sin_two_pi_div_five]

end

end PentagonN3
