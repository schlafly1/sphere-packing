/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5F64.Proof.Ops
/-!
# Floor / ceiling division by a positive `Int64` (`fdiv`, `cdiv`) and `divInt`
-/
set_option autoImplicit false

namespace N5F64
open Iv

lemma ne_iff {x y : Int64} : (x != y) = true ↔ x.toInt ≠ y.toInt := by
  rw [bne_iff_ne, ne_eq, ne_eq, Int64.toInt_inj]

/-- `fdiv a d = ⌊a / d⌋` exactly, for `|a| ≤ 2B` (e.g. a sum of two ends) and `d > 0` -/
theorem fdiv_toInt_w {a d : Int64} (ha : -(2 * Bz) ≤ a.toInt ∧ a.toInt ≤ 2 * Bz) (hd : 0 < d.toInt) :
    (fdiv a d).toInt = a.toInt / d.toInt := by
  have hdb : d.toInt ≤ 2 ^ 63 - 1 := by have := Int64.toInt_le d; rw [Int64.toInt_maxValue] at this; exact this
  set t := a.toInt.tdiv d.toInt with ht
  have tb : t.natAbs ≤ a.toInt.natAbs := Int.natAbs_tdiv_le_natAbs _ _
  have hq : (a / d).toInt = t := by rw [Int64.toInt_div]; apply bmod64 <;> omega
  -- `t * d` is within `|a|`
  have tdl : t.natAbs * d.toInt.natAbs ≤ a.toInt.natAbs := by
    rw [ht, Int.natAbs_tdiv]; exact Nat.div_mul_le_self _ _
  have tdb : -2 ^ 63 ≤ t * d.toInt ∧ t * d.toInt < 2 ^ 63 := by
    have : (t * d.toInt).natAbs ≤ a.toInt.natAbs := by rw [Int.natAbs_mul]; exact tdl
    omega
  have hqd : (a / d * d).toInt = t * d.toInt := by
    rw [Int64.toInt_mul, hq]; exact bmod64 tdb.1 tdb.2
  have hq1 : (a / d - 1).toInt = t - 1 := by
    rw [Int64.toInt_sub, hq]; have : (1 : Int64).toInt = 1 := by decide
    rw [this]; apply bmod64 <;> omega
  -- the Int facts
  have key : ∀ r : Int, r * d.toInt ≤ a.toInt → a.toInt < (r + 1) * d.toInt → a.toInt / d.toInt = r := by
    intro r h1 h2
    have := (Int.ediv_emod_unique (a := a.toInt) (r := a.toInt - d.toInt * r) (q := r) hd).mpr
      ⟨by ring, by nlinarith, by nlinarith⟩
    exact this.1
  unfold fdiv
  simp only []
  split_ifs with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq, ne_iff, lt_iff, zero_toInt, hqd] at hc
    rw [hq1]
    obtain ⟨hneg, hne⟩ := hc
    set u := (-a.toInt) / d.toInt with hu
    have hu1 : u * d.toInt ≤ -a.toInt := Int.ediv_mul_le _ (ne_of_gt hd)
    have hu2 : -a.toInt < (u + 1) * d.toInt := Int.lt_ediv_add_one_mul_self _ hd
    have et : t = -u := by
      rw [ht, show a.toInt = -(-a.toInt) by ring, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    rw [et] at hne ⊢
    symm; apply key
    · have : (-u - 1 + 0) * d.toInt = -(u * d.toInt) - d.toInt := by ring
      nlinarith
    · have : (-u - 1 + 1) * d.toInt = -(u * d.toInt) := by ring
      have hne' : -u * d.toInt ≠ a.toInt := hne
      have : -u * d.toInt = -(u * d.toInt) := by ring
      rcases lt_or_gt_of_ne hne' with h | h <;> nlinarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq, ne_iff, lt_iff, zero_toInt, hqd, not_and, not_not] at hc
    rw [hq]
    by_cases hneg : a.toInt < 0
    · have e := hc hneg
      symm; apply key
      · rw [e]
      · rw [add_mul, e]; omega
    · have et : t = a.toInt / d.toInt := by rw [ht, Int.tdiv_eq_ediv_of_nonneg (by omega)]
      rw [et]

/-- `fdiv a d = ⌊a / d⌋` exactly, for `a` in range and `d > 0` -/
theorem fdiv_toInt {a d : Int64} (ha : Bd a) (hd : 0 < d.toInt) : (fdiv a d).toInt = a.toInt / d.toInt :=
  fdiv_toInt_w (by unfold Bd at ha; omega) hd

/-- `cdiv a d = ⌈a / d⌉` exactly -/
theorem cdiv_toInt {a d : Int64} (ha : Bd a) (hd : 0 < d.toInt) :
    (cdiv a d).toInt = -((-a.toInt) / d.toInt) := by
  unfold cdiv
  have hna := bd_neg ha
  have e := fdiv_toInt hna hd
  rw [toInt_neg_of ha] at e
  have hb : Bd (fdiv (0 - a) d) := by
    unfold Bd at hna ⊢; rw [e]; rw [toInt_neg_of ha] at hna
    constructor
    · have := Int.ediv_mul_le (-a.toInt) (ne_of_gt hd)
      have := Int.lt_ediv_add_one_mul_self (-a.toInt) hd
      by_contra hc
      nlinarith
    · have := Int.ediv_mul_le (-a.toInt) (ne_of_gt hd)
      have := Int.lt_ediv_add_one_mul_self (-a.toInt) hd
      by_contra hc
      nlinarith
  rw [toInt_neg_of hb, e]

lemma bd_fdiv {a d : Int64} (ha : Bd a) (hd : 0 < d.toInt) : Bd (fdiv a d) := by
  have e := fdiv_toInt ha hd
  unfold Bd at ha ⊢; rw [e]
  have := Int.ediv_mul_le a.toInt (ne_of_gt hd)
  have := Int.lt_ediv_add_one_mul_self a.toInt hd
  constructor <;> by_contra hc <;> nlinarith

lemma bd_cdiv {a d : Int64} (ha : Bd a) (hd : 0 < d.toInt) : Bd (cdiv a d) := by
  have e := cdiv_toInt ha hd
  unfold Bd at ha ⊢; rw [e]
  have := Int.ediv_mul_le (-a.toInt) (ne_of_gt hd)
  have := Int.lt_ediv_add_one_mul_self (-a.toInt) hd
  constructor <;> by_contra hc <;> nlinarith

/-- real reading: `R (fdiv a d) ≤ R a / d` -/
lemma R_fdiv_le {a d : Int64} (ha : Bd a) (hd : 0 < d.toInt) : R (fdiv a d) ≤ R a / d.toInt := by
  rw [R_of (fdiv_toInt ha hd)]; unfold R
  have h1 := Int.ediv_mul_le a.toInt (ne_of_gt hd)
  have h1' : ((a.toInt / d.toInt : Int) : ℝ) * d.toInt ≤ a.toInt := by exact_mod_cast h1
  have hd' : (0 : ℝ) < d.toInt := by exact_mod_cast hd
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma le_R_cdiv {a d : Int64} (ha : Bd a) (hd : 0 < d.toInt) : R a / d.toInt ≤ R (cdiv a d) := by
  rw [R_of (cdiv_toInt ha hd)]; unfold R
  have h1 := Int.ediv_mul_le (-a.toInt) (ne_of_gt hd)
  have h1' : (((-a.toInt) / d.toInt : Int) : ℝ) * d.toInt ≤ -a.toInt := by exact_mod_cast h1
  have hd' : (0 : ℝ) < d.toInt := by exact_mod_cast hd
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

namespace Iv

theorem mem_divInt {I : Iv} {x : ℝ} (hx : I.Mem x) {d : Int64} (hd : 0 < d.toInt) :
    (divInt I d).Mem (x / d.toInt) := by
  obtain ⟨bl, bh, lx, hx'⟩ := hx
  have hd' : (0 : ℝ) < d.toInt := by exact_mod_cast hd
  unfold divInt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only
  · split_ifs
    · exact bd_negB
    · exact bd_fdiv bl hd
  · split_ifs
    · exact bd_B
    · exact bd_cdiv bh hd
  · split_ifs with h
    · left; rw [negB_toInt]
    · rw [le_iff, negB_toInt] at h
      right; exact (R_fdiv_le bl hd).trans (div_le_div_of_nonneg_right (lx.resolve_left h) hd'.le)
  · split_ifs with h
    · left; rw [B_toInt]
    · rw [le_iff, B_toInt] at h
      right; exact (div_le_div_of_nonneg_right (hx'.resolve_left h) hd'.le).trans (le_R_cdiv bh hd)

end Iv
end N5F64
