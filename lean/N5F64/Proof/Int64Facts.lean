/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import N5F64.Comp
/-!
# `Int64` facts: exact `toInt` of the checker's machine operations inside the stored range `[-B, B]`
-/
set_option autoImplicit false

namespace N5F64
open Iv

/-- the saturation bound `2^62 - 1` as an integer -/
notation "Bz" => (4611686018427387903 : Int)

lemma S_toInt : S.toInt = 2 ^ 56 := by decide
lemma B_toInt : B.toInt = Bz := by decide
lemma negB_toInt : nB.toInt = -Bz := by decide
lemma zero_toInt : (0 : Int64).toInt = 0 := by decide

/-- an endpoint in the stored range `[-B, B]` -/
def Bd (a : Int64) : Prop := -Bz ≤ a.toInt ∧ a.toInt ≤ Bz

lemma bmod64 {n : Int} (h1 : -2 ^ 63 ≤ n) (h2 : n < 2 ^ 63) : n.bmod (2 ^ 64) = n := by
  apply Int.bmod_eq_of_le <;> norm_num <;> omega

lemma toInt_add_of {a b : Int64} (ha : Bd a) (hb : Bd b) : (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]; unfold Bd at *; apply bmod64 <;> omega

lemma toInt_sub_of {a b : Int64} (ha : Bd a) (hb : Bd b) : (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]; unfold Bd at *; apply bmod64 <;> omega

lemma toInt_neg_of {a : Int64} (ha : Bd a) : (0 - a).toInt = -a.toInt := by
  rw [Int64.toInt_sub, zero_toInt, Int.zero_sub]; unfold Bd at *; apply bmod64 <;> omega

lemma bd_neg {a : Int64} (ha : Bd a) : Bd (0 - a) := by
  have := toInt_neg_of ha; unfold Bd at *; omega

lemma le_iff {a b : Int64} : a ≤ b ↔ a.toInt ≤ b.toInt := Int64.le_iff_toInt_le
lemma lt_iff {a b : Int64} : a < b ↔ a.toInt < b.toInt := Int64.lt_iff_toInt_lt

lemma clamp_toInt (a : Int64) : (clamp a).toInt = max (-Bz) (min a.toInt Bz) := by
  unfold clamp
  split_ifs with h1 h2
  · rw [lt_iff, negB_toInt] at h1; rw [negB_toInt]; omega
  · rw [lt_iff, negB_toInt] at h1; rw [lt_iff, B_toInt] at h2; rw [B_toInt]; omega
  · rw [lt_iff, negB_toInt] at h1; rw [lt_iff, B_toInt] at h2; omega

lemma bd_clamp (a : Int64) : Bd (clamp a) := by
  have := clamp_toInt a; unfold Bd; omega

lemma bd_B : Bd B := by unfold Bd; rw [B_toInt]; omega
lemma bd_negB : Bd nB := by unfold Bd; rw [negB_toInt]; omega
lemma bd_zero : Bd 0 := by unfold Bd; rw [zero_toInt]; omega
lemma bd_S : Bd S := by unfold Bd; rw [S_toInt]; omega

lemma addLo_toInt {a b : Int64} (ha : Bd a) (hb : Bd b) :
    (addLo a b).toInt = if a.toInt ≤ -Bz ∨ b.toInt ≤ -Bz then -Bz else max (-Bz) (min (a.toInt + b.toInt) Bz) := by
  unfold addLo
  by_cases h : a.toInt ≤ -Bz ∨ b.toInt ≤ -Bz
  · have : (decide (a ≤ nB) || decide (b ≤ nB)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, le_iff, negB_toInt]; exact h
    rw [if_pos this, if_pos h, negB_toInt]
  · have : ¬ (decide (a ≤ nB) || decide (b ≤ nB)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, le_iff, negB_toInt]; exact h
    rw [if_neg this, if_neg h, clamp_toInt, toInt_add_of ha hb]

lemma addHi_toInt {a b : Int64} (ha : Bd a) (hb : Bd b) :
    (addHi a b).toInt = if Bz ≤ a.toInt ∨ Bz ≤ b.toInt then Bz else max (-Bz) (min (a.toInt + b.toInt) Bz) := by
  unfold addHi
  by_cases h : Bz ≤ a.toInt ∨ Bz ≤ b.toInt
  · have : (decide (B ≤ a) || decide (B ≤ b)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, le_iff, B_toInt]; exact h
    rw [if_pos this, if_pos h, B_toInt]
  · have : ¬ (decide (B ≤ a) || decide (B ≤ b)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, le_iff, B_toInt]; exact h
    rw [if_neg this, if_neg h, clamp_toInt, toInt_add_of ha hb]

lemma bd_addLo {a b : Int64} (ha : Bd a) (hb : Bd b) : Bd (addLo a b) := by
  have := addLo_toInt ha hb; unfold Bd; split_ifs at this <;> omega

lemma bd_addHi {a b : Int64} (ha : Bd a) (hb : Bd b) : Bd (addHi a b) := by
  have := addHi_toInt ha hb; unfold Bd; split_ifs at this <;> omega

end N5F64
