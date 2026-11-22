/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5F64.Proof.MulSh
/-!
# The directed products `fmulD`, `fmulU` (integer specifications)
-/
set_option autoImplicit false

namespace N5F64

lemma big_iff {a : Int64} : big a = true ↔ (a.toInt ≤ -Bz ∨ Bz ≤ a.toInt) := by
  unfold big; simp only [Bool.or_eq_true, decide_eq_true_eq, le_iff, negB_toInt, B_toInt]

lemma eq0_iff {a : Int64} : (a == 0) = true ↔ a.toInt = 0 := by
  rw [beq_iff_eq]; constructor
  · rintro rfl; rfl
  · intro h; exact Int64.toInt_inj.mp (by rw [h]; rfl)

lemma neg_iff {a b : Int64} (ha : a.toInt ≠ 0) (hb : b.toInt ≠ 0) :
    ((a < 0) != (b < 0)) = true ↔ a.toInt * b.toInt < 0 := by
  have e : ∀ x : Int64, (decide (x < 0)) = decide (x.toInt < 0) := fun x => by
    simp only [lt_iff, zero_toInt]
  rw [show ((a < 0) != (b < 0)) = (decide (a < 0) != decide (b < 0)) from rfl, e, e]
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
  · simp [h1, h2]; nlinarith
  · simp [h1, h2, not_lt.mpr h2.le]; nlinarith
  · simp [h1, h2, not_lt.mpr h1.le]; nlinarith
  · simp [not_lt.mpr h1.le, not_lt.mpr h2.le]; nlinarith

lemma uabs_toNat {a : Int64} (ha : Bd a) : (uabs a).toNat = a.toInt.natAbs := by
  unfold uabs
  split_ifs with h
  · rw [lt_iff, zero_toInt] at h
    have e := toInt_neg_of ha
    have h0 : (0 : Int64) ≤ 0 - a := by rw [le_iff, zero_toInt, e]; omega
    rw [Int64.toNat_toUInt64_of_le h0, ← Int64.toNat_toInt, e]; omega
  · rw [lt_iff, zero_toInt] at h
    have h0 : (0 : Int64) ≤ a := by rw [le_iff, zero_toInt]; omega
    rw [Int64.toNat_toUInt64_of_le h0, ← Int64.toNat_toInt]; omega

lemma toInt64_toInt_of {q : UInt64} (h : q.toNat < 2 ^ 63) : q.toInt64.toInt = q.toNat := by
  have : q.toInt64.toInt = q.toBitVec.toInt := rfl
  rw [this, BitVec.toInt_eq_toNat_of_lt (by have := h; simp only [UInt64.toNat_toBitVec]; omega)]; rfl

lemma thr_iff (q : UInt64) : q ≥ 0x3FFFFFFFFFFFFFFF ↔ 2 ^ 62 - 1 ≤ q.toNat := by
  rw [ge_iff_le, UInt64.le_iff_toNat_le]; rfl

/-- the facts used about a lower product -/
structure DSpec (a b r : Int64) : Prop where
  bd : Bd r
  le : r.toInt ≤ -Bz ∨ r.toInt * 2 ^ 56 ≤ a.toInt * b.toInt
  zero : (a.toInt = 0 ∨ b.toInt = 0) → r.toInt = 0
  inf : a.toInt * b.toInt < 0 → (a.toInt ≤ -Bz ∨ Bz ≤ a.toInt ∨ b.toInt ≤ -Bz ∨ Bz ≤ b.toInt) → r.toInt = -Bz

/-- the facts used about an upper product -/
structure USpec (a b r : Int64) : Prop where
  bd : Bd r
  ge : Bz ≤ r.toInt ∨ a.toInt * b.toInt ≤ r.toInt * 2 ^ 56
  zero : (a.toInt = 0 ∨ b.toInt = 0) → r.toInt = 0
  inf : 0 < a.toInt * b.toInt → (a.toInt ≤ -Bz ∨ Bz ≤ a.toInt ∨ b.toInt ≤ -Bz ∨ Bz ≤ b.toInt) → r.toInt = Bz

/-- the core: `mulsh` on the magnitudes, for factors of size `< B` -/
lemma core_spec {a b : Int64} (nba : ¬ (a.toInt ≤ -Bz ∨ Bz ≤ a.toInt))
    (nbb : ¬ (b.toInt ≤ -Bz ∨ Bz ≤ b.toInt)) (up : Bool) :
    let P := (a.toInt * b.toInt).natAbs
    ((mulsh (uabs a) (uabs b) up).toNat = if up then (P + (2 ^ 56 - 1)) / 2 ^ 56 else P / 2 ^ 56) ∨
      (2 ^ 62 ≤ (mulsh (uabs a) (uabs b) up).toNat ∧ 2 ^ 62 ≤ P / 2 ^ 56) := by
  intro P
  have ha : Bd a := by unfold Bd; omega
  have hb : Bd b := by unfold Bd; omega
  have h := mulsh_spec (uabs a) (uabs b) up (by rw [uabs_toNat ha]; omega) (by rw [uabs_toNat hb]; omega)
  rwa [uabs_toNat ha, uabs_toNat hb, ← Int.natAbs_mul] at h

/-- (no range hypothesis: a factor of size `≥ B`, e.g. a raw witness component, is handled by the `big` test) -/
theorem fmulD_spec (a b : Int64) : DSpec a b (fmulD a b) := by
  unfold fmulD
  by_cases hz : a.toInt = 0 ∨ b.toInt = 0
  · have : (a == 0 || b == 0) = true := by rw [Bool.or_eq_true, eq0_iff, eq0_iff]; exact hz
    rw [if_pos this]
    have hab : a.toInt * b.toInt = 0 := by rcases hz with h | h <;> simp [h]
    exact ⟨bd_zero, Or.inr (by rw [zero_toInt, hab]; norm_num), fun _ => zero_toInt,
      fun h => absurd h (by rw [hab]; exact lt_irrefl 0)⟩
  · have : ¬ (a == 0 || b == 0) = true := by rw [Bool.or_eq_true, eq0_iff, eq0_iff]; exact hz
    rw [if_neg this]
    simp only [not_or] at hz
    have hn := neg_iff hz.1 hz.2
    have hz' : ¬ (a.toInt = 0 ∨ b.toInt = 0) := by omega
    by_cases hbig : (big a || big b) = true
    · rw [if_pos hbig]
      by_cases hneg : ((a < 0) != (b < 0)) = true
      · rw [if_pos hneg]
        exact ⟨bd_negB, Or.inl (by rw [negB_toInt]), fun h => absurd h hz', fun _ _ => negB_toInt⟩
      · rw [if_neg hneg]; rw [hn] at hneg
        exact ⟨bd_zero, Or.inr (by rw [zero_toInt]; omega), fun h => absurd h hz', fun h => absurd h hneg⟩
    · rw [if_neg hbig]
      rw [Bool.or_eq_true, big_iff, big_iff] at hbig
      simp only [not_or] at hbig
      have nba : ¬ (a.toInt ≤ -Bz ∨ Bz ≤ a.toInt) := by omega
      have nbb : ¬ (b.toInt ≤ -Bz ∨ Bz ≤ b.toInt) := by omega
      have ninf : ¬ (a.toInt ≤ -Bz ∨ Bz ≤ a.toInt ∨ b.toInt ≤ -Bz ∨ Bz ≤ b.toInt) := by omega
      simp only []
      generalize hN : (decide (a < 0) != decide (b < 0)) = ng at hn ⊢
      cases ng with
      | true =>
        have hneg := hn.mp rfl
        rw [if_pos rfl]
        have hc := core_spec nba nbb true
        simp only [if_true] at hc
        by_cases ht : mulsh (uabs a) (uabs b) true ≥ 0x3FFFFFFFFFFFFFFF
        · rw [if_pos ht]
          exact ⟨bd_negB, Or.inl (by rw [negB_toInt]), fun h => absurd h hz', fun _ h => absurd h ninf⟩
        · rw [if_neg ht]; rw [thr_iff] at ht
          generalize hq : mulsh (uabs a) (uabs b) true = q at hc ht
          have hq63 : q.toNat < 2 ^ 63 := by omega
          have e : (0 - q.toInt64).toInt = -(q.toNat : Int) := by
            have := toInt64_toInt_of hq63
            rw [toInt_neg_of (by unfold Bd; omega), this]
          have hP : ((a.toInt * b.toInt).natAbs : Int) = -(a.toInt * b.toInt) := by omega
          refine ⟨by unfold Bd; rw [e]; omega, Or.inr ?_, fun h => absurd h hz', fun _ h => absurd h ninf⟩
          rw [e]
          rcases hc with hc | hc
          · rw [hc]
            have := Nat.div_mul_le_self ((a.toInt * b.toInt).natAbs + (2 ^ 56 - 1)) (2 ^ 56)
            have h2 := Nat.lt_div_mul_add (a := (a.toInt * b.toInt).natAbs + (2 ^ 56 - 1)) (b := 2 ^ 56)
              (by norm_num)
            omega
          · omega
      | false =>
        have hneg : ¬ a.toInt * b.toInt < 0 := fun h => Bool.false_ne_true (hn.mpr h)
        rw [if_neg Bool.false_ne_true]
        have hc := core_spec nba nbb false
        simp only [Bool.false_eq_true, if_false] at hc
        have hP : ((a.toInt * b.toInt).natAbs : Int) = a.toInt * b.toInt := by omega
        by_cases ht : mulsh (uabs a) (uabs b) false ≥ 0x3FFFFFFFFFFFFFFF
        · rw [if_pos ht]; rw [thr_iff] at ht
          refine ⟨bd_B, Or.inr ?_, fun h => absurd h hz', fun h => absurd h hneg⟩
          rw [B_toInt]
          have : 2 ^ 62 - 1 ≤ (a.toInt * b.toInt).natAbs / 2 ^ 56 := by omega
          have := Nat.div_mul_le_self (a.toInt * b.toInt).natAbs (2 ^ 56)
          omega
        · rw [if_neg ht]; rw [thr_iff] at ht
          generalize hq : mulsh (uabs a) (uabs b) false = q at hc ht
          have hq63 : q.toNat < 2 ^ 63 := by omega
          have e := toInt64_toInt_of hq63
          refine ⟨by unfold Bd; rw [e]; omega, Or.inr ?_, fun h => absurd h hz', fun h => absurd h hneg⟩
          rw [e]
          rcases hc with hc | hc
          · rw [hc]
            have := Nat.div_mul_le_self (a.toInt * b.toInt).natAbs (2 ^ 56)
            omega
          · omega

theorem fmulU_spec (a b : Int64) : USpec a b (fmulU a b) := by
  unfold fmulU
  by_cases hz : a.toInt = 0 ∨ b.toInt = 0
  · have : (a == 0 || b == 0) = true := by rw [Bool.or_eq_true, eq0_iff, eq0_iff]; exact hz
    rw [if_pos this]
    have hab : a.toInt * b.toInt = 0 := by rcases hz with h | h <;> simp [h]
    exact ⟨bd_zero, Or.inr (by rw [zero_toInt, hab]; norm_num), fun _ => zero_toInt,
      fun h => absurd h (by rw [hab]; exact lt_irrefl 0)⟩
  · have : ¬ (a == 0 || b == 0) = true := by rw [Bool.or_eq_true, eq0_iff, eq0_iff]; exact hz
    rw [if_neg this]
    simp only [not_or] at hz
    have hn := neg_iff hz.1 hz.2
    have hz' : ¬ (a.toInt = 0 ∨ b.toInt = 0) := by omega
    by_cases hbig : (big a || big b) = true
    · rw [if_pos hbig]
      by_cases hneg : ((a < 0) != (b < 0)) = true
      · rw [if_pos hneg]; rw [hn] at hneg
        exact ⟨bd_zero, Or.inr (by rw [zero_toInt]; omega), fun h => absurd h hz', fun h => absurd h (by omega)⟩
      · rw [if_neg hneg]
        exact ⟨bd_B, Or.inl (by rw [B_toInt]), fun h => absurd h hz', fun _ _ => B_toInt⟩
    · rw [if_neg hbig]
      rw [Bool.or_eq_true, big_iff, big_iff] at hbig
      simp only [not_or] at hbig
      have nba : ¬ (a.toInt ≤ -Bz ∨ Bz ≤ a.toInt) := by omega
      have nbb : ¬ (b.toInt ≤ -Bz ∨ Bz ≤ b.toInt) := by omega
      have ninf : ¬ (a.toInt ≤ -Bz ∨ Bz ≤ a.toInt ∨ b.toInt ≤ -Bz ∨ Bz ≤ b.toInt) := by omega
      simp only []
      generalize hN : (decide (a < 0) != decide (b < 0)) = ng at hn ⊢
      cases ng with
      | true =>
        have hneg := hn.mp rfl
        rw [if_pos rfl]
        have hc := core_spec nba nbb false
        simp only [Bool.false_eq_true, if_false] at hc
        have hP : ((a.toInt * b.toInt).natAbs : Int) = -(a.toInt * b.toInt) := by omega
        by_cases ht : mulsh (uabs a) (uabs b) (!true) ≥ 0x3FFFFFFFFFFFFFFF
        · rw [if_pos ht]; rw [thr_iff] at ht
          refine ⟨bd_negB, Or.inr ?_, fun h => absurd h hz', fun h => absurd h (by omega)⟩
          rw [negB_toInt]
          have : 2 ^ 62 - 1 ≤ (a.toInt * b.toInt).natAbs / 2 ^ 56 := by
            simp only [Bool.not_true] at ht; omega
          have := Nat.div_mul_le_self (a.toInt * b.toInt).natAbs (2 ^ 56)
          omega
        · rw [if_neg ht]; rw [thr_iff] at ht
          simp only [Bool.not_true] at ht ⊢
          generalize hq : mulsh (uabs a) (uabs b) false = q at hc ht
          have hq63 : q.toNat < 2 ^ 63 := by omega
          have e : (0 - q.toInt64).toInt = -(q.toNat : Int) := by
            have := toInt64_toInt_of hq63
            rw [toInt_neg_of (by unfold Bd; omega), this]
          refine ⟨by unfold Bd; rw [e]; omega, Or.inr ?_, fun h => absurd h hz', fun h => absurd h (by omega)⟩
          rw [e]
          rcases hc with hc | hc
          · rw [hc]
            have := Nat.div_mul_le_self (a.toInt * b.toInt).natAbs (2 ^ 56)
            omega
          · omega
      | false =>
        have hneg : ¬ a.toInt * b.toInt < 0 := fun h => Bool.false_ne_true (hn.mpr h)
        rw [if_neg Bool.false_ne_true]
        have hc := core_spec nba nbb true
        simp only [if_true] at hc
        have hP : ((a.toInt * b.toInt).natAbs : Int) = a.toInt * b.toInt := by omega
        simp only [Bool.not_false]
        by_cases ht : mulsh (uabs a) (uabs b) true ≥ 0x3FFFFFFFFFFFFFFF
        · rw [if_pos ht]
          exact ⟨bd_B, Or.inl (by rw [B_toInt]), fun h => absurd h hz', fun _ h => absurd h ninf⟩
        · rw [if_neg ht]; rw [thr_iff] at ht
          generalize hq : mulsh (uabs a) (uabs b) true = q at hc ht
          have hq63 : q.toNat < 2 ^ 63 := by omega
          have e := toInt64_toInt_of hq63
          refine ⟨by unfold Bd; rw [e]; omega, Or.inr ?_, fun h => absurd h hz', fun _ h => absurd h ninf⟩
          rw [e]
          rcases hc with hc | hc
          · rw [hc]
            have h2 := Nat.lt_div_mul_add (a := (a.toInt * b.toInt).natAbs + (2 ^ 56 - 1)) (b := 2 ^ 56)
              (by norm_num)
            omega
          · omega

end N5F64
