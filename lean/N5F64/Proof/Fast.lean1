/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5F64.Proof.Ops
/-!
# The fast path of `dbl`

For ends in `[-2^58, 2^58]` no saturation can happen, so `dblF p = dblG p` (and hence `dbl = dblG`).
-/
set_option autoImplicit false

namespace N5F64
open Iv

/-- a small value: `|a| ≤ 2^58` -/
def Sm (a : Int64) : Prop := -2 ^ 58 ≤ a.toInt ∧ a.toInt ≤ 2 ^ 58
/-- a value bounded by `k` -/
def Wb (k : Int) (a : Int64) : Prop := -k ≤ a.toInt ∧ a.toInt ≤ k

lemma K58_toInt : K58.toInt = 2 ^ 58 := by decide
lemma nK58_toInt : (0 - K58).toInt = -2 ^ 58 := by decide

lemma smE_iff {a : Int64} : smE a = true ↔ Sm a := by
  unfold smE Sm
  simp only [Bool.and_eq_true, decide_eq_true_eq, le_iff, K58_toInt, nK58_toInt]

lemma toNat_eq0 {q : UInt64} (h : q.toNat = 0) : q = 0 := UInt64.toNat_inj.mp (by rw [h]; rfl)

/-- the shared magnitude product is `≤ 2^60` -/
lemma mulsh_small {a b : Int64} (ha : Sm a) (hb : Sm b) (up : Bool) :
    (mulsh (uabs a) (uabs b) up).toNat ≤ 2 ^ 60 ∧
      ((a.toInt = 0 ∨ b.toInt = 0) → (mulsh (uabs a) (uabs b) up).toNat = 0) := by
  unfold Sm at ha hb
  have nba : ¬ (a.toInt ≤ -Bz ∨ Bz ≤ a.toInt) := by omega
  have nbb : ¬ (b.toInt ≤ -Bz ∨ Bz ≤ b.toInt) := by omega
  have h1 : a.toInt.natAbs ≤ 2 ^ 58 := by omega
  have h2 : b.toInt.natAbs ≤ 2 ^ 58 := by omega
  have hP : (a.toInt * b.toInt).natAbs ≤ 2 ^ 116 := by
    rw [Int.natAbs_mul]; calc _ ≤ 2 ^ 58 * 2 ^ 58 := Nat.mul_le_mul h1 h2
      _ = 2 ^ 116 := by norm_num
  have hP0 : (a.toInt = 0 ∨ b.toInt = 0) → (a.toInt * b.toInt).natAbs = 0 := by
    rintro (h | h) <;> simp [h]
  have h := core_spec nba nbb up
  simp only at h
  generalize (a.toInt * b.toInt).natAbs = P at h hP hP0
  generalize (mulsh (uabs a) (uabs b) up).toNat = q at h ⊢
  constructor
  · rcases h with h | h
    · cases up <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;> omega
    · omega
  · intro hz
    have := hP0 hz
    rcases h with h | h
    · cases up <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;> omega
    · omega

lemma not_thr {q : UInt64} (h : q.toNat ≤ 2 ^ 60) : ¬ q ≥ 0x3FFFFFFFFFFFFFFF := by
  rw [thr_iff]; omega

lemma nbig_of {a : Int64} (h : Sm a) : big a = false := by
  unfold Sm at h
  cases hb : big a
  · rfl
  · rw [big_iff] at hb; omega

lemma fmulDF_eq {a b : Int64} (ha : Sm a) (hb : Sm b) : fmulDF a b = fmulD a b := by
  unfold fmulDF fmulD
  rw [nbig_of ha, nbig_of hb, Bool.or_false]
  simp only
  by_cases hz : (a == 0 || b == 0) = true
  · rw [if_pos hz]
    have hz' : a.toInt = 0 ∨ b.toInt = 0 := by rwa [Bool.or_eq_true, eq0_iff, eq0_iff] at hz
    generalize (decide (a < 0) != decide (b < 0)) = ng
    have h0 := toNat_eq0 ((mulsh_small ha hb ng).2 hz')
    rw [h0]; cases ng <;> decide
  · rw [if_neg hz]
    generalize (decide (a < 0) != decide (b < 0)) = ng
    have := not_thr (mulsh_small ha hb ng).1
    cases ng <;> simp only [Bool.false_eq_true, ite_false, ite_true, this]

lemma fmulUF_eq {a b : Int64} (ha : Sm a) (hb : Sm b) : fmulUF a b = fmulU a b := by
  unfold fmulUF fmulU
  rw [nbig_of ha, nbig_of hb, Bool.or_false]
  simp only
  by_cases hz : (a == 0 || b == 0) = true
  · rw [if_pos hz]
    have hz' : a.toInt = 0 ∨ b.toInt = 0 := by rwa [Bool.or_eq_true, eq0_iff, eq0_iff] at hz
    generalize (decide (a < 0) != decide (b < 0)) = ng
    have h0 := toNat_eq0 ((mulsh_small ha hb (!ng)).2 hz')
    rw [h0]; cases ng <;> decide
  · rw [if_neg hz]
    generalize (decide (a < 0) != decide (b < 0)) = ng
    have := not_thr (mulsh_small ha hb (!ng)).1
    cases ng <;> simp only [Bool.false_eq_true, ite_false, ite_true, this]

/-- both directed products of small factors are bounded by `2^60` -/
lemma wb_fmulD {a b : Int64} (ha : Sm a) (hb : Sm b) : Wb (2 ^ 60) (fmulD a b) := by
  rw [← fmulDF_eq ha hb]; unfold fmulDF Wb; simp only
  generalize (decide (a < 0) != decide (b < 0)) = ng
  have h := (mulsh_small ha hb ng).1
  generalize mulsh (uabs a) (uabs b) ng = q at h
  have e : q.toInt64.toInt = q.toNat := toInt64_toInt_of (by omega)
  have bq : Bd q.toInt64 := by unfold Bd; rw [e]; omega
  cases ng
  · simp only [Bool.false_eq_true, ite_false]; rw [e]; omega
  · simp only [ite_true]; rw [toInt_neg_of bq, e]; omega

lemma wb_fmulU {a b : Int64} (ha : Sm a) (hb : Sm b) : Wb (2 ^ 60) (fmulU a b) := by
  rw [← fmulUF_eq ha hb]; unfold fmulUF Wb; simp only
  generalize (decide (a < 0) != decide (b < 0)) = ng
  have h := (mulsh_small ha hb (!ng)).1
  generalize mulsh (uabs a) (uabs b) (!ng) = q at h
  have e : q.toInt64.toInt = q.toNat := toInt64_toInt_of (by omega)
  have bq : Bd q.toInt64 := by unfold Bd; rw [e]; omega
  cases ng
  · simp only [Bool.false_eq_true, ite_false]; rw [e]; omega
  · simp only [ite_true]; rw [toInt_neg_of bq, e]; omega

/-- an interval with both ends `Sm` -/
def SmI (I : Iv) : Prop := Sm I.lo ∧ Sm I.hi
def WbI (k : Int) (I : Iv) : Prop := Wb k I.lo ∧ Wb k I.hi

lemma wb_min {k : Int} {a b : Int64} (ha : Wb k a) (hb : Wb k b) : Wb k (min a b) := by
  unfold Wb at *; rw [min_toInt]; omega
lemma wb_max {k : Int} {a b : Int64} (ha : Wb k a) (hb : Wb k b) : Wb k (max a b) := by
  unfold Wb at *; rw [max_toInt]; omega

lemma mulF_eq {I J : Iv} (hI : SmI I) (hJ : SmI J) : mulF I J = mul I J ∧ WbI (2 ^ 60) (mul I J) := by
  obtain ⟨h1, h2⟩ := hI; obtain ⟨h3, h4⟩ := hJ
  unfold mulF mul
  simp only [fmulDF_eq h1 h3, fmulDF_eq h1 h4, fmulDF_eq h2 h3, fmulDF_eq h2 h4,
    fmulUF_eq h1 h3, fmulUF_eq h1 h4, fmulUF_eq h2 h3, fmulUF_eq h2 h4, true_and]
  split_ifs <;> constructor <;>
    first
    | (with_reducible apply wb_fmulD) <;> assumption
    | (with_reducible apply wb_fmulU) <;> assumption
    | (with_reducible apply wb_min) <;> (with_reducible apply wb_fmulD) <;> assumption
    | (with_reducible apply wb_max) <;> (with_reducible apply wb_fmulU) <;> assumption

lemma sqF_eq {I : Iv} (hI : SmI I) : sqF I = Iv.sq I ∧ WbI (2 ^ 60) (Iv.sq I) := by
  obtain ⟨h1, h2⟩ := hI
  unfold sqF Iv.sq
  simp only [fmulDF_eq h1 h1, fmulDF_eq h2 h2, fmulUF_eq h1 h1, fmulUF_eq h2 h2, true_and]
  have w0 : Wb (2 ^ 60) (0 : Int64) := by unfold Wb; rw [zero_toInt]; omega
  split_ifs
  · exact ⟨wb_fmulD h1 h1, wb_fmulU h2 h2⟩
  · exact ⟨wb_fmulD h2 h2, wb_fmulU h1 h1⟩
  · exact ⟨w0, wb_max (wb_fmulU h1 h1) (wb_fmulU h2 h2)⟩

lemma clamp_id {a : Int64} (h : Bd a) : clamp a = a := by
  apply Int64.toInt_inj.mp; rw [clamp_toInt]; unfold Bd at h; omega

lemma wb_bd {k : Int} {a : Int64} (hk : k ≤ Bz) (h : Wb k a) : Bd a := by unfold Wb at h; unfold Bd; omega

lemma twoF_eq {I : Iv} (h : WbI (2 ^ 60) I) : twoF I = two I ∧ WbI (2 ^ 61) (two I) := by
  obtain ⟨h1, h2⟩ := h
  have b1 := wb_bd (by norm_num) h1; have b2 := wb_bd (by norm_num) h2
  have e1 := toInt_add_of b1 b1; have e2 := toInt_add_of b2 b2
  unfold Wb at h1 h2
  have c1 : Bd (I.lo + I.lo) := by unfold Bd; rw [e1]; omega
  have c2 : Bd (I.hi + I.hi) := by unfold Bd; rw [e2]; omega
  unfold twoF two; rw [clamp_id c1, clamp_id c2]
  exact ⟨rfl, by unfold Wb; rw [e1]; omega, by unfold Wb; rw [e2]; omega⟩

lemma addLo_id {a b : Int64} (ha : Wb (2 ^ 61) a) (hb : Wb (2 ^ 61) b)
    (hs : Wb (2 ^ 60) a ∨ Wb (2 ^ 60) b) : addLo a b = a + b := by
  have ba := wb_bd (by norm_num) ha; have bb := wb_bd (by norm_num) hb
  have e := toInt_add_of ba bb
  unfold Wb at ha hb hs
  unfold addLo
  have : (decide (a ≤ nB) || decide (b ≤ nB)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, le_iff, negB_toInt]; omega
  have c : Bd (a + b) := by unfold Bd; rw [e]; omega
  rw [if_neg (by rw [this]; simp), clamp_id c]

lemma addHi_id {a b : Int64} (ha : Wb (2 ^ 61) a) (hb : Wb (2 ^ 61) b)
    (hs : Wb (2 ^ 60) a ∨ Wb (2 ^ 60) b) : addHi a b = a + b := by
  have ba := wb_bd (by norm_num) ha; have bb := wb_bd (by norm_num) hb
  have e := toInt_add_of ba bb
  unfold Wb at ha hb hs
  unfold addHi
  have : (decide (B ≤ a) || decide (B ≤ b)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, le_iff, B_toInt]; omega
  have c : Bd (a + b) := by unfold Bd; rw [e]; omega
  rw [if_neg (by rw [this]; simp), clamp_id c]

lemma wb_neg {k : Int} {a : Int64} (hk : k ≤ Bz) (h : Wb k a) : Wb k (0 - a) := by
  have := toInt_neg_of (wb_bd hk h); unfold Wb at *; rw [this]; omega

lemma wb_mono {k k' : Int} {a : Int64} (hk : k ≤ k') (h : Wb k a) : Wb k' a := by unfold Wb at *; omega

lemma subF_eq {I J : Iv} (hI : WbI (2 ^ 61) I) (hJ : WbI (2 ^ 61) J)
    (hs : WbI (2 ^ 60) I ∨ WbI (2 ^ 60) J) : subF I J = sub I J := by
  obtain ⟨h1, h2⟩ := hI; obtain ⟨h3, h4⟩ := hJ
  unfold subF sub
  rw [addLo_id h1 (wb_neg (by norm_num) h4) (hs.imp (·.1) (fun h => wb_neg (by norm_num) h.2)),
    addHi_id h2 (wb_neg (by norm_num) h3) (hs.imp (·.2) (fun h => wb_neg (by norm_num) h.1))]

lemma wbI_one : WbI (2 ^ 60) one := by
  unfold WbI Wb one; simp only [S_toInt]; omega
lemma wbI_one' : WbI (2 ^ 61) one := ⟨wb_mono (by norm_num) wbI_one.1, wb_mono (by norm_num) wbI_one.2⟩

theorem dblF_eq {p : Iv × Iv} (h : smallP p = true) : dblF p = dblG p := by
  unfold smallP at h
  simp only [Bool.and_eq_true, smE_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hA : SmI p.1 := ⟨h1, h2⟩
  have hB : SmI p.2 := ⟨h3, h4⟩
  obtain ⟨m1, m2⟩ := mulF_eq hA hB
  obtain ⟨a1, a2⟩ := sqF_eq hA
  obtain ⟨b1, b2⟩ := sqF_eq hB
  obtain ⟨t1, _⟩ := twoF_eq m2
  obtain ⟨ta1, ta2⟩ := twoF_eq a2
  obtain ⟨tb1, tb2⟩ := twoF_eq b2
  unfold dblF dblG
  rw [m1, a1, b1, t1, ta1, tb1, subF_eq wbI_one' ta2 (Or.inl wbI_one), subF_eq tb2 wbI_one' (Or.inr wbI_one)]

theorem dbl_eq (p : Iv × Iv) : dbl p = dblG p := by
  unfold dbl; split_ifs with h
  · exact dblF_eq h
  · rfl

end N5F64
