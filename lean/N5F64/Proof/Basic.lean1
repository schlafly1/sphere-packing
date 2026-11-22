/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5F64.Proof.Int64Facts
/-!
# Real semantics of the 64-bit intervals, and soundness of the linear operations

`R a = a / 2^56`. A lower end `a ≤ -B` stands for `-∞` (`LoB`), an upper end `a ≥ B` for `+∞` (`HiB`).
`Iv.Mem I x`: both ends are in the stored range `[-B, B]` and `x` lies between them.
-/
set_option autoImplicit false

namespace N5F64
open Iv

/-- the real number represented by a fixed-point `Int64` -/
noncomputable def R (a : Int64) : ℝ := (a.toInt : ℝ) / 2 ^ 56

/-- `a` is a lower bound of `x` (or `-∞`) -/
def LoB (a : Int64) (x : ℝ) : Prop := a.toInt ≤ -Bz ∨ R a ≤ x
/-- `a` is an upper bound of `x` (or `+∞`) -/
def HiB (a : Int64) (x : ℝ) : Prop := Bz ≤ a.toInt ∨ x ≤ R a

/-- `x` lies in the interval -/
def Iv.Mem (I : Iv) (x : ℝ) : Prop := Bd I.lo ∧ Bd I.hi ∧ LoB I.lo x ∧ HiB I.hi x

lemma R_le_R {a b : Int64} (h : a.toInt ≤ b.toInt) : R a ≤ R b := by
  unfold R; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma R_lt_R {a b : Int64} (h : a.toInt < b.toInt) : R a < R b := by
  unfold R; exact div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)

/-- `R` of a value given by its integer -/
lemma R_of {a : Int64} {n : Int} (h : a.toInt = n) : R a = (n : ℝ) / 2 ^ 56 := by unfold R; rw [h]

/-! ### generic transfer lemmas -/

lemma LoB.mono {a : Int64} {x y : ℝ} (h : LoB a x) (hxy : x ≤ y) : LoB a y := h.imp id (fun h => h.trans hxy)
lemma HiB.mono {a : Int64} {x y : ℝ} (h : HiB a x) (hxy : y ≤ x) : HiB a y := h.imp id (fun h => hxy.trans h)

/-- a lower end that is `-∞` or at most an integer `n` whose real value is below `x` -/
lemma lob_of {a : Int64} {n : Int} {x : ℝ} (h : a.toInt ≤ -Bz ∨ (a.toInt ≤ n ∧ (n : ℝ) / 2 ^ 56 ≤ x)) : LoB a x := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · right; unfold R
    have : (a.toInt : ℝ) ≤ n := by exact_mod_cast h1
    calc (a.toInt : ℝ) / 2 ^ 56 ≤ (n : ℝ) / 2 ^ 56 := by gcongr
      _ ≤ x := h2

lemma hib_of {a : Int64} {n : Int} {x : ℝ} (h : Bz ≤ a.toInt ∨ (n ≤ a.toInt ∧ x ≤ (n : ℝ) / 2 ^ 56)) : HiB a x := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · right; unfold R
    have : (n : ℝ) ≤ a.toInt := by exact_mod_cast h1
    calc x ≤ (n : ℝ) / 2 ^ 56 := h2
      _ ≤ (a.toInt : ℝ) / 2 ^ 56 := by gcongr

lemma lob_addLo {a b : Int64} (ha : Bd a) (hb : Bd b) {x y : ℝ} (hx : LoB a x) (hy : LoB b y) :
    LoB (addLo a b) (x + y) := by
  have e := addLo_toInt ha hb
  split_ifs at e with h
  · exact Or.inl (le_of_eq e)
  · simp only [not_or, not_le] at h
    have hx' := hx.resolve_left (by omega); have hy' := hy.resolve_left (by omega)
    apply lob_of (n := a.toInt + b.toInt)
    by_cases h2 : a.toInt + b.toInt ≤ -Bz
    · left; omega
    · right; refine ⟨by omega, ?_⟩
      unfold R at hx' hy'; push_cast; linarith [add_div (a.toInt : ℝ) b.toInt (2 ^ 56)]

lemma hib_addHi {a b : Int64} (ha : Bd a) (hb : Bd b) {x y : ℝ} (hx : HiB a x) (hy : HiB b y) :
    HiB (addHi a b) (x + y) := by
  have e := addHi_toInt ha hb
  split_ifs at e with h
  · exact Or.inl (le_of_eq e.symm)
  · simp only [not_or, not_le] at h
    have hx' := hx.resolve_left (by omega); have hy' := hy.resolve_left (by omega)
    apply hib_of (n := a.toInt + b.toInt)
    by_cases h2 : Bz ≤ a.toInt + b.toInt
    · left; omega
    · right; refine ⟨by omega, ?_⟩
      unfold R at hx' hy'; push_cast; linarith [add_div (a.toInt : ℝ) b.toInt (2 ^ 56)]

/-- negating an upper bound gives a lower bound of the negation (`+∞ ↦ -∞`) -/
lemma lob_neg {a : Int64} (ha : Bd a) {x : ℝ} (hx : HiB a x) : LoB (0 - a) (-x) := by
  have e := toInt_neg_of ha
  rcases hx with h | h
  · left; omega
  · right; rw [R_of e]; unfold R at h; push_cast; rw [neg_div]; linarith

lemma hib_neg {a : Int64} (ha : Bd a) {x : ℝ} (hx : LoB a x) : HiB (0 - a) (-x) := by
  have e := toInt_neg_of ha
  rcases hx with h | h
  · left; omega
  · right; rw [R_of e]; unfold R at h; push_cast; rw [neg_div]; linarith

namespace Iv

lemma mem_add {I J : Iv} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) : (add I J).Mem (x + y) :=
  ⟨bd_addLo hx.1 hy.1, bd_addHi hx.2.1 hy.2.1, lob_addLo hx.1 hy.1 hx.2.2.1 hy.2.2.1,
    hib_addHi hx.2.1 hy.2.1 hx.2.2.2 hy.2.2.2⟩

lemma mem_neg {I : Iv} {x : ℝ} (hx : I.Mem x) : (neg I).Mem (-x) :=
  ⟨bd_neg hx.2.1, bd_neg hx.1, lob_neg hx.2.1 hx.2.2.2, hib_neg hx.1 hx.2.2.1⟩

lemma mem_sub {I J : Iv} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) : (sub I J).Mem (x - y) := by
  rw [sub_eq_add_neg]
  exact ⟨bd_addLo hx.1 (bd_neg hy.2.1), bd_addHi hx.2.1 (bd_neg hy.1),
    lob_addLo hx.1 (bd_neg hy.2.1) hx.2.2.1 (lob_neg hy.2.1 hy.2.2.2),
    hib_addHi hx.2.1 (bd_neg hy.1) hx.2.2.2 (hib_neg hy.1 hy.2.2.1)⟩

lemma max_def' (a b : Int64) : max a b = if a ≤ b then b else a := rfl
lemma min_def' (a b : Int64) : min a b = if a ≤ b then a else b := rfl

lemma mem_meet {I J : Iv} {x : ℝ} (hI : I.Mem x) (hJ : J.Mem x) : (meet I J).Mem x := by
  unfold meet
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> simp only [max_def', min_def'] <;> split_ifs
  exacts [hJ.1, hI.1, hI.2.1, hJ.2.1, hJ.2.2.1, hI.2.2.1, hI.2.2.2, hJ.2.2.2]

/-- widening by `0 ≤ e ≤ B` -/
lemma mem_widen {I : Iv} {x : ℝ} (hx : I.Mem x) {e : Int64} (he : Bd e) (he0 : 0 ≤ e.toInt) : (widen I e).Mem x := by
  unfold widen
  have h1 : LoB (0 - e) 0 := by
    right; rw [R_of (toInt_neg_of he)]; push_cast; have : (0 : ℝ) ≤ e.toInt := by exact_mod_cast he0
    linarith [div_nonneg this (by positivity : (0 : ℝ) ≤ 2 ^ 56), neg_div ((2 : ℝ) ^ 56) (e.toInt : ℝ)]
  have h2 : HiB e 0 := by right; unfold R; have : (0 : ℝ) ≤ e.toInt := by exact_mod_cast he0
                          positivity
  have l := lob_addLo hx.1 (bd_neg he) hx.2.2.1 h1
  have u := hib_addHi hx.2.1 he hx.2.2.2 h2
  rw [add_zero] at l u
  exact ⟨bd_addLo hx.1 (bd_neg he), bd_addHi hx.2.1 he, l, u⟩

/-- a point (clamped into range) -/
lemma mem_pt (a : Int64) : (pt a).Mem (R a) := by
  unfold pt
  have e := clamp_toInt a
  refine ⟨bd_clamp a, bd_clamp a, ?_, ?_⟩ <;> dsimp only
  · by_cases h : a.toInt ≤ -Bz
    · left; omega
    · right; exact R_le_R (by omega)
  · by_cases h : Bz ≤ a.toInt
    · left; omega
    · right; exact R_le_R (by omega)

lemma R_S : R S = 1 := by rw [R_of S_toInt]; norm_num

lemma mem_one : one.Mem 1 := by
  unfold one; rw [← R_S]
  exact ⟨bd_S, bd_S, Or.inr le_rfl, Or.inr le_rfl⟩

/-- the whole line -/
lemma mem_top (x : ℝ) : (⟨nB, B⟩ : Iv).Mem x :=
  ⟨bd_negB, bd_B, Or.inl (by rw [negB_toInt]), Or.inl (by rw [B_toInt])⟩

/-! ### reading off bounds (the decision tests) -/

lemma lo_lt_of_mem {I : Iv} {x : ℝ} (hx : I.Mem x) {c : Int64} (h : c < I.lo) (hc : -Bz ≤ c.toInt) : R c < x := by
  rw [lt_iff] at h
  exact (R_lt_R h).trans_le (hx.2.2.1.resolve_left (by omega))

lemma pos_of_mem {I : Iv} {x : ℝ} (hx : I.Mem x) (h : 0 < I.lo) : 0 < x := by
  have := lo_lt_of_mem hx h (by rw [zero_toInt]; omega)
  rwa [R_of zero_toInt, Int.cast_zero, zero_div] at this

lemma lt_hi_of_mem {I : Iv} {x : ℝ} (hx : I.Mem x) {c : Int64} (h : I.hi < c) (hc : c.toInt ≤ Bz) : x < R c := by
  rw [lt_iff] at h
  exact (hx.2.2.2.resolve_left (by omega)).trans_lt (R_lt_R h)

/-- comparing two intervals: `I.hi < J.lo` separates their points (both ends are then finite) -/
lemma lt_of_hi_lt_lo {I J : Iv} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) (h : I.hi < J.lo) : x < y := by
  rw [lt_iff] at h
  have h1 := hx.2.2.2.resolve_left (by have := hy.1.2; omega)
  have h2 := hy.2.2.1.resolve_left (by have := hx.2.1.1; omega)
  exact h1.trans_lt ((R_lt_R h).trans_le h2)

end Iv
end N5F64
