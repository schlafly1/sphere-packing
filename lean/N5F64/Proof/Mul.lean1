/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5F64.Proof.FMul
import N5F64.Proof.Basic
/-!
# Soundness of the interval products `mul`, `sq`, `mulPt`, `smul`
-/
set_option autoImplicit false

namespace N5F64
open Iv

lemma R_mul_le {r a b : Int64} (h : r.toInt * 2 ^ 56 ≤ a.toInt * b.toInt) : R r ≤ R a * R b := by
  unfold R
  have h' : (r.toInt : ℝ) * 2 ^ 56 ≤ (a.toInt : ℝ) * b.toInt := by exact_mod_cast h
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma le_R_mul {r a b : Int64} (h : a.toInt * b.toInt ≤ r.toInt * 2 ^ 56) : R a * R b ≤ R r := by
  unfold R
  have h' : (a.toInt : ℝ) * b.toInt ≤ (r.toInt : ℝ) * 2 ^ 56 := by exact_mod_cast h
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma R_zero' {a : Int64} (h : a.toInt = 0) : R a = 0 := by rw [R_of h]; simp

lemma R_nonneg {a : Int64} (h : 0 ≤ a.toInt) : 0 ≤ R a := by
  unfold R; have : (0 : ℝ) ≤ a.toInt := by exact_mod_cast h
  positivity
lemma R_nonpos {a : Int64} (h : a.toInt ≤ 0) : R a ≤ 0 := by
  unfold R; have : (a.toInt : ℝ) ≤ 0 := by exact_mod_cast h
  exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
lemma R_pos {a : Int64} (h : 0 < a.toInt) : 0 < R a := by
  unfold R; have : (0 : ℝ) < a.toInt := by exact_mod_cast h
  positivity
lemma R_neg {a : Int64} (h : a.toInt < 0) : R a < 0 := by
  unfold R; have : (a.toInt : ℝ) < 0 := by exact_mod_cast h
  exact div_neg_of_neg_of_pos this (by positivity)

/-- a lower product end: the corner bound, or `-∞` (negative product, infinite factor), or a zero factor -/
lemma lob_fmulD {p q : Int64} {z : ℝ}
    (h : R p * R q ≤ z ∨
      (p.toInt * q.toInt < 0 ∧ (p.toInt ≤ -Bz ∨ Bz ≤ p.toInt ∨ q.toInt ≤ -Bz ∨ Bz ≤ q.toInt)) ∨
      ((p.toInt = 0 ∨ q.toInt = 0) ∧ 0 ≤ z)) : LoB (fmulD p q) z := by
  have s := fmulD_spec p q
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases s.le with e | e
    · exact Or.inl e
    · exact Or.inr ((R_mul_le e).trans h)
  · exact Or.inl (le_of_eq (s.inf h1 h2))
  · exact Or.inr (by rw [R_zero' (s.zero h1)]; exact h2)

/-- an upper product end -/
lemma hib_fmulU {p q : Int64} {z : ℝ}
    (h : z ≤ R p * R q ∨
      (0 < p.toInt * q.toInt ∧ (p.toInt ≤ -Bz ∨ Bz ≤ p.toInt ∨ q.toInt ≤ -Bz ∨ Bz ≤ q.toInt)) ∨
      ((p.toInt = 0 ∨ q.toInt = 0) ∧ z ≤ 0)) : HiB (fmulU p q) z := by
  have s := fmulU_spec p q
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases s.ge with e | e
    · exact Or.inl e
    · exact Or.inr (h.trans (le_R_mul e))
  · exact Or.inl (le_of_eq (s.inf h1 h2).symm)
  · exact Or.inr (by rw [R_zero' (s.zero h1)]; exact h2)

/-! ### the corner lemmas: `x ∈ [l1, h1]`, `y ∈ [l2, h2]` (ends possibly infinite) -/
section corners
variable {l1 h1 l2 h2 : Int64} {x y : ℝ}

/-- both factors nonnegative, lower: `l1·l2` -/
lemma cD_pp (hl1 : 0 ≤ l1.toInt) (hl2 : 0 ≤ l2.toInt)
    (hx : LoB l1 x) (hy : LoB l2 y) : LoB (fmulD l1 l2) (x * y) := by
  have hx' := hx.resolve_left (by omega); have hy' := hy.resolve_left (by omega)
  have := R_nonneg hl1; have := R_nonneg hl2
  exact lob_fmulD (Or.inl (by nlinarith))

/-- `x ≥ 0`, lower end `q = l2 < 0` of `y`, upper end `p = h1` of `x`: `h1·l2` -/
lemma cD_up_lo (hx0 : 0 ≤ x) (hl2 : l2.toInt < 0)
    (hx : HiB h1 x) (hy : LoB l2 y) : LoB (fmulD h1 l2) (x * y) := by
  apply lob_fmulD
  have hh1 : 0 ≤ h1.toInt := by
    rcases hx with h | h
    · omega
    · by_contra hc; have := R_neg (a := h1) (by omega); linarith
  by_cases z1 : h1.toInt = 0
  · right; right; refine ⟨Or.inl z1, ?_⟩
    have : x = 0 := by rcases hx with h | h
                       · omega
                       · rw [R_zero' z1] at h; linarith
    rw [this]; simp
  by_cases f : Bz ≤ h1.toInt ∨ l2.toInt ≤ -Bz
  · right; left; exact ⟨Int.mul_neg_of_pos_of_neg (lt_of_le_of_ne hh1 (Ne.symm z1)) hl2, by omega⟩
  · left
    simp only [not_or, not_le] at f
    have hx' := hx.resolve_left (by omega); have hy' := hy.resolve_left (by omega)
    have := R_nonneg hh1; have := R_neg hl2
    rcases le_total 0 y with hy0 | hy0 <;> nlinarith

/-- `x ≤ 0`, upper end `q = h2 > 0` of `y`, lower end `p = l1` of `x`: `l1·h2` (mirror of `cD_up_lo`) -/
lemma cD_lo_up (hx0 : x ≤ 0) (hh2 : 0 ≤ h2.toInt)
    (hx : LoB l1 x) (hy : HiB h2 y) : LoB (fmulD l1 h2) (x * y) := by
  apply lob_fmulD
  have hl1 : l1.toInt ≤ 0 := by
    rcases hx with h | h
    · omega
    · by_contra hc; have := R_pos (a := l1) (by omega); linarith
  by_cases z1 : l1.toInt = 0
  · right; right; refine ⟨Or.inl z1, ?_⟩
    have : x = 0 := by rcases hx with h | h
                       · omega
                       · rw [R_zero' z1] at h; linarith
    rw [this]; simp
  by_cases z2 : h2.toInt = 0
  · right; right; refine ⟨Or.inr z2, ?_⟩
    have : y ≤ 0 := by rcases hy with h | h
                       · omega
                       · rw [R_zero' z2] at h; exact h
    nlinarith
  by_cases f : l1.toInt ≤ -Bz ∨ Bz ≤ h2.toInt
  · right; left; exact ⟨Int.mul_neg_of_neg_of_pos (lt_of_le_of_ne hl1 z1) (lt_of_le_of_ne hh2 (Ne.symm z2)), by omega⟩
  · left
    simp only [not_or, not_le] at f
    have hx' := hx.resolve_left (by omega); have hy' := hy.resolve_left (by omega)
    have := R_nonpos (a := l1) (by omega); have := R_pos (a := h2) (by omega)
    rcases le_total 0 y with hy0 | hy0 <;> nlinarith

/-- both factors nonpositive, lower: `h1·h2` -/
lemma cD_nn (hh1 : h1.toInt ≤ 0) (hh2 : h2.toInt ≤ 0)
    (hx : HiB h1 x) (hy : HiB h2 y) : LoB (fmulD h1 h2) (x * y) := by
  have hx' := hx.resolve_left (by omega); have hy' := hy.resolve_left (by omega)
  have := R_nonpos hh1; have := R_nonpos hh2
  exact lob_fmulD (Or.inl (by nlinarith))

/-- both factors nonnegative, upper: `h1·h2` -/
lemma cU_pp (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : HiB h1 x) (hy : HiB h2 y) : HiB (fmulU h1 h2) (x * y) := by
  apply hib_fmulU
  have hh1 : 0 ≤ h1.toInt := by
    rcases hx with h | h
    · omega
    · by_contra hc; have := R_neg (a := h1) (by omega); linarith
  have hh2 : 0 ≤ h2.toInt := by
    rcases hy with h | h
    · omega
    · by_contra hc; have := R_neg (a := h2) (by omega); linarith
  by_cases z : h1.toInt = 0 ∨ h2.toInt = 0
  · right; right; refine ⟨z, ?_⟩
    rcases z with z | z
    · have : x = 0 := by rcases hx with h | h
                         · omega
                         · rw [R_zero' z] at h; linarith
      rw [this]; simp
    · have : y = 0 := by rcases hy with h | h
                         · omega
                         · rw [R_zero' z] at h; linarith
      rw [this]; simp
  by_cases f : Bz ≤ h1.toInt ∨ Bz ≤ h2.toInt
  · simp only [not_or] at z
    right; left; exact ⟨Int.mul_pos (lt_of_le_of_ne hh1 (Ne.symm z.1)) (lt_of_le_of_ne hh2 (Ne.symm z.2)), by omega⟩
  · left
    simp only [not_or, not_le] at f
    have hx' := hx.resolve_left (by omega); have hy' := hy.resolve_left (by omega)
    nlinarith

/-- both factors nonpositive, upper: `l1·l2` -/
lemma cU_nn (hx0 : x ≤ 0) (hy0 : y ≤ 0)
    (hx : LoB l1 x) (hy : LoB l2 y) : HiB (fmulU l1 l2) (x * y) := by
  apply hib_fmulU
  have hl1 : l1.toInt ≤ 0 := by
    rcases hx with h | h
    · omega
    · by_contra hc; have := R_pos (a := l1) (by omega); linarith
  have hl2 : l2.toInt ≤ 0 := by
    rcases hy with h | h
    · omega
    · by_contra hc; have := R_pos (a := l2) (by omega); linarith
  by_cases z : l1.toInt = 0 ∨ l2.toInt = 0
  · right; right; refine ⟨z, ?_⟩
    rcases z with z | z
    · have : x = 0 := by rcases hx with h | h
                         · omega
                         · rw [R_zero' z] at h; linarith
      rw [this]; simp
    · have : y = 0 := by rcases hy with h | h
                         · omega
                         · rw [R_zero' z] at h; linarith
      rw [this]; simp
  by_cases f : l1.toInt ≤ -Bz ∨ l2.toInt ≤ -Bz
  · right; left; refine ⟨by simp only [not_or] at z; nlinarith [lt_of_le_of_ne hl1 z.1, lt_of_le_of_ne hl2 z.2], by omega⟩
  · left
    simp only [not_or, not_le] at f
    have hx' := hx.resolve_left (by omega); have hy' := hy.resolve_left (by omega)
    nlinarith

/-- `x ≥ 0`, `y ≤ 0` (finite ends `l1 ≥ 0`, `h2 ≤ 0`), upper: `l1·h2` -/
lemma cU_pn (hl1 : 0 ≤ l1.toInt) (hh2 : h2.toInt ≤ 0)
    (hx : LoB l1 x) (hy : HiB h2 y) : HiB (fmulU l1 h2) (x * y) := by
  have hx' := hx.resolve_left (by omega); have hy' := hy.resolve_left (by omega)
  have := R_nonneg hl1; have := R_nonpos hh2
  exact hib_fmulU (Or.inl (by nlinarith))

/-- `x ≤ 0`, `y ≥ 0` (finite ends `h1 ≤ 0`, `l2 ≥ 0`), upper: `h1·l2` -/
lemma cU_np (hh1 : h1.toInt ≤ 0) (hl2 : 0 ≤ l2.toInt)
    (hx : HiB h1 x) (hy : LoB l2 y) : HiB (fmulU h1 l2) (x * y) := by
  have hx' := hx.resolve_left (by omega); have hy' := hy.resolve_left (by omega)
  have := R_nonpos hh1; have := R_nonneg hl2
  exact hib_fmulU (Or.inl (by nlinarith))

/-- `y ≥ 0`, `x`'s upper end `h1 > 0`, `y`'s upper end `h2`, `x` of any sign: `h1·h2` -/
lemma cU_ap (hy0 : 0 ≤ y) (hh1 : 0 < h1.toInt)
    (hx : HiB h1 x) (hy : HiB h2 y) : HiB (fmulU h1 h2) (x * y) := by
  apply hib_fmulU
  have hh2 : 0 ≤ h2.toInt := by
    rcases hy with h | h
    · omega
    · by_contra hc; have := R_neg (a := h2) (by omega); linarith
  by_cases z : h2.toInt = 0
  · right; right; refine ⟨Or.inr z, ?_⟩
    have : y = 0 := by rcases hy with h | h
                       · omega
                       · rw [R_zero' z] at h; linarith
    rw [this]; simp
  by_cases f : Bz ≤ h1.toInt ∨ Bz ≤ h2.toInt
  · right; left; refine ⟨by have : 0 < h2.toInt := by omega
                            positivity, by omega⟩
  · left
    simp only [not_or, not_le] at f
    have hx' := hx.resolve_left (by omega); have hy' := hy.resolve_left (by omega)
    have := R_pos hh1
    rcases le_total 0 x with h0 | h0 <;> nlinarith

/-- `x ≥ 0`, `y` any, `y`'s upper end `h2 > 0`: `h1·h2` -/
lemma cU_pa (hx0 : 0 ≤ x) (hh2 : 0 < h2.toInt)
    (hx : HiB h1 x) (hy : HiB h2 y) : HiB (fmulU h1 h2) (x * y) := by
  apply hib_fmulU
  have hh1 : 0 ≤ h1.toInt := by
    rcases hx with h | h
    · omega
    · by_contra hc; have := R_neg (a := h1) (by omega); linarith
  by_cases z : h1.toInt = 0
  · right; right; refine ⟨Or.inl z, ?_⟩
    have : x = 0 := by rcases hx with h | h
                       · omega
                       · rw [R_zero' z] at h; linarith
    rw [this]; simp
  by_cases f : Bz ≤ h1.toInt ∨ Bz ≤ h2.toInt
  · right; left; exact ⟨Int.mul_pos (lt_of_le_of_ne hh1 (Ne.symm z)) hh2, by omega⟩
  · left
    simp only [not_or, not_le] at f
    have hx' := hx.resolve_left (by omega); have hy' := hy.resolve_left (by omega)
    have := R_pos hh2; have := R_nonneg hh1
    rcases le_total 0 y with h0 | h0 <;> nlinarith

/-- `x ≤ 0`, `y` any, `y`'s lower end `l2 < 0`: `l1·l2` -/
lemma cU_na (hx0 : x ≤ 0) (hl2 : l2.toInt < 0)
    (hx : LoB l1 x) (hy : LoB l2 y) : HiB (fmulU l1 l2) (x * y) := by
  apply hib_fmulU
  have hl1 : l1.toInt ≤ 0 := by
    rcases hx with h | h
    · omega
    · by_contra hc; have := R_pos (a := l1) (by omega); linarith
  by_cases z : l1.toInt = 0
  · right; right; refine ⟨Or.inl z, ?_⟩
    have : x = 0 := by rcases hx with h | h
                       · omega
                       · rw [R_zero' z] at h; linarith
    rw [this]; simp
  by_cases f : l1.toInt ≤ -Bz ∨ l2.toInt ≤ -Bz
  · right; left; exact ⟨Int.mul_pos_of_neg_of_neg (lt_of_le_of_ne hl1 z) hl2, by omega⟩
  · left
    simp only [not_or, not_le] at f
    have hx' := hx.resolve_left (by omega); have hy' := hy.resolve_left (by omega)
    have := R_neg hl2; have := R_nonpos hl1
    rcases le_total 0 y with h0 | h0 <;> nlinarith

/-- `y ≤ 0`, `x` any, `x`'s lower end `l1 < 0`: `l1·l2` -/
lemma cU_an (hy0 : y ≤ 0) (hl1 : l1.toInt < 0)
    (hx : LoB l1 x) (hy : LoB l2 y) : HiB (fmulU l1 l2) (x * y) := by
  apply hib_fmulU
  have hl2 : l2.toInt ≤ 0 := by
    rcases hy with h | h
    · omega
    · by_contra hc; have := R_pos (a := l2) (by omega); linarith
  by_cases z : l2.toInt = 0
  · right; right; refine ⟨Or.inr z, ?_⟩
    have : y = 0 := by rcases hy with h | h
                       · omega
                       · rw [R_zero' z] at h; linarith
    rw [this]; simp
  by_cases f : l1.toInt ≤ -Bz ∨ l2.toInt ≤ -Bz
  · right; left; exact ⟨Int.mul_pos_of_neg_of_neg hl1 (lt_of_le_of_ne hl2 z), by omega⟩
  · left
    simp only [not_or, not_le] at f
    have hx' := hx.resolve_left (by omega); have hy' := hy.resolve_left (by omega)
    have := R_neg hl1; have := R_nonpos hl2
    rcases le_total 0 x with h0 | h0 <;> nlinarith

/-- `y ≥ 0`, `x` any, `x`'s lower end `l1 < 0`: `l1·h2` -/
lemma cD_a (hy0 : 0 ≤ y) (hl1 : l1.toInt < 0)
    (hx : LoB l1 x) (hy : HiB h2 y) : LoB (fmulD l1 h2) (x * y) := by
  apply lob_fmulD
  have hh2 : 0 ≤ h2.toInt := by
    rcases hy with h | h
    · omega
    · by_contra hc; have := R_neg (a := h2) (by omega); linarith
  by_cases z : h2.toInt = 0
  · right; right; refine ⟨Or.inr z, ?_⟩
    have : y = 0 := by rcases hy with h | h
                       · omega
                       · rw [R_zero' z] at h; linarith
    rw [this]; simp
  by_cases f : l1.toInt ≤ -Bz ∨ Bz ≤ h2.toInt
  · right; left; exact ⟨Int.mul_neg_of_neg_of_pos hl1 (lt_of_le_of_ne hh2 (Ne.symm z)), by omega⟩
  · left
    simp only [not_or, not_le] at f
    have hx' := hx.resolve_left (by omega); have hy' := hy.resolve_left (by omega)
    have := R_neg hl1; have := R_nonneg hh2
    rcases le_total 0 x with h0 | h0 <;> nlinarith

/-- `y ≤ 0`, `x` any, `x`'s upper end `h1 > 0`: `h1·l2` -/
lemma cD_b (hy0 : y ≤ 0) (hh1 : 0 < h1.toInt)
    (hx : HiB h1 x) (hy : LoB l2 y) : LoB (fmulD h1 l2) (x * y) := by
  apply lob_fmulD
  have hl2 : l2.toInt ≤ 0 := by
    rcases hy with h | h
    · omega
    · by_contra hc; have := R_pos (a := l2) (by omega); linarith
  by_cases z : l2.toInt = 0
  · right; right; refine ⟨Or.inr z, ?_⟩
    have : y = 0 := by rcases hy with h | h
                       · omega
                       · rw [R_zero' z] at h; linarith
    rw [this]; simp
  by_cases f : Bz ≤ h1.toInt ∨ l2.toInt ≤ -Bz
  · right; left; exact ⟨Int.mul_neg_of_pos_of_neg hh1 (lt_of_le_of_ne hl2 z), by omega⟩
  · left
    simp only [not_or, not_le] at f
    have hx' := hx.resolve_left (by omega); have hy' := hy.resolve_left (by omega)
    have := R_pos hh1; have := R_nonpos hl2
    rcases le_total 0 x with h0 | h0 <;> nlinarith

end corners

lemma min_toInt (a b : Int64) : (min a b).toInt = min a.toInt b.toInt := by
  rw [min_def']; split_ifs with h <;> rw [le_iff] at h <;> omega
lemma max_toInt (a b : Int64) : (max a b).toInt = max a.toInt b.toInt := by
  rw [max_def']; split_ifs with h <;> rw [le_iff] at h <;> omega

lemma bd_min {a b : Int64} (ha : Bd a) (hb : Bd b) : Bd (min a b) := by
  unfold Bd at *; rw [min_toInt]; omega
lemma bd_max {a b : Int64} (ha : Bd a) (hb : Bd b) : Bd (max a b) := by
  unfold Bd at *; rw [max_toInt]; omega

lemma LoB.min_left {a b : Int64} {z : ℝ} (h : LoB a z) : LoB (min a b) z := by
  rcases h with h | h
  · left; rw [min_toInt]; omega
  · by_cases h' : (min a b).toInt ≤ -Bz
    · exact Or.inl h'
    · right; exact (R_le_R (by rw [min_toInt]; omega)).trans h
lemma LoB.min_right {a b : Int64} {z : ℝ} (h : LoB b z) : LoB (min a b) z := by
  rcases h with h | h
  · left; rw [min_toInt]; omega
  · by_cases h' : (min a b).toInt ≤ -Bz
    · exact Or.inl h'
    · right; exact (R_le_R (by rw [min_toInt]; omega)).trans h
lemma HiB.max_left {a b : Int64} {z : ℝ} (h : HiB a z) : HiB (max a b) z := by
  rcases h with h | h
  · left; rw [max_toInt]; omega
  · by_cases h' : Bz ≤ (max a b).toInt
    · exact Or.inl h'
    · right; exact h.trans (R_le_R (by rw [max_toInt]; omega))
lemma HiB.max_right {a b : Int64} {z : ℝ} (h : HiB b z) : HiB (max a b) z := by
  rcases h with h | h
  · left; rw [max_toInt]; omega
  · by_cases h' : Bz ≤ (max a b).toInt
    · exact Or.inl h'
    · right; exact h.trans (R_le_R (by rw [max_toInt]; omega))

lemma bd_fmulD (a b : Int64) : Bd (fmulD a b) := (fmulD_spec a b).bd
lemma bd_fmulU (a b : Int64) : Bd (fmulU a b) := (fmulU_spec a b).bd

lemma nonneg_of_lo {I : Iv} {x : ℝ} (hx : I.Mem x) (h : 0 ≤ I.lo.toInt) : 0 ≤ x :=
  (R_nonneg h).trans (hx.2.2.1.resolve_left (by omega))
lemma nonpos_of_hi {I : Iv} {x : ℝ} (hx : I.Mem x) (h : I.hi.toInt ≤ 0) : x ≤ 0 :=
  (hx.2.2.2.resolve_left (by omega)).trans (R_nonpos h)

namespace Iv

theorem mem_mul {I J : Iv} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) : (mul I J).Mem (x * y) := by
  obtain ⟨bl1, bh1, lx, hx'⟩ := hx
  obtain ⟨bl2, bh2, ly, hy'⟩ := hy
  have hxm : I.Mem x := ⟨bl1, bh1, lx, hx'⟩
  have hym : J.Mem y := ⟨bl2, bh2, ly, hy'⟩
  unfold mul
  simp only [le_iff, zero_toInt]
  split_ifs with c1 c2 c3 c4 c5 c6 c7 c8
  · -- A1
    exact ⟨bd_fmulD _ _, bd_fmulU _ _, cD_pp c1 c2 lx ly,
      cU_pp (nonneg_of_lo hxm c1) (nonneg_of_lo hym c2) hx' hy'⟩
  · -- A2
    exact ⟨bd_fmulD _ _, bd_fmulU _ _, cD_up_lo (nonneg_of_lo hxm c1) (by omega) hx' ly,
      cU_pn c1 c3 lx hy'⟩
  · -- A3
    exact ⟨bd_fmulD _ _, bd_fmulU _ _, cD_up_lo (nonneg_of_lo hxm c1) (by omega) hx' ly,
      cU_pa (nonneg_of_lo hxm c1) (by omega) hx' hy'⟩
  · -- B1
    exact ⟨bd_fmulD _ _, bd_fmulU _ _,
      cD_lo_up (nonpos_of_hi hxm c4) (by
        rcases hy' with h | h
        · omega
        · by_contra hc; have := R_neg (a := J.hi) (by omega); have := nonneg_of_lo hym c5; linarith) lx hy',
      cU_np c4 c5 hx' ly⟩
  · -- B2
    exact ⟨bd_fmulD _ _, bd_fmulU _ _, cD_nn c4 c6 hx' hy',
      cU_nn (nonpos_of_hi hxm c4) (nonpos_of_hi hym c6) lx ly⟩
  · -- B3
    exact ⟨bd_fmulD _ _, bd_fmulU _ _, cD_lo_up (nonpos_of_hi hxm c4) (by omega) lx hy',
      cU_na (nonpos_of_hi hxm c4) (by omega) lx ly⟩
  · -- C1
    exact ⟨bd_fmulD _ _, bd_fmulU _ _, cD_a (nonneg_of_lo hym c7) (by omega) lx hy',
      cU_ap (nonneg_of_lo hym c7) (by omega) hx' hy'⟩
  · -- C2
    exact ⟨bd_fmulD _ _, bd_fmulU _ _, cD_b (nonpos_of_hi hym c8) (by omega) hx' ly,
      cU_an (nonpos_of_hi hym c8) (by omega) lx ly⟩
  · -- C3
    refine ⟨bd_min (bd_fmulD _ _) (bd_fmulD _ _), bd_max (bd_fmulU _ _) (bd_fmulU _ _), ?_, ?_⟩
    · rcases le_total 0 x with h0 | h0
      · exact LoB.min_right (cD_up_lo h0 (by omega) hx' ly)
      · exact LoB.min_left (cD_lo_up h0 (by omega) lx hy')
    · rcases le_total 0 x with h0 | h0
      · exact HiB.max_right (cU_pa h0 (by omega) hx' hy')
      · exact HiB.max_left (cU_na h0 (by omega) lx ly)

end Iv

end N5F64
