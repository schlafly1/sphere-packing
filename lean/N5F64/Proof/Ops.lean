/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5F64.Proof.Mul
/-!
# Soundness of `sq`, `mulPt`, `smul`, `divInt`
-/
set_option autoImplicit false

namespace N5F64
open Iv

lemma lob_clamp {a : Int64} {x : ℝ} (h : LoB a x) : LoB (clamp a) x := by
  have e := clamp_toInt a
  rcases h with h | h
  · left; omega
  · by_cases h' : (clamp a).toInt ≤ -Bz
    · exact Or.inl h'
    · right; exact (R_le_R (by omega)).trans h

lemma hib_clamp {a : Int64} {x : ℝ} (h : HiB a x) : HiB (clamp a) x := by
  have e := clamp_toInt a
  rcases h with h | h
  · left; omega
  · by_cases h' : Bz ≤ (clamp a).toInt
    · exact Or.inl h'
    · right; exact h.trans (R_le_R (by omega))

namespace Iv

theorem mem_sq {I : Iv} {x : ℝ} (hx : I.Mem x) : (sq I).Mem (x ^ 2) := by
  obtain ⟨bl, bh, lx, hx'⟩ := hx
  have hxm : I.Mem x := ⟨bl, bh, lx, hx'⟩
  rw [pow_two]
  unfold sq
  simp only [le_iff, zero_toInt]
  split_ifs with c1 c2
  · exact ⟨bd_fmulD _ _, bd_fmulU _ _, cD_pp c1 c1 lx lx,
      cU_pp (nonneg_of_lo hxm c1) (nonneg_of_lo hxm c1) hx' hx'⟩
  · exact ⟨bd_fmulD _ _, bd_fmulU _ _, cD_nn c2 c2 hx' hx',
      cU_nn (nonpos_of_hi hxm c2) (nonpos_of_hi hxm c2) lx lx⟩
  · refine ⟨bd_zero, bd_max (bd_fmulU _ _) (bd_fmulU _ _), Or.inr ?_, ?_⟩
    · rw [R_zero' zero_toInt]; exact mul_self_nonneg x
    · rcases le_total 0 x with h0 | h0
      · exact HiB.max_right (cU_pp h0 h0 hx' hx')
      · exact HiB.max_left (cU_nn h0 h0 lx lx)

/-- an interval times an exact point `w` (any `Int64`, e.g. a raw witness component) -/
theorem mem_mulPt {I : Iv} {x : ℝ} (hx : I.Mem x) (w : Int64) : (mulPt I w).Mem (x * R w) := by
  obtain ⟨bl, bh, lx, hx'⟩ := hx
  have lw : LoB w (R w) := Or.inr le_rfl
  have hw : HiB w (R w) := Or.inr le_rfl
  unfold mulPt
  simp only [le_iff, zero_toInt]
  split_ifs with c
  · have y0 : 0 ≤ R w := R_nonneg c
    refine ⟨bd_fmulD _ _, bd_fmulU _ _, ?_, ?_⟩
    · by_cases c1 : 0 ≤ I.lo.toInt
      · exact cD_pp c1 c lx lw
      · exact cD_a y0 (by omega) lx hw
    · by_cases c1 : 0 < I.hi.toInt
      · exact cU_ap y0 c1 hx' hw
      · exact cU_np (by omega) c hx' lw
  · have y0 : R w ≤ 0 := R_nonpos (by omega)
    refine ⟨bd_fmulD _ _, bd_fmulU _ _, ?_, ?_⟩
    · by_cases c1 : 0 < I.hi.toInt
      · exact cD_b y0 c1 hx' lw
      · exact cD_nn (by omega) (by omega) hx' hw
    · by_cases c1 : I.lo.toInt < 0
      · exact cU_an y0 c1 lx lw
      · exact cU_pn (by omega) (by omega) lx hw

lemma toInt_mul_small {n a : Int64} (hn : -2 ≤ n.toInt ∧ n.toInt ≤ 2) (ha : Bd a) :
    (n * a).toInt = n.toInt * a.toInt := by
  rw [Int64.toInt_mul]; unfold Bd at ha
  apply bmod64 <;> nlinarith

/-- multiplication by a small integer `n` (`|n| ≤ 2`; otherwise the whole line) -/
theorem mem_smul (n : Int64) {I : Iv} {x : ℝ} (hx : I.Mem x) : (smul n I).Mem ((n.toInt : ℝ) * x) := by
  obtain ⟨bl, bh, lx, hx'⟩ := hx
  unfold smul
  by_cases hbig : (decide (n < -2) || decide (2 < n)) = true
  · rw [if_pos hbig]; exact mem_top _
  · rw [if_neg hbig]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbig
    have hn2 : (-2 : Int64).toInt = -2 := by decide
    have h2 : (2 : Int64).toInt = 2 := by decide
    rw [lt_iff, lt_iff, hn2, h2] at hbig
    have hn : -2 ≤ n.toInt ∧ n.toInt ≤ 2 := by omega
    have Rn : ∀ a : Int64, Bd a → R (n * a) = (n.toInt : ℝ) * R a := fun a ha => by
      rw [R_of (toInt_mul_small hn ha)]; unfold R; push_cast; ring
    split_ifs with c
    · rw [le_iff, zero_toInt] at c
      have nR : (0 : ℝ) ≤ n.toInt := by exact_mod_cast c
      refine ⟨bd_clamp _, bd_clamp _, lob_clamp ?_, hib_clamp ?_⟩
      · rcases lx with h | h
        · by_cases n0 : n.toInt = 0
          · right; rw [Rn _ bl, n0]; simp
          · left; rw [toInt_mul_small hn bl]; have n1 : 1 ≤ n.toInt := by omega
            nlinarith
        · right; rw [Rn _ bl]; exact mul_le_mul_of_nonneg_left h nR
      · rcases hx' with h | h
        · by_cases n0 : n.toInt = 0
          · right; rw [Rn _ bh, n0]; simp
          · left; rw [toInt_mul_small hn bh]; have n1 : 1 ≤ n.toInt := by omega
            nlinarith
        · right; rw [Rn _ bh]; exact mul_le_mul_of_nonneg_left h nR
    · rw [le_iff, zero_toInt] at c
      have nR : (n.toInt : ℝ) ≤ 0 := by exact_mod_cast (by omega : n.toInt ≤ 0)
      refine ⟨bd_clamp _, bd_clamp _, lob_clamp ?_, hib_clamp ?_⟩
      · rcases hx' with h | h
        · left; rw [toInt_mul_small hn bh]; nlinarith
        · right; rw [Rn _ bh]; exact mul_le_mul_of_nonpos_left h nR
      · rcases lx with h | h
        · left; rw [toInt_mul_small hn bl]; nlinarith
        · right; rw [Rn _ bl]; exact mul_le_mul_of_nonpos_left h nR

end Iv
end N5F64
