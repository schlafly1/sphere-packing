/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
b4: an exact multiplier λ > 0 with Jᵀλ = 0.

Four coordinates (incidences 0, 6, 12, 15) are fixed to rationals; the other 14 solve the first
14 equations (all body coordinates except c₅), a 14 × 14 system that realfp's verified interval
solver shows nonsingular, with an enclosure of the solution. The 15th equation (c₅) then follows
from the flex (b3): d_symᵀ(Jᵀλ) = (J d_sym)ᵀλ = 0 and d_sym(c₅) > 0.
-/
import N6.Lambda.JBounds
import RealFPMathlib.LinSolve

namespace N6.Flex

open Real SphereTriangles Matrix N6.Exist N6.Center RealFP.Lin Interval64 Interval64.Lin

set_option linter.concreteInstances false

def dep : Fin 14 → Fin 18 := ![1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16, 17]
def fr : Fin 4 → Fin 18 := ![0, 6, 12, 15]
def lam0 : Fin 4 → ℚ :=
  ![65877420706 / 10 ^ 12, 65877420706 / 10 ^ 12, 30186859487 / 10 ^ 12, 30186859487 / 10 ^ 12]

def rowB (r : Fin 14) : Fin 5 := ⟨r.val / 3, by omega⟩
def rowQ (r : Fin 14) : Fin 3 := ⟨r.val % 3, by omega⟩

theorem row_idx (r : Fin 14) : 3 * (rowB r).val + (rowQ r).val = r.val := by
  simp only [rowB, rowQ]; omega

noncomputable def Am : Matrix (Fin 14) (Fin 14) ℝ := fun r c => Jb (dep c) (rowB r) (rowQ r)
noncomputable def cv (r : Fin 14) : ℝ := -∑ f, (lam0 f : ℝ) * Jb (fr f) (rowB r) (rowQ r)

def depN (c : ℕ) : ℕ := [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16, 17].getD c 0
def frN (f : ℕ) : ℕ := [0, 6, 12, 15].getD f 0

theorem depN_eq (c : Fin 14) : depN c.val = (dep c).val := by fin_cases c <;> rfl
theorem frN_eq (f : Fin 4) : frN f.val = (fr f).val := by fin_cases f <;> rfl

def Alo (r c : ℕ) : ℚ := Jlo (depN c) r
def Ahi (r c : ℕ) : ℚ := Jhi (depN c) r
def clo (r _ : ℕ) : ℚ := -∑ f : Fin 4, lam0 f * Jhi (frN f.val) r
def chi (r _ : ℕ) : ℚ := -∑ f : Fin 4, lam0 f * Jlo (frN f.val) r

def Abox : IMat := boxMat 14 Alo Ahi
def Cbox : IRect := boxRect 14 1 clo chi

def lbnds : List Bound := [(0, 0, 70601386/10^9, 70603387/10^9), (1, 0, 30185859/10^9, 30187860/10^9), (2, 0, 65876420/10^9, 65878421/10^9), (3, 0, 70601386/10^9, 70603387/10^9), (4, 0, 30185859/10^9, 30187860/10^9), (5, 0, 30185859/10^9, 30187860/10^9), (6, 0, 70601386/10^9, 70603387/10^9), (7, 0, 70601386/10^9, 70603387/10^9), (8, 0, 30185859/10^9, 30187860/10^9), (9, 0, 65876420/10^9, 65878421/10^9), (10, 0, 70601386/10^9, 70603387/10^9), (11, 0, 65876420/10^9, 65878421/10^9), (12, 0, 70601386/10^9, 70603387/10^9), (13, 0, 65876420/10^9, 65878421/10^9)]

theorem lin_ok : solveWithin Abox Cbox lbnds = true := by native_decide

theorem Jb_bounds' (m : Fin 18) (r : Fin 14) :
    (Jlo m r.val : ℝ) ≤ Jb m (rowB r) (rowQ r) ∧ Jb m (rowB r) (rowQ r) ≤ Jhi m r.val := by
  have := Jb_bounds m (rowB r) (rowQ r)
  rwa [row_idx] at this

theorem Am_mem : Abox.Mem Am := by
  apply boxMat_mem
  intro r c
  simp only [Alo, Ahi, depN_eq]
  exact Jb_bounds' (dep c) r

theorem lam0_pos (f : Fin 4) : (0 : ℝ) < lam0 f := by
  fin_cases f <;> simp [lam0] <;> norm_num

theorem cv_mem (r : Fin 14) : cv r ∈ Cbox.get r 0 := by
  have h1 : (clo r 0 : ℝ) ≤ cv r := by
    simp only [clo, cv, frN_eq]; push_cast
    apply neg_le_neg
    apply Finset.sum_le_sum; intro f _
    exact mul_le_mul_of_nonneg_left (Jb_bounds' (fr f) r).2 (lam0_pos f).le
  have h2 : cv r ≤ (chi r 0 : ℝ) := by
    simp only [chi, cv, frN_eq]; push_cast
    apply neg_le_neg
    apply Finset.sum_le_sum; intro f _
    exact mul_le_mul_of_nonneg_left (Jb_bounds' (fr f) r).1 (lam0_pos f).le
  show cv r ∈ (boxRect 14 1 clo chi).get r 0
  rw [boxRect, rect_get_ofFn r.isLt (by norm_num)]
  exact mem_ratIv h1 h2

theorem Am_det : Am.det ≠ 0 := by
  have h := lin_ok
  simp only [solveWithin, certWithin, Bool.and_eq_true] at h
  exact det_ne_zero_of_linCheck (B := Cbox) (B' := Matrix.of fun i _ => cv i) h.1 Am_mem
    (fun i j => by
      have : (j : ℕ) = 0 := by have := j.isLt; simp [Cbox, boxRect, IRect.ofFn] at this; omega
      show cv i ∈ Cbox.get i j
      rw [this]; exact cv_mem i)

/-- The solved coordinates. -/
noncomputable def xs14 : Fin 14 → ℝ := Am⁻¹ *ᵥ cv

theorem xs14_spec : Am *ᵥ xs14 = cv := by
  rw [xs14, mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 Am_det), one_mulVec]

theorem xs14_bounds : ∀ (i : Fin 14) (lo hi : ℚ), ((i : ℕ), 0, lo, hi) ∈ lbnds →
    (lo : ℝ) ≤ xs14 i ∧ xs14 i ≤ (hi : ℝ) :=
  (vec_bounds_of_solveWithin lin_ok rfl Am_mem cv_mem xs14_spec).2

attribute [irreducible] xs14

/-- Merge the fixed and solved coordinates (abstract in the solved vector, so lemmas about it
never unfold the solution). -/
def lamOf (x : Fin 14 → ℝ) : Fin 18 → ℝ :=
  ![lam0 0, x 0, x 1, x 2, x 3, x 4, lam0 1, x 5, x 6, x 7, x 8, x 9,
    lam0 2, x 10, x 11, lam0 3, x 12, x 13]

theorem lamOf_dep (x : Fin 14 → ℝ) (c : Fin 14) : lamOf x (dep c) = x c := by
  fin_cases c <;> rfl
theorem lamOf_fr (x : Fin 14 → ℝ) (f : Fin 4) : lamOf x (fr f) = lam0 f := by
  fin_cases f <;> rfl

/-- **The multiplier λ** (indexed by the 18 incidences). -/
noncomputable def lam : Fin 18 → ℝ := lamOf xs14

theorem lam_dep (c : Fin 14) : lam (dep c) = xs14 c := lamOf_dep _ c
theorem lam_fr (f : Fin 4) : lam (fr f) = lam0 f := lamOf_fr _ f

theorem sum_split (g : Fin 18 → ℝ) : ∑ m, g m = ∑ c, g (dep c) + ∑ f, g (fr f) := by
  simp [Fin.sum_univ_succ, dep, fr]
  ring

theorem lam_rows (r : Fin 14) : ∑ m, Jb m (rowB r) (rowQ r) * lam m = 0 := by
  have h := congrFun xs14_spec r
  simp only [mulVec, dotProduct, Am, cv] at h
  rw [sum_split]
  simp only [lam_dep, lam_fr]
  have e : ∑ f, Jb (fr f) (rowB r) (rowQ r) * (lam0 f : ℝ) =
      ∑ f, (lam0 f : ℝ) * Jb (fr f) (rowB r) (rowQ r) :=
    Finset.sum_congr rfl fun f _ => mul_comm _ _
  rw [e, h]; ring

/-- **b4.** Jᵀλ = 0 exactly: every body coordinate (b, q) of Σ_m λ_m ∇g_m vanishes. -/
theorem lam_ker (b : Fin 5) (q : Fin 3) : ∑ m, Jb m b q * lam m = 0 := by
  by_cases hbq : b = 4 ∧ q = 2
  · obtain ⟨rfl, rfl⟩ := hbq
    -- the dropped equation, from the flex
    have hflex : ∑ m, lam m * ∑ b, ∑ q, Jb m b q * dsym b q = 0 := by
      simp [flex]
    have hswap : ∑ m, lam m * ∑ b, ∑ q, Jb m b q * dsym b q =
        ∑ b, ∑ q, dsym b q * ∑ m, Jb m b q * lam m := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [hswap] at hflex
    have hz : ∀ b q, ¬(b = 4 ∧ q = 2) → ∑ m, Jb m b q * lam m = 0 := by
      intro b q hne
      have hr : 3 * b.val + q.val < 14 := by
        have := b.isLt; have := q.isLt
        by_contra hc
        apply hne
        constructor <;> ext <;> (simp; try omega)
      have := lam_rows ⟨3 * b.val + q.val, hr⟩
      have e1 : rowB ⟨3 * b.val + q.val, hr⟩ = b := by ext; simp [rowB]; try omega
      have e2 : rowQ ⟨3 * b.val + q.val, hr⟩ = q := by ext; simp [rowQ]; try omega
      rwa [e1, e2] at this
    have : dsym 4 2 * ∑ m, Jb m 4 2 * lam m = 0 := by
      rw [← hflex]
      rw [Finset.sum_eq_single (4 : Fin 5)]
      · rw [Finset.sum_eq_single (2 : Fin 3)]
        · intro q _ hq
          rw [hz 4 q (fun h => hq h.2), mul_zero]
        · simp
      · intro b _ hb
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [hz b q (fun h => hb h.1), mul_zero]
      · simp
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (ne_of_gt dsym_c5_pos)
    · exact h
  · have hr : 3 * b.val + q.val < 14 := by
      have := b.isLt; have := q.isLt
      by_contra hc
      apply hbq
      constructor <;> ext <;> (simp; try omega)
    have := lam_rows ⟨3 * b.val + q.val, hr⟩
    have e1 : rowB ⟨3 * b.val + q.val, hr⟩ = b := by ext; simp [rowB]; try omega
    have e2 : rowQ ⟨3 * b.val + q.val, hr⟩ = q := by ext; simp [rowQ]; try omega
    rwa [e1, e2] at this

def lbndsCover : Bool :=
  (List.range 14).all fun i => lbnds.any fun e =>
    e.1 == i && e.2.1 == 0 && decide ((301 : ℚ) / 10000 < e.2.2.1)

theorem lbnds_cover : lbndsCover = true := by native_decide

theorem pos_of_bounds (x : Fin 14 → ℝ)
    (hb : ∀ (i : Fin 14) (lo hi : ℚ), ((i : ℕ), 0, lo, hi) ∈ lbnds →
      (lo : ℝ) ≤ x i ∧ x i ≤ (hi : ℝ)) (i : Fin 14) : (301 / 10000 : ℝ) < x i := by
  have h := lbnds_cover
  simp only [lbndsCover, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨k, l, lo, hi⟩, he, ⟨hk, hl⟩, hlo⟩ := h i i.isLt
  simp only at hk hl hlo
  subst hk hl
  have := (hb i lo hi he).1
  have hlo' : ((301 / 10000 : ℚ) : ℝ) < lo := by exact_mod_cast hlo
  push_cast at hlo'
  linarith

theorem lamOf_gt (x : Fin 14 → ℝ) (hx : ∀ i, (301 / 10000 : ℝ) < x i) (m : Fin 18) :
    (301 / 10000 : ℝ) < lamOf x m := by
  fin_cases m <;> simp only [lamOf, lam0] <;> first | exact hx _ | norm_num

/-- **b4.** λ > 0.0301 for every incidence (math: min λ ≈ 0.030187). -/
theorem lam_pos (m : Fin 18) : (301 / 10000 : ℝ) < lam m :=
  lamOf_gt xs14 (pos_of_bounds xs14 xs14_bounds) m

end N6.Flex
