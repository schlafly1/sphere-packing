/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
a3, plain atoms of the global problem (realfp RealFPGridN6/Problem6.lean, n6Prob): the closest-pair
atoms (d_ij - t_1 ≤ -tiny) and the order atoms (t_k - t_{k+1} ≥ tiny) never hold in the box0
gauge (Box0R, Global/Normal.lean). d_ij denotes the angular distance of the centres.
-/
import N6.Global.Normal
import RealFPGridN6.Problem6
import RealFPGridXSound.X
import RealFPGridXSound.W

namespace N6.Global

open Real SphereTriangles Matrix Interval64 Interval64.KF RealFP RealFP.Grid RealFP.N6.P6

set_option linter.concreteInstances false

/-- The 15 variables (t_k, ψ_k, σ_k), k = 1..5, of the global problem. -/
noncomputable def xs15 (x : Fin 5 → ℝ × ℝ × ℝ) : List ℝ :=
  [(x 0).1, (x 0).2.1, (x 0).2.2, (x 1).1, (x 1).2.1, (x 1).2.2, (x 2).1, (x 2).2.1, (x 2).2.2,
   (x 3).1, (x 3).2.1, (x 3).2.2, (x 4).1, (x 4).2.1, (x 4).2.2]

theorem centreN_succ (x : Fin 5 → ℝ × ℝ × ℝ) (j : Fin 5) :
    centreN x j.succ = ![sin (x j).1 * cos (x j).2.1, sin (x j).1 * sin (x j).2.1, cos (x j).1] := by
  simp only [centreN, poseM, Fin.cases_succ, pose_ez]

theorem dot_centre (x : Fin 5 → ℝ × ℝ × ℝ) (a b : Fin 5) :
    dot (centreN x a.succ) (centreN x b.succ) =
      cos (x a).1 * cos (x b).1 + sin (x a).1 * sin (x b).1 * cos ((x b).2.1 - (x a).2.1) := by
  rw [centreN_succ, centreN_succ, cos_sub]; simp [dot]; ring

theorem t_ge {c : ℝ} {x : Fin 5 → ℝ × ℝ × ℝ} (hB : Box0R c x) (b : Fin 5) (hb : b ≠ 0) :
    (x 0).1 ≤ (x b).1 := by
  have h := hB.closest 0 b.succ (Fin.succ_ne_zero b).symm
  have hc0 : centreN x 0 = ez := by simp [centreN, poseM]
  rw [hc0, centreN_succ] at h
  simp [dot, ez] at h
  by_contra hlt; push Not at hlt
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (hB.t_mem b).1 (hB.t_mem 0).2 hlt
  linarith

theorem dist_ge {c : ℝ} {x : Fin 5 → ℝ × ℝ × ℝ} (hB : Box0R c x) (a b : Fin 5) (hab : a ≠ b) :
    (x 0).1 ≤ arccos (cos (x a).1 * cos (x b).1 + sin (x a).1 * sin (x b).1 *
      cos ((x b).2.1 - (x a).2.1)) := by
  have h := hB.closest a.succ b.succ (fun e => hab (Fin.succ_injective _ e))
  rw [dot_centre] at h
  calc (x 0).1 = arccos (cos (x 0).1) := (Real.arccos_cos (hB.t_mem 0).1 (hB.t_mem 0).2).symm
    _ ≤ _ := Real.arccos_le_arccos h

/-- **a3**: in the box0 gauge no plain atom of the global problem holds. -/
theorem plain_not_holds {c : ℝ} {x : Fin 5 → ℝ × ℝ × ℝ} (hB : Box0R c x) (g : Goals)
    (hg : 0 < g.tiny) : ∀ a ∈ plainAtoms g, ¬ a.Holds (xs15 x) := by
  intro a ha hh
  have hg' : (0 : ℝ) < (g.tiny : ℝ) := by exact_mod_cast hg
  simp only [plainAtoms, List.mem_append, List.mem_map] at ha
  rcases ha with ⟨⟨i, j⟩, hp, rfl⟩ | ⟨k, hk, rfl⟩
  · simp only [List.mem_filter, pairs, List.mem_flatMap, List.mem_range, List.mem_map,
      decide_eq_true_eq, ne_eq, Prod.mk.injEq] at hp
    obtain ⟨⟨i', hi', j', ⟨hj', hij'⟩, hi, hj⟩, hne⟩ := hp
    subst hi hj
    simp only [GAtom.Holds, GAtom.P, ite_true] at hh
    have T1 := t_ge hB 1 (by decide)
    have T2 := t_ge hB 2 (by decide)
    have T3 := t_ge hB 3 (by decide)
    have T4 := t_ge hB 4 (by decide)
    have D01 := dist_ge hB 0 1 (by decide)
    have D02 := dist_ge hB 0 2 (by decide)
    have D03 := dist_ge hB 0 3 (by decide)
    have D04 := dist_ge hB 0 4 (by decide)
    have D12 := dist_ge hB 1 2 (by decide)
    have D13 := dist_ge hB 1 3 (by decide)
    have D14 := dist_ge hB 1 4 (by decide)
    have D23 := dist_ge hB 2 3 (by decide)
    have D24 := dist_ge hB 2 4 (by decide)
    have D34 := dist_ge hB 3 4 (by decide)
    interval_cases i' <;> interval_cases j' <;>
      simp only [pairExprs, tri, IExpr.denote, xs15, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
        Nat.zero_eq, beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true, ite_false,
        List.getD_cons_zero, List.getD_cons_succ, Rat.cast_neg] at hh <;>
      first | linarith | (simp at hne; done) | omega
  · simp only [List.mem_range] at hk
    simp only [GAtom.Holds, GAtom.P, Bool.false_eq_true, ite_false] at hh
    have ho := hB.order
    interval_cases k <;> simp [tri, IExpr.denote, xs15] at hh <;> linarith [ho.1, ho.2.1, ho.2.2]

/-- What the global certificate gives in the box0 gauge: a tab atom or the collar family. -/
theorem xholds_box0 {c : ℝ} {x : Fin 5 → ℝ × ℝ × ℝ} (hB : Box0R c x) (g : Goals) (hg : 0 < g.tiny)
    (auto : Bool) (Ts : List XTab) (h : XHolds (n6Prob g auto) Ts (xs15 x)) :
    (∃ ta ∈ tabAtoms, ∃ T, Ts[ta.tab]? = some T ∧ TabAtomHolds ta T (xs15 x)) ∨
      FamHolds (collarFam g) (xs15 x) := by
  rcases h with h | h | h
  · obtain ⟨a, ha, hh⟩ := (anyHolds_iff _ _).1 h
    exact (plain_not_holds hB g hg a ha hh).elim
  · exact Or.inl h
  · obtain ⟨F, hF, hh⟩ := h
    simp only [n6Prob, List.mem_singleton] at hF
    exact Or.inr (hF ▸ hh)

/-- In the box0 gauge every two centres are at least 2r apart (a4 caps input). -/
theorem pair_sep {c : ℝ} {x : Fin 5 → ℝ × ℝ × ℝ} (hB : Box0R c x) (i j : Fin 6) (hij : i ≠ j) :
    dot (centreN x i) (centreN x j) ≤ cos2r c :=
  (hB.closest i j hij).trans (hB.cap 0)

end N6.Global
