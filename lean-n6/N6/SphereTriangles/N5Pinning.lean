/- Vendored from schlafly1/sphere-packing lean/SphereTriangles/N5Pinning.lean at commit 7cac3e1
   (ported from Lean v4.35.0-rc2 with the module system to v4.36.0 without it: removed
   'module', 'public meta import' and '@[expose] public section'; 'public import' -> 'import';
   imports renamed SphereTriangles.* -> N6.SphereTriangles.*). Otherwise unchanged. -/
/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  N = 5 analytic reduction, step 1 ("pinning the minimum-distance pair", docstring of the former `n5_far.py`, §2):
  among any 5 vectors in ℝ³ two have nonnegative inner product, i.e. for 5 triangle centres the
  minimum pairwise distance satisfies d_min = t₁ ≤ 90°. (Pairwise obtuse families in ℝ³ have at
  most 4 members.)
-/

import N6.SphereTriangles.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs



namespace SphereTriangles

lemma dot_self_nonneg' (x : Vec3) : 0 ≤ dot x x := by
  unfold dot; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem five_vectors_nonneg_dot (v : Fin 5 → Vec3) : ∃ i j, i ≠ j ∧ 0 ≤ dot (v i) (v j) := by
  by_contra hcon
  push_neg at hcon
  set w : Fin 4 → Vec3 := fun i => v i.castSucc with hw
  have hli : ¬ LinearIndependent ℝ w := by
    intro h
    have := h.fintype_card_le_finrank
    simp [Module.finrank_fin_fun] at this
  obtain ⟨g, hg, k, hk⟩ := Fintype.not_linearIndependent_iff.1 hli
  have d : ∀ i j : Fin 4, i ≠ j → dot (w i) (w j) < 0 := fun i j h =>
    hcon _ _ (fun e => h (Fin.castSucc_injective _ e))
  have d4 : ∀ i : Fin 4, dot (w i) (v 4) < 0 := fun i =>
    hcon _ _ (by intro e; have := congrArg Fin.val e; simp at this; omega)
  -- coordinates of the relation
  have rel : ∀ c : Fin 3, g 0 * w 0 c + g 1 * w 1 c + g 2 * w 2 c + g 3 * w 3 c = 0 := by
    intro c; have := congrFun hg c; simpa [Fin.sum_univ_four] using this
  set p : Fin 4 → ℝ := fun i => max (g i) 0
  set n : Fin 4 → ℝ := fun i => max (-g i) 0
  have hp : ∀ i, 0 ≤ p i := fun i => le_max_right _ _
  have hn : ∀ i, 0 ≤ n i := fun i => le_max_right _ _
  have hpn : ∀ i, g i = p i - n i := fun i => by
    simp only [p, n]; rcases le_total (g i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hpn0 : ∀ i, p i * n i = 0 := fun i => by
    simp only [p, n]; rcases le_total (g i) 0 with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_right (by linarith : -g i ≤ 0)]; ring
  set u : Vec3 := fun c => p 0 * w 0 c + p 1 * w 1 c + p 2 * w 2 c + p 3 * w 3 c
  have hu' : ∀ c, u c = n 0 * w 0 c + n 1 * w 1 c + n 2 * w 2 c + n 3 * w 3 c := by
    intro c; have := rel c; simp only [hpn] at this; simp only [u]; linarith
  -- u·u = Σ p_i n_j (w_i·w_j) ≤ 0
  have uu : dot u u = ∑ i : Fin 4, ∑ j : Fin 4, p i * n j * dot (w i) (w j) := by
    have : dot u u = dot u (fun c => n 0 * w 0 c + n 1 * w 1 c + n 2 * w 2 c + n 3 * w 3 c) := by
      congr 1; funext c; exact hu' c
    rw [this]; simp only [dot, u, Fin.sum_univ_four]; ring
  have term : ∀ i j : Fin 4, p i * n j * dot (w i) (w j) ≤ 0 := by
    intro i j
    by_cases h : i = j
    · subst h; rw [hpn0, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hp i) (hn j)) (d i j h).le
  have uu0 : dot u u ≤ 0 := by
    rw [uu]; exact Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => term i j
  have u0 : ∀ c, u c = 0 := by
    have hz : dot u u = 0 := le_antisymm uu0 (dot_self_nonneg' u)
    unfold dot at hz
    intro c
    have a := mul_self_nonneg (u 0); have b := mul_self_nonneg (u 1); have e := mul_self_nonneg (u 2)
    match c with
    | 0 => exact mul_self_eq_zero.1 (by linarith)
    | 1 => exact mul_self_eq_zero.1 (by linarith)
    | 2 => exact mul_self_eq_zero.1 (by linarith)
  -- dot with v 4
  have zp : p 0 * dot (w 0) (v 4) + p 1 * dot (w 1) (v 4) + p 2 * dot (w 2) (v 4)
      + p 3 * dot (w 3) (v 4) = 0 := by
    have : dot u (v 4) = 0 := by simp [dot, u0]
    rw [← this]; simp only [dot, u]; ring
  have zn : n 0 * dot (w 0) (v 4) + n 1 * dot (w 1) (v 4) + n 2 * dot (w 2) (v 4)
      + n 3 * dot (w 3) (v 4) = 0 := by
    have : dot u (v 4) = 0 := by simp [dot, u0]
    rw [← this]; simp only [dot, hu']; ring
  have allp : ∀ i, p i = 0 := by
    have t := fun i => mul_nonpos_of_nonneg_of_nonpos (hp i) (d4 i).le
    intro i
    have key : p i * dot (w i) (v 4) = 0 := by
      match i with
      | 0 => linarith [t 0, t 1, t 2, t 3]
      | 1 => linarith [t 0, t 1, t 2, t 3]
      | 2 => linarith [t 0, t 1, t 2, t 3]
      | 3 => linarith [t 0, t 1, t 2, t 3]
    rcases mul_eq_zero.1 key with h | h
    · exact h
    · exact absurd h (d4 i).ne
  have alln : ∀ i, n i = 0 := by
    have t := fun i => mul_nonpos_of_nonneg_of_nonpos (hn i) (d4 i).le
    intro i
    have key : n i * dot (w i) (v 4) = 0 := by
      match i with
      | 0 => linarith [t 0, t 1, t 2, t 3]
      | 1 => linarith [t 0, t 1, t 2, t 3]
      | 2 => linarith [t 0, t 1, t 2, t 3]
      | 3 => linarith [t 0, t 1, t 2, t 3]
    rcases mul_eq_zero.1 key with h | h
    · exact h
    · exact absurd h (d4 i).ne
  exact hk (by rw [hpn, allp, alln]; ring)

end SphereTriangles
