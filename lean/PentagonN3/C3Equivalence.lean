/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The two `C₃` descriptions of the icosahedral optimal packing are the same packing.

Fix the `C₃` axis `W = n₀ × n₂` (`n_k` the edge normals of the standard pentagon `pentN`), the
common corner of the three `120°` lunes. Exact coordinates live in `ℚ(√5, sin 72°)`.

* `c3North = modelPacking false false false = (pentN, pentX1, pentX4)`: every center has
  `⟨c, W⟩ > 0` and `⟨c, W⟩² = (5 - 2√5)/15 · |W|²`, i.e. colatitude `θ*` with
  `cos² θ* = (5 - 2√5)/15`; in every pentagon the two vertices `v₁, v₂` are the (tied) highest
  vertices along `W`, so the midpoint of the edge `v₁v₂` faces the pole `W` (spin `0`).
* `c3South = (pentY0, pentX2, pentX3)`: every center has `⟨c, W⟩ < 0` with the same square
  (colatitude `π - θ*`); in every pentagon the vertex `v₄` is the unique highest vertex along `W`,
  so a vertex faces the pole (spin `36°`).

Main results:
* `frameY0_halfTurn`: `frameY0` is a rotation by `180°`: an involution, not the identity, trace
  `-1`, fixing the axis `n₀ + n₂ ⟂ W` and reversing `W` (and its matrix lies in `SO(3)`, as for
  every `Frame`, by `Frame.toMatrix_mem_specialOrthogonalGroup`).
* `c3South_isImage_c3North`: `c3South` is the image of `c3North` under `frameY0`, with pentagons
  `1, 2` swapped and no vertex relabeling.
* `c3North_isImage_icosahedral`, `c3South_congruent_icosahedral`: both are the icosahedral packing.
* `c3North_C3`: `frameX1` (fixing `W`) maps `c3North` to itself, cyclically permuting pentagons.
-/
module

public import PentagonN3.Uniqueness
public meta import PentagonN3.Uniqueness

@[expose] public section

namespace PentagonN3

open Fin.CommRing

noncomputable section

open RegularPentagon ThreePentagonPacking

/-! ### The explicit half-turn `frameY0` -/

lemma frameY0_act_axis : frameY0.act (nrm0 + nrm2) = nrm0 + nrm2 := by
  rw [Frame.act_add, frameY0_act_nrm0, frameY0_act_nrm2, add_comm]

lemma frameX1_act_wAxis : frameX1.act wAxis = wAxis := by
  rw [← cross_nrm0_nrm2, Frame.act_cross, frameX1_act_nrm0, frameX1_act_nrm2, cross_swap]
  funext i
  induction i using fin3_cases <;>
    simp only [cross_apply_zero, cross_apply_one, cross_apply_two, Pi.neg_apply, Pi.sub_apply] <;>
    ring

lemma frameY0_act_wAxis : frameY0.act wAxis = -wAxis := by
  rw [← cross_nrm0_nrm2, Frame.act_cross, frameY0_act_nrm0, frameY0_act_nrm2, cross_swap]

lemma axis_dot_wAxis : dot (nrm0 + nrm2) wAxis = 0 := by
  rw [← cross_nrm0_nrm2, dot_comm, dot_add_right, dot_comm, dot_cross_left_self, dot_comm,
    dot_cross_right_self, add_zero]

lemma frameY0_trace : frameY0.a 0 + frameY0.b 1 + frameY0.c 2 = -1 := by
  simp only [frameY0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

lemma wAxis_ne_zero : wAxis ≠ 0 := by
  intro h
  have := dot_wAxis_self
  rw [h] at this
  simp [dot] at this
  norm_num at this

/-- **`frameY0` is a half-turn.** It is an involution and not the identity (so, being in `SO(3)`, a
rotation by `180°`), its trace is `-1`, it fixes the axis `n₀ + n₂`, which is orthogonal to `W`,
and it reverses `W`. -/
theorem frameY0_halfTurn :
    (∀ x, frameY0.act (frameY0.act x) = x) ∧ frameY0.act wAxis ≠ wAxis ∧
      frameY0.a 0 + frameY0.b 1 + frameY0.c 2 = -1 ∧
      frameY0.act (nrm0 + nrm2) = nrm0 + nrm2 ∧ dot (nrm0 + nrm2) wAxis = 0 ∧
      frameY0.act wAxis = -wAxis ∧ frameY0.toMatrix ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine ⟨frameY0_act_act, ?_, frameY0_trace, frameY0_act_axis, axis_dot_wAxis,
    frameY0_act_wAxis, frameY0.toMatrix_mem_specialOrthogonalGroup⟩
  rw [frameY0_act_wAxis]
  intro h
  apply wAxis_ne_zero
  have h2 : (2 : ℝ) • wAxis = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### The two descriptions -/

/-- The North description: `(θ*, spin 0)`, edge midpoints facing `W`. -/
def c3North : ThreePentagonPacking (Real.arctan 2) := modelPacking false false false

lemma c3South_disj01 : DisjointInteriors pentY0 pentX2 :=
  disjoint_of_antiparallel pentY0 pentX2 2 0 (by rw [pentX2_normal0, pentY0_normal2])
lemma c3South_disj12 : DisjointInteriors pentX2 pentX3 :=
  disjoint_of_antiparallel pentX2 pentX3 2 0 (by rw [pentX3_normal0, pentX2_normal2, neg_sub])
lemma c3South_disj20 : DisjointInteriors pentX3 pentY0 :=
  disjoint_of_antiparallel pentX3 pentY0 2 0 (by rw [pentY0_normal0, pentX3_normal2, neg_neg])

/-- The South description: `(π - θ*, spin 36°)`, vertices facing `W`. -/
def c3South : ThreePentagonPacking (Real.arctan 2) :=
  ThreePentagonPacking.mk3 pentY0 pentX2 pentX3 c3South_disj01 c3South_disj12 c3South_disj20

lemma c3North_pent0 : c3North.pent 0 = pentN := rfl
lemma c3North_pent1 : c3North.pent 1 = pentX1 := rfl
lemma c3North_pent2 : c3North.pent 2 = pentX4 := rfl
lemma c3South_pent0 : c3South.pent 0 = pentY0 := rfl
lemma c3South_pent1 : c3South.pent 1 = pentX2 := rfl
lemma c3South_pent2 : c3South.pent 2 = pentX3 := rfl

/-- `0 ↦ 2, 1 ↦ 0, 2 ↦ 1`. -/
def perm201 : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
lemma perm201_0 : perm201 0 = 2 := rfl
lemma perm201_1 : perm201 1 = 0 := rfl
lemma perm201_2 : perm201 2 = 1 := rfl

/-- Unfold the two descriptions, the permutations and the zero shift. -/
local macro "c3_simp" : tactic => `(tactic| simp only [c3North_pent0, c3North_pent1,
  c3North_pent2, c3South_pent0, c3South_pent1, c3South_pent2, perm021_0, perm021_1, perm021_2,
  perm201_0, perm201_1, perm201_2, Pi.zero_apply, zero_add])

/-- **The two `C₃` descriptions are the same packing**: `c3South` is the image of `c3North` under
the half-turn `frameY0` (pentagon `0 ↦ 0`, `1 ↦ 2`, `2 ↦ 1`; vertex labels unchanged). -/
theorem c3South_isImage_c3North : c3South.IsImage c3North frameY0 perm021 0 := by
  apply IsImage.of_normals
  · refine fin3_forall ?_ ?_ ?_
    · c3_simp
      rw [pentY0_normal0, pentN_normal0, frameY0_act_nrm0]
    · c3_simp
      rw [pentX2_normal0, pentX4_normal0, Frame.act_neg, frameY0_act_nrm2]
    · c3_simp
      rw [pentX3_normal0, pentX1_normal0, Frame.act_sub, frameY0_act_nrm0, frameY0_act_nrm2]
  · refine fin3_forall ?_ ?_ ?_
    · c3_simp
      rw [pentY0_normal2, pentN_normal2, frameY0_act_nrm2]
    · c3_simp
      rw [pentX2_normal2, pentX4_normal2, Frame.act_sub, frameY0_act_nrm0, frameY0_act_nrm2]
    · c3_simp
      rw [pentX3_normal2, pentX1_normal2, Frame.act_neg, frameY0_act_nrm0]

/-- The North description is literally the icosahedral packing (identity rotation, vertex labels of
pentagons `1, 2` shifted by `3, 1`). -/
theorem c3North_isImage_icosahedral :
    c3North.IsImage icosahedralPacking frameN (Equiv.refl _) ![0, 3, 1] :=
  model_FFF_isImage_icosahedral

theorem c3South_congruent_c3North : c3South.Congruent c3North :=
  c3South_isImage_c3North.congruent

theorem c3South_congruent_icosahedral : c3South.Congruent icosahedralPacking :=
  c3South_congruent_c3North.trans c3North_isImage_icosahedral.congruent

/-- `C₃` symmetry of the North description: `frameX1` fixes `W` and maps pentagon `i - 1` to
pentagon `i`. -/
theorem c3North_C3 : frameX1.act wAxis = wAxis ∧ c3North.IsImage c3North frameX1 perm201 0 := by
  refine ⟨frameX1_act_wAxis, ?_⟩
  apply IsImage.of_normals
  · refine fin3_forall ?_ ?_ ?_
    · c3_simp
      rw [pentN_normal0, pentX4_normal0, Frame.act_neg, frameX1_act_nrm2, neg_neg]
    · c3_simp
      rw [pentX1_normal0, pentN_normal0, frameX1_act_nrm0]
    · c3_simp
      rw [pentX4_normal0, pentX1_normal0, Frame.act_sub, frameX1_act_nrm0, frameX1_act_nrm2]
      abel
  · refine fin3_forall ?_ ?_ ?_
    · c3_simp
      rw [pentN_normal2, pentX4_normal2, Frame.act_sub, frameX1_act_nrm0, frameX1_act_nrm2]
      abel
    · c3_simp
      rw [pentX1_normal2, pentN_normal2, frameX1_act_nrm2]
    · c3_simp
      rw [pentX4_normal2, pentX1_normal2, Frame.act_neg, frameX1_act_nrm0, neg_sub]

/-! ### Colatitude and spin -/

lemma fin5_forall {p : Fin 5 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) :
    ∀ k, p k := by
  intro k; fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

lemma colat_coeff_pos : 0 < 6 * s1 * sqrt5 / 25 - 2 * s1 / 5 := by
  have hs := s1_pos
  have h5 := sqrt5_gt_two
  have : 0 < s1 * (6 * sqrt5 / 25 - 2 / 5) := mul_pos hs (by linarith)
  linarith

lemma colat_coeff_sq :
    (6 * s1 * sqrt5 / 25 - 2 * s1 / 5) ^ 2 = (5 - 2 * sqrt5) / 15 * dot wAxis wAxis := by
  rw [dot_wAxis_self]
  linear_combination (36 * sqrt5 ^ 2 / 625 - 24 * sqrt5 / 125 + 4 / 25) * s1_sq +
    (9 * sqrt5 / 1250 + 3 / 250) * sqrt5_sq

/-- Profile of a North pentagon: center at colatitude `θ*`, edge `v₁v₂` on top. -/
lemma north_profile (P : RegularPentagon (Real.arctan 2))
    (hc : dot P.center wAxis = 6 * s1 * sqrt5 / 25 - 2 * s1 / 5)
    (h0 : dot (P.vertex 0) wAxis = -6 * s1 * sqrt5 / 25 + 2 * s1 / 5)
    (h1 : dot (P.vertex 1) wAxis = 2 * s1 * sqrt5 / 25 + 2 * s1 / 5)
    (h2 : dot (P.vertex 2) wAxis = 2 * s1 * sqrt5 / 25 + 2 * s1 / 5)
    (h3 : dot (P.vertex 3) wAxis = -6 * s1 * sqrt5 / 25 + 2 * s1 / 5)
    (h4 : dot (P.vertex 4) wAxis = -2 * s1 * sqrt5 / 25 - 2 * s1 / 5) :
    0 < dot P.center wAxis ∧
      dot P.center wAxis ^ 2 = (5 - 2 * sqrt5) / 15 * dot wAxis wAxis ∧
      dot (P.vertex 1) wAxis = dot (P.vertex 2) wAxis ∧
      ∀ k, k ≠ 1 → k ≠ 2 → dot (P.vertex k) wAxis < dot (P.vertex 1) wAxis := by
  have hs := s1_pos
  have h5 := sqrt5_gt_two
  have hp : 0 < s1 * sqrt5 := mul_pos hs (by linarith)
  refine ⟨hc ▸ colat_coeff_pos, by rw [hc]; exact colat_coeff_sq, by rw [h1, h2], ?_⟩
  refine fin5_forall ?_ ?_ ?_ ?_ ?_
  · intro _ _; rw [h0, h1]; linarith
  · intro h; exact absurd rfl h
  · intro _ h; exact absurd rfl h
  · intro _ _; rw [h3, h1]; linarith
  · intro _ _; rw [h4, h1]; linarith

/-- Profile of a South pentagon: center at colatitude `π - θ*`, vertex `v₄` uniquely on top. -/
lemma south_profile (P : RegularPentagon (Real.arctan 2))
    (hc : dot P.center wAxis = -6 * s1 * sqrt5 / 25 + 2 * s1 / 5)
    (h0 : dot (P.vertex 0) wAxis = 6 * s1 * sqrt5 / 25 - 2 * s1 / 5)
    (h1 : dot (P.vertex 1) wAxis = -2 * s1 * sqrt5 / 25 - 2 * s1 / 5)
    (h2 : dot (P.vertex 2) wAxis = -2 * s1 * sqrt5 / 25 - 2 * s1 / 5)
    (h3 : dot (P.vertex 3) wAxis = 6 * s1 * sqrt5 / 25 - 2 * s1 / 5)
    (h4 : dot (P.vertex 4) wAxis = 2 * s1 * sqrt5 / 25 + 2 * s1 / 5) :
    dot P.center wAxis < 0 ∧
      dot P.center wAxis ^ 2 = (5 - 2 * sqrt5) / 15 * dot wAxis wAxis ∧
      ∀ k, k ≠ 4 → dot (P.vertex k) wAxis < dot (P.vertex 4) wAxis := by
  have hs := s1_pos
  have h5 := sqrt5_gt_two
  have hp : 0 < s1 * sqrt5 := mul_pos hs (by linarith)
  have hcp := colat_coeff_pos
  have hq : 0 < s1 * (4 / 5 - 4 * sqrt5 / 25) := mul_pos hs (by linarith [sqrt5_lt_three])
  refine ⟨by rw [hc]; linarith, ?_, ?_⟩
  · rw [hc, ← colat_coeff_sq]; ring
  refine fin5_forall ?_ ?_ ?_ ?_ ?_
  · intro _; rw [h0, h4]; linarith
  · intro _; rw [h1, h4]; linarith
  · intro _; rw [h2, h4]; linarith
  · intro _; rw [h3, h4]; linarith
  · intro h; exact absurd rfl h

/-- **North description** `(θ*, spin 0)`: every pentagon of `c3North` has its center at colatitude
`θ*` from `W` (`⟨c, W⟩ > 0`, `cos² θ* = (5 - 2√5)/15`) and the edge `v₁v₂` facing `W`. -/
theorem c3North_profile (i : Fin 3) :
    0 < dot (c3North.pent i).center wAxis ∧
      dot (c3North.pent i).center wAxis ^ 2 = (5 - 2 * sqrt5) / 15 * dot wAxis wAxis ∧
      dot ((c3North.pent i).vertex 1) wAxis = dot ((c3North.pent i).vertex 2) wAxis ∧
      ∀ k, k ≠ 1 → k ≠ 2 →
        dot ((c3North.pent i).vertex k) wAxis < dot ((c3North.pent i).vertex 1) wAxis := by
  revert i
  refine fin3_forall ?_ ?_ ?_
  · rw [c3North_pent0]
    exact north_profile pentN frameN_c_dot_wAxis height_N_0 height_N_1 height_N_2 height_N_3
      height_N_4
  · rw [c3North_pent1]
    exact north_profile pentX1 frameX1_c_dot_wAxis height_X1_0 height_X1_1 height_X1_2
      height_X1_3 height_X1_4
  · rw [c3North_pent2]
    exact north_profile pentX4 frameX4_c_dot_wAxis height_X4_0 height_X4_1 height_X4_2
      height_X4_3 height_X4_4

/-- **South description** `(π - θ*, spin 36°)`: every pentagon of `c3South` has its center at
colatitude `π - θ*` from `W` and the vertex `v₄` facing `W`. -/
theorem c3South_profile (i : Fin 3) :
    dot (c3South.pent i).center wAxis < 0 ∧
      dot (c3South.pent i).center wAxis ^ 2 = (5 - 2 * sqrt5) / 15 * dot wAxis wAxis ∧
      ∀ k, k ≠ 4 →
        dot ((c3South.pent i).vertex k) wAxis < dot ((c3South.pent i).vertex 4) wAxis := by
  revert i
  refine fin3_forall ?_ ?_ ?_
  · rw [c3South_pent0]
    exact south_profile pentY0 frameY0_c_dot_wAxis height_Y0_0 height_Y0_1 height_Y0_2
      height_Y0_3 height_Y0_4
  · rw [c3South_pent1]
    exact south_profile pentX2 frameX2_c_dot_wAxis height_X2_0 height_X2_1 height_X2_2
      height_X2_3 height_X2_4
  · rw [c3South_pent2]
    exact south_profile pentX3 frameX3_c_dot_wAxis height_X3_0 height_X3_1 height_X3_2
      height_X3_3 height_X3_4

/-- **The two `C₃` descriptions coincide.** `(θ*, spin 0)` (`c3North`) and `(π - θ*, spin 36°)`
(`c3South`) are related by the explicit half-turn `frameY0` about `n₀ + n₂ ⟂ W`, and both are the
icosahedral packing. -/
theorem c3_descriptions_same :
    c3South.IsImage c3North frameY0 perm021 0 ∧ frameY0.act wAxis = -wAxis ∧
      (∀ x, frameY0.act (frameY0.act x) = x) ∧ c3North.Congruent icosahedralPacking ∧
      c3South.Congruent icosahedralPacking :=
  ⟨c3South_isImage_c3North, frameY0_act_wAxis, frameY0_act_act,
    c3North_isImage_icosahedral.congruent, c3South_congruent_icosahedral⟩

end

end PentagonN3
