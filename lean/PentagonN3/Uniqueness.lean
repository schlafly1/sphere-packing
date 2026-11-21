/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The equality case `R = arctan 2`: classification of optimal packings.

**Correction to the expected uniqueness statement.** The optimal packing is *not* unique up to
rotation. Each pentagon sits in one of the three `120°` lunes cut out by the separating meridians,
wedged into one of the two corners (`±W`, the common axis) of its lune, with a skip-two pair of edges
on the two bounding meridians. The three corner choices are independent, and *every* choice is a
packing (adjacent pentagons lie on opposite sides of their common meridian). Up to rotation and
relabeling there are exactly two classes:
* all three in the same corner: the icosahedral packing (`icosahedralPacking`), C3v-symmetric,
  centers pairwise at inner product `-1/√5`;
* one pentagon in the opposite corner: `mixedPacking`, with center inner products
  `-1/√5, √5/15 - 2/3, √5/15 - 2/3`. It is not congruent to the icosahedral packing.

Main results:
* `pentagon_rigid`: a regular pentagon of circumradius `arctan 2` is determined (with its vertex
  labels) by one skip-two pair of its edge normals.
* `n3_equality_models`: every optimal packing is the image under a rotation of one of eight explicit
  model packings `modelPacking f₀ f₁ f₂` (corner choices), with vertex labels shifted.
* `n3_equality_classification`: every optimal packing is congruent (rotation + relabeling of the
  pentagons + cyclic relabeling of vertices) to `icosahedralPacking` or to `mixedPacking`.
* `mixedPacking_not_congruent_icosahedral`, `icosahedral_not_congruent_mixedPacking`,
  `n3_equality_not_unique`: the second class is genuinely different.
* `n3_equality_unique_of_center_dots`: an optimal packing whose centers are pairwise at inner
  product `-1/√5` is congruent to the icosahedral packing.
-/
module

public import PentagonN3.ConeEquality
public meta import PentagonN3.ConeEquality
public import PentagonN3.Models
public meta import PentagonN3.Models

@[expose] public section

namespace PentagonN3

open Fin.CommRing

noncomputable section

open RegularPentagon

/-! ### Rigidity of a single pentagon -/

lemma act_frameN (x : Vec3) : frameN.act x = x := by
  funext i; induction i using fin3_cases <;>
    simp only [Frame.act, comb, frameN, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] <;> ring

/-- Every vertex of a pentagon of circumradius `arctan 2` is a fixed combination of a skip-two pair of
its normals and their cross product. -/
lemma vertex_decomp (P : RegularPentagon (Real.arctan 2)) (k j : Fin 5) :
    P.vertex (j + k) = dA j • P.normal k + dB j • P.normal (k + 2) +
      dG j • cross (P.normal k) (P.normal (k + 2)) := by
  rw [vertex_eq_act, std_vertex_decomp, normal_eq_act P k, normal_eq_act P (k + 2), std_normal,
    std_normal, Frame.act_add, Frame.act_add, Frame.act_smul, Frame.act_smul, Frame.act_smul,
    Frame.act_cross]

/-- **Rigidity.** A regular pentagon of circumradius `arctan 2` is determined, together with its
vertex labels, by one skip-two pair of its edge normals: if `n_k(P) = n_0(Q)` and
`n_{k+2}(P) = n_2(Q)`, then `v_{j+k}(P) = v_j(Q)` for all `j`. -/
theorem pentagon_rigid {P Q : RegularPentagon (Real.arctan 2)} (k : Fin 5)
    (h0 : P.normal k = Q.normal 0) (h2 : P.normal (k + 2) = Q.normal 2) (j : Fin 5) :
    P.vertex (j + k) = Q.vertex j := by
  have hQ := vertex_decomp Q 0 j
  rw [add_zero, zero_add] at hQ
  rw [vertex_decomp P k j, h0, h2, hQ]

lemma vertex_eq_of_normals {P M : RegularPentagon (Real.arctan 2)} {G : Frame} (k : Fin 5)
    (h0 : P.normal k = G.act (M.normal 0)) (h2 : P.normal (k + 2) = G.act (M.normal 2))
    (j : Fin 5) : P.vertex (j + k) = G.act (M.vertex j) := by
  rw [← vertex_rotate]
  exact pentagon_rigid k (by rw [normal_rotate]; exact h0) (by rw [normal_rotate]; exact h2) j

/-- To exhibit `Q` as an image of `P` it suffices to match one skip-two pair of normals per
pentagon. -/
lemma ThreePentagonPacking.IsImage.of_normals {Q P : ThreePentagonPacking (Real.arctan 2)}
    {G : Frame} {σ : Equiv.Perm (Fin 3)} {s : Fin 3 → Fin 5}
    (h0 : ∀ i, (Q.pent i).normal (s i) = G.act ((P.pent (σ i)).normal 0))
    (h2 : ∀ i, (Q.pent i).normal (s i + 2) = G.act ((P.pent (σ i)).normal 2)) :
    Q.IsImage P G σ s := fun i k => vertex_eq_of_normals (s i) (h0 i) (h2 i) k

/-- Relabeling only (identity rotation, no vertex shift). -/
lemma ThreePentagonPacking.IsImage.of_eq {R : ℝ} {Q P : ThreePentagonPacking R}
    {σ : Equiv.Perm (Fin 3)} (h : ∀ i, Q.pent i = P.pent (σ i)) : Q.IsImage P frameN σ 0 := by
  intro i k
  rw [Pi.zero_apply, add_zero, act_frameN, h i]

/-! ### The model pentagons and packings -/

/-- Model pentagon with frame `frameX1`. -/
def pentX1 : RegularPentagon (Real.arctan 2) := ⟨frameX1⟩
/-- Model pentagon with frame `frameX2`. -/
def pentX2 : RegularPentagon (Real.arctan 2) := ⟨frameX2⟩
/-- Model pentagon with frame `frameX3`. -/
def pentX3 : RegularPentagon (Real.arctan 2) := ⟨frameX3⟩
/-- Model pentagon with frame `frameX4`. -/
def pentX4 : RegularPentagon (Real.arctan 2) := ⟨frameX4⟩
/-- Model pentagon with frame `frameY0`. -/
def pentY0 : RegularPentagon (Real.arctan 2) := ⟨frameY0⟩

lemma pentN_normal0 : pentN.normal 0 = nrm0 := std_normal 0
lemma pentN_normal2 : pentN.normal 2 = nrm2 := std_normal 2
lemma pentX1_normal0 : pentX1.normal 0 = nrm2 - nrm0 := by
  rw [normal_eq_act, std_normal]; exact frameX1_act_nrm0
lemma pentX1_normal2 : pentX1.normal 2 = -nrm0 := by
  rw [normal_eq_act, std_normal]; exact frameX1_act_nrm2
lemma pentX2_normal0 : pentX2.normal 0 = -nrm0 := by
  rw [normal_eq_act, std_normal]; exact frameX2_act_nrm0
lemma pentX2_normal2 : pentX2.normal 2 = nrm2 - nrm0 := by
  rw [normal_eq_act, std_normal]; exact frameX2_act_nrm2
lemma pentX3_normal0 : pentX3.normal 0 = nrm0 - nrm2 := by
  rw [normal_eq_act, std_normal]; exact frameX3_act_nrm0
lemma pentX3_normal2 : pentX3.normal 2 = -nrm2 := by
  rw [normal_eq_act, std_normal]; exact frameX3_act_nrm2
lemma pentX4_normal0 : pentX4.normal 0 = -nrm2 := by
  rw [normal_eq_act, std_normal]; exact frameX4_act_nrm0
lemma pentX4_normal2 : pentX4.normal 2 = nrm0 - nrm2 := by
  rw [normal_eq_act, std_normal]; exact frameX4_act_nrm2
lemma pentY0_normal0 : pentY0.normal 0 = nrm2 := by
  rw [normal_eq_act, std_normal]; exact frameY0_act_nrm0
lemma pentY0_normal2 : pentY0.normal 2 = nrm0 := by
  rw [normal_eq_act, std_normal]; exact frameY0_act_nrm2

/-- A packing from three pentagons and the three disjointness facts. -/
def ThreePentagonPacking.mk3 {R : ℝ} (P₀ P₁ P₂ : RegularPentagon R)
    (h01 : DisjointInteriors P₀ P₁) (h12 : DisjointInteriors P₁ P₂)
    (h20 : DisjointInteriors P₂ P₀) : ThreePentagonPacking R where
  pent := ![P₀, P₁, P₂]
  disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact h01
      | exact h12
      | exact h20
      | exact Disjoint.symm h01
      | exact Disjoint.symm h12
      | exact Disjoint.symm h20

/-- Pentagon `1` of the model with corner choices `f₀` (pentagon `0`) and `f₁` (pentagon `1`). -/
def modelP1 : Bool → Bool → RegularPentagon (Real.arctan 2)
  | false, false => pentX1
  | false, true => pentX2
  | true, false => pentX3
  | true, true => pentX4

/-- Pentagon `2` of the model with corner choices `f₀` (pentagon `0`) and `f₂` (pentagon `2`). -/
def modelP2 : Bool → Bool → RegularPentagon (Real.arctan 2)
  | false, false => pentX4
  | false, true => pentX3
  | true, false => pentX2
  | true, true => pentX1

lemma model_disj01 (f0 f1 : Bool) : DisjointInteriors pentN (modelP1 f0 f1) := by
  cases f0 <;> cases f1
  · exact disjoint_of_antiparallel pentN pentX1 0 2 (by rw [pentX1_normal2, pentN_normal0])
  · exact disjoint_of_antiparallel pentN pentX2 0 0 (by rw [pentX2_normal0, pentN_normal0])
  · exact disjoint_of_antiparallel pentN pentX3 2 2 (by rw [pentX3_normal2, pentN_normal2])
  · exact disjoint_of_antiparallel pentN pentX4 2 0 (by rw [pentX4_normal0, pentN_normal2])

lemma model_disj12 (f0 f1 f2 : Bool) : DisjointInteriors (modelP1 f0 f1) (modelP2 f0 f2) := by
  cases f0 <;> cases f1 <;> cases f2
  · exact disjoint_of_antiparallel pentX1 pentX4 0 2 (by rw [pentX4_normal2, pentX1_normal0, neg_sub])
  · exact disjoint_of_antiparallel pentX1 pentX3 0 0 (by rw [pentX3_normal0, pentX1_normal0, neg_sub])
  · exact disjoint_of_antiparallel pentX2 pentX4 2 2 (by rw [pentX4_normal2, pentX2_normal2, neg_sub])
  · exact disjoint_of_antiparallel pentX2 pentX3 2 0 (by rw [pentX3_normal0, pentX2_normal2, neg_sub])
  · exact disjoint_of_antiparallel pentX3 pentX2 0 2 (by rw [pentX2_normal2, pentX3_normal0, neg_sub])
  · exact disjoint_of_antiparallel pentX3 pentX1 0 0 (by rw [pentX1_normal0, pentX3_normal0, neg_sub])
  · exact disjoint_of_antiparallel pentX4 pentX2 2 2 (by rw [pentX2_normal2, pentX4_normal2, neg_sub])
  · exact disjoint_of_antiparallel pentX4 pentX1 2 0 (by rw [pentX1_normal0, pentX4_normal2, neg_sub])

lemma model_disj20 (f0 f2 : Bool) : DisjointInteriors (modelP2 f0 f2) pentN := by
  cases f0 <;> cases f2
  · exact disjoint_of_antiparallel pentX4 pentN 0 2 (by rw [pentX4_normal0, pentN_normal2, neg_neg])
  · exact disjoint_of_antiparallel pentX3 pentN 2 2 (by rw [pentX3_normal2, pentN_normal2, neg_neg])
  · exact disjoint_of_antiparallel pentX2 pentN 0 0 (by rw [pentX2_normal0, pentN_normal0, neg_neg])
  · exact disjoint_of_antiparallel pentX1 pentN 2 0 (by rw [pentX1_normal2, pentN_normal0, neg_neg])

/-- The eight model packings of the equality case. In the model coordinates the separating unit
normals are `u₀₁, u₁₂, u₂₀ = (√5/2)·(n₀, n₂ - n₀, -n₂)` (if `f₀ = false`) or
`(√5/2)·(n₂, n₀ - n₂, -n₀)` (if `f₀ = true`); pentagon `i` has the skip-two edge-normal pair
`(u_{i,i+1}, -u_{i-1,i})` (if `fᵢ = false`) or the reversed pair (if `fᵢ = true`). Reversing the pair
moves the pentagon to the opposite corner of its lune. -/
def modelPacking (f0 f1 f2 : Bool) : ThreePentagonPacking (Real.arctan 2) :=
  ThreePentagonPacking.mk3 pentN (modelP1 f0 f1) (modelP2 f0 f2) (model_disj01 f0 f1)
    (model_disj12 f0 f1 f2) (model_disj20 f0 f2)

/-- **The second optimal packing**: two pentagons share a full edge and sit in the same corner;
the third sits in the opposite corner of its lune. -/
def mixedPacking : ThreePentagonPacking (Real.arctan 2) := modelPacking false false true

lemma modelPacking_pent0 (f0 f1 f2 : Bool) : (modelPacking f0 f1 f2).pent 0 = pentN := rfl
lemma modelPacking_pent1 (f0 f1 f2 : Bool) : (modelPacking f0 f1 f2).pent 1 = modelP1 f0 f1 := rfl
lemma modelPacking_pent2 (f0 f1 f2 : Bool) : (modelPacking f0 f1 f2).pent 2 = modelP2 f0 f2 := rfl

lemma fin3_forall {p : Fin 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ i, p i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### Every optimal packing is a rotated model packing -/

lemma half_sqrt5_ne : (sqrt5 / 2 : ℝ) ≠ 0 := by
  have := sqrt5_gt_two; exact ne_of_gt (by positivity)

lemma cancel_half_sqrt5 {x y : Vec3} (h : (sqrt5 / 2) • x = (sqrt5 / 2) • y) : x = y :=
  smul_right_injective Vec3 half_sqrt5_ne h

lemma image_of_pair {P M : RegularPentagon (Real.arctan 2)} {G : Frame} {k : Fin 5} {x y : Vec3}
    (hP0 : x = (sqrt5 / 2) • P.normal k) (hP2 : y = (sqrt5 / 2) • P.normal (k + 2))
    (hM0 : (sqrt5 / 2) • G.act (M.normal 0) = x) (hM2 : (sqrt5 / 2) • G.act (M.normal 2) = y)
    (j : Fin 5) : P.vertex (j + k) = G.act (M.vertex j) :=
  vertex_eq_of_normals k (cancel_half_sqrt5 (hP0.symm.trans hM0.symm))
    (cancel_half_sqrt5 (hP2.symm.trans hM2.symm)) j

section tact
variable (G : Frame)
local notation "τ" => (sqrt5 / 2 : ℝ)
lemma tX1_0 : τ • G.act (pentX1.normal 0) = τ • G.act nrm2 - τ • G.act nrm0 := by
  rw [pentX1_normal0, Frame.act_sub, smul_sub]
lemma tX1_2 : τ • G.act (pentX1.normal 2) = -(τ • G.act nrm0) := by
  rw [pentX1_normal2, Frame.act_neg, smul_neg]
lemma tX2_0 : τ • G.act (pentX2.normal 0) = -(τ • G.act nrm0) := by
  rw [pentX2_normal0, Frame.act_neg, smul_neg]
lemma tX2_2 : τ • G.act (pentX2.normal 2) = τ • G.act nrm2 - τ • G.act nrm0 := by
  rw [pentX2_normal2, Frame.act_sub, smul_sub]
lemma tX3_0 : τ • G.act (pentX3.normal 0) = τ • G.act nrm0 - τ • G.act nrm2 := by
  rw [pentX3_normal0, Frame.act_sub, smul_sub]
lemma tX3_2 : τ • G.act (pentX3.normal 2) = -(τ • G.act nrm2) := by
  rw [pentX3_normal2, Frame.act_neg, smul_neg]
lemma tX4_0 : τ • G.act (pentX4.normal 0) = -(τ • G.act nrm2) := by
  rw [pentX4_normal0, Frame.act_neg, smul_neg]
lemma tX4_2 : τ • G.act (pentX4.normal 2) = τ • G.act nrm0 - τ • G.act nrm2 := by
  rw [pentX4_normal2, Frame.act_sub, smul_sub]
end tact

lemma u12_eq {u₀₁ u₁₂ u₂₀ : Vec3} (hsum : u₀₁ + u₁₂ + u₂₀ = 0) : u₁₂ = -u₀₁ - u₂₀ := by
  calc u₁₂ = (u₀₁ + u₁₂ + u₂₀) - u₀₁ - u₂₀ := by abel
    _ = -u₀₁ - u₂₀ := by rw [hsum]; abel

/-- Pentagon `0` determines the global rotation `G` and the first corner choice. -/
lemma step_P0 (P : RegularPentagon (Real.arctan 2)) (u₀₁ u₂₀ : Vec3) {k : Fin 5}
    (hk : (u₀₁ = (sqrt5 / 2) • P.normal k ∧ -u₂₀ = (sqrt5 / 2) • P.normal (k + 2)) ∨
      (-u₂₀ = (sqrt5 / 2) • P.normal k ∧ u₀₁ = (sqrt5 / 2) • P.normal (k + 2))) :
    ∃ (G : Frame) (f0 : Bool), (∀ j, P.vertex (j + k) = G.act (pentN.vertex j)) ∧
      ((f0 = false ∧ u₀₁ = (sqrt5 / 2) • G.act nrm0 ∧ u₂₀ = -((sqrt5 / 2) • G.act nrm2)) ∨
        (f0 = true ∧ u₀₁ = (sqrt5 / 2) • G.act nrm2 ∧ u₂₀ = -((sqrt5 / 2) • G.act nrm0))) := by
  have hpp : dot (P.normal k) (P.normal k) = 4 / 5 := by
    rw [normal_dot_normal_atan2, sub_self]; rfl
  have hqq : dot (P.normal (k + 2)) (P.normal (k + 2)) = 4 / 5 := by
    rw [normal_dot_normal_atan2, sub_self]; rfl
  have hpq : dot (P.normal k) (P.normal (k + 2)) = 2 / 5 := by
    rw [normal_dot_normal_atan2, add_sub_cancel_left]; rfl
  obtain ⟨G, hG0, hG2⟩ : ∃ G : Frame, G.act nrm0 = P.normal k ∧ G.act nrm2 = P.normal (k + 2) :=
    ⟨_, frameOfNormals_act_nrm0 _ _ hpp hqq hpq, frameOfNormals_act_nrm2 _ _ hpp hqq hpq⟩
  have hP : ∀ j, P.vertex (j + k) = G.act (pentN.vertex j) :=
    vertex_eq_of_normals k (by rw [pentN_normal0, hG0]) (by rw [pentN_normal2, hG2])
  refine ⟨G, ?_⟩
  rcases hk with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · exact ⟨false, hP, Or.inl ⟨rfl, by rw [hG0]; exact h0, by rw [hG2, ← h2, neg_neg]⟩⟩
  · exact ⟨true, hP, Or.inr ⟨rfl, by rw [hG2]; exact h2, by rw [hG0, ← h0, neg_neg]⟩⟩

/-- Pentagon `1` is a rotated model pentagon `modelP1 f₀ f₁`. -/
lemma step_P1 {P : RegularPentagon (Real.arctan 2)} {G : Frame} {u₀₁ u₁₂ u₂₀ : Vec3} (f0 : Bool)
    (hf : (f0 = false ∧ u₀₁ = (sqrt5 / 2) • G.act nrm0 ∧ u₂₀ = -((sqrt5 / 2) • G.act nrm2)) ∨
      (f0 = true ∧ u₀₁ = (sqrt5 / 2) • G.act nrm2 ∧ u₂₀ = -((sqrt5 / 2) • G.act nrm0)))
    (hsum : u₀₁ + u₁₂ + u₂₀ = 0) {k : Fin 5}
    (hk : (u₁₂ = (sqrt5 / 2) • P.normal k ∧ -u₀₁ = (sqrt5 / 2) • P.normal (k + 2)) ∨
      (-u₀₁ = (sqrt5 / 2) • P.normal k ∧ u₁₂ = (sqrt5 / 2) • P.normal (k + 2))) :
    ∃ f1, ∀ j, P.vertex (j + k) = G.act ((modelP1 f0 f1).vertex j) := by
  have hu := u12_eq hsum
  rcases hf with ⟨rfl, h01, h20⟩ | ⟨rfl, h01, h20⟩ <;> rcases hk with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · exact ⟨false, image_of_pair (M := pentX1) h0 h2
      (by rw [tX1_0, hu, h01, h20]; abel) (by rw [tX1_2, h01])⟩
  · exact ⟨true, image_of_pair (M := pentX2) h0 h2
      (by rw [tX2_0, h01]) (by rw [tX2_2, hu, h01, h20]; abel)⟩
  · exact ⟨false, image_of_pair (M := pentX3) h0 h2
      (by rw [tX3_0, hu, h01, h20]; abel) (by rw [tX3_2, h01])⟩
  · exact ⟨true, image_of_pair (M := pentX4) h0 h2
      (by rw [tX4_0, h01]) (by rw [tX4_2, hu, h01, h20]; abel)⟩

/-- Pentagon `2` is a rotated model pentagon `modelP2 f₀ f₂`. -/
lemma step_P2 {P : RegularPentagon (Real.arctan 2)} {G : Frame} {u₀₁ u₁₂ u₂₀ : Vec3} (f0 : Bool)
    (hf : (f0 = false ∧ u₀₁ = (sqrt5 / 2) • G.act nrm0 ∧ u₂₀ = -((sqrt5 / 2) • G.act nrm2)) ∨
      (f0 = true ∧ u₀₁ = (sqrt5 / 2) • G.act nrm2 ∧ u₂₀ = -((sqrt5 / 2) • G.act nrm0)))
    (hsum : u₀₁ + u₁₂ + u₂₀ = 0) {k : Fin 5}
    (hk : (u₂₀ = (sqrt5 / 2) • P.normal k ∧ -u₁₂ = (sqrt5 / 2) • P.normal (k + 2)) ∨
      (-u₁₂ = (sqrt5 / 2) • P.normal k ∧ u₂₀ = (sqrt5 / 2) • P.normal (k + 2))) :
    ∃ f2, ∀ j, P.vertex (j + k) = G.act ((modelP2 f0 f2).vertex j) := by
  have hu := u12_eq hsum
  rcases hf with ⟨rfl, h01, h20⟩ | ⟨rfl, h01, h20⟩ <;> rcases hk with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · exact ⟨false, image_of_pair (M := pentX4) h0 h2
      (by rw [tX4_0, h20]) (by rw [tX4_2, hu, h01, h20]; abel)⟩
  · exact ⟨true, image_of_pair (M := pentX3) h0 h2
      (by rw [tX3_0, hu, h01, h20]; abel) (by rw [tX3_2, h20])⟩
  · exact ⟨false, image_of_pair (M := pentX2) h0 h2
      (by rw [tX2_0, h20]) (by rw [tX2_2, hu, h01, h20]; abel)⟩
  · exact ⟨true, image_of_pair (M := pentX1) h0 h2
      (by rw [tX1_0, hu, h01, h20]; abel) (by rw [tX1_2, h20])⟩

/-- **Equality case, explicit models.** Every packing of three regular pentagons of circumradius
`arctan 2` is the image of one of the eight model packings under a single rotation `G ∈ SO(3)`,
with the pentagon labels kept and the vertex labels of pentagon `i` shifted by `s i`. -/
theorem n3_equality_models (pk : ThreePentagonPacking (Real.arctan 2)) :
    ∃ (f0 f1 f2 : Bool) (G : Frame) (s : Fin 3 → Fin 5),
      pk.IsImage (modelPacking f0 f1 f2) G (Equiv.refl _) s := by
  obtain ⟨u₀₁, u₁₂, u₂₀, h1, h2, h3, a, b, c, d, e, f, e1, e2, e3, hsum⟩ :=
    n3_equality_separators pk
  have nu : ∀ u : Vec3, dot u u = 1 → dot (-u) (-u) = 1 := fun u hu => by
    rw [dot_neg_left, dot_neg_right, neg_neg, hu]
  obtain ⟨k0, hk0⟩ := cone_equality (pk.pent 0) u₀₁ (-u₂₀) a (neg_mem_dualCone _ f) h1 (nu _ h3)
    (by rw [dot_neg_right, dot_comm, e3]; norm_num)
  obtain ⟨k1, hk1⟩ := cone_equality (pk.pent 1) u₁₂ (-u₀₁) c (neg_mem_dualCone _ b) h2 (nu _ h1)
    (by rw [dot_neg_right, dot_comm, e1]; norm_num)
  obtain ⟨k2, hk2⟩ := cone_equality (pk.pent 2) u₂₀ (-u₁₂) e (neg_mem_dualCone _ d) h3 (nu _ h2)
    (by rw [dot_neg_right, dot_comm, e2]; norm_num)
  obtain ⟨G, f0, hP0, hf⟩ := step_P0 (pk.pent 0) u₀₁ u₂₀ hk0
  obtain ⟨f1, hP1⟩ := step_P1 f0 hf hsum hk1
  obtain ⟨f2, hP2⟩ := step_P2 f0 hf hsum hk2
  refine ⟨f0, f1, f2, G, ![k0, k1, k2], ?_⟩
  intro i j
  fin_cases i
  · exact hP0 j
  · exact hP1 j
  · exact hP2 j

/-! ### The eight models fall into two congruence classes -/

/-- Explicit permutations of `Fin 3`. -/
def perm120 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
/-- The permutation `0 ↦ 2, 1 ↦ 1, 2 ↦ 0`. -/
def perm210 : Equiv.Perm (Fin 3) := ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩
/-- The transposition of `1` and `2`. -/
def perm021 : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩

lemma perm120_0 : perm120 0 = 1 := rfl
lemma perm120_1 : perm120 1 = 2 := rfl
lemma perm120_2 : perm120 2 = 0 := rfl
lemma perm210_0 : perm210 0 = 2 := rfl
lemma perm210_1 : perm210 1 = 1 := rfl
lemma perm210_2 : perm210 2 = 0 := rfl
lemma perm021_0 : perm021 0 = 0 := rfl
lemma perm021_1 : perm021 1 = 2 := rfl
lemma perm021_2 : perm021 2 = 1 := rfl

open ThreePentagonPacking

/-- Unfold model packings, the explicit permutations and the zero shift. -/
local macro "model_simp" : tactic => `(tactic| simp only [modelPacking_pent0, modelPacking_pent1,
  modelPacking_pent2, modelP1, modelP2, perm021_0, perm021_1, perm021_2, perm120_0, perm120_1,
  perm120_2, perm210_0, perm210_1, perm210_2, Pi.zero_apply, zero_add])


/-- The all-same-corner model `(f₀, f₁, f₂) = (false, false, false)` *is* the icosahedral packing,
with vertex labels of pentagons `1, 2` shifted by `3, 1`. -/
theorem model_FFF_isImage_icosahedral :
    (modelPacking false false false).IsImage icosahedralPacking frameN (Equiv.refl _) ![0, 3, 1] := by
  apply IsImage.of_normals
  · intro i; fin_cases i
    · show pentN.normal 0 = frameN.act (pentN.normal 0); rw [act_frameN]
    · show pentX1.normal 3 = frameN.act (pentL0.normal 0)
      rw [act_frameN, normal_eq_act pentX1, normal_eq_act pentL0, std_normal, std_normal]
      exact frameX1_act_nrm3_eq
    · show pentX4.normal 1 = frameN.act (pentL2.normal 0)
      rw [act_frameN, normal_eq_act pentX4, normal_eq_act pentL2, std_normal, std_normal]
      exact frameX4_act_nrm1_eq
  · intro i; fin_cases i
    · show pentN.normal 2 = frameN.act (pentN.normal 2); rw [act_frameN]
    · show pentX1.normal 0 = frameN.act (pentL0.normal 2)
      rw [act_frameN, normal_eq_act pentX1, normal_eq_act pentL0, std_normal, std_normal]
      exact frameX1_act_nrm0_eq
    · show pentX4.normal 3 = frameN.act (pentL2.normal 2)
      rw [act_frameN, normal_eq_act pentX4, normal_eq_act pentL2, std_normal, std_normal]
      exact frameX4_act_nrm3_eq

lemma model_TTT_isImage_FFF :
    (modelPacking true true true).IsImage (modelPacking false false false) frameN perm021 0 :=
  IsImage.of_eq (fin3_forall (by model_simp) (by model_simp) (by model_simp))

lemma model_TFT_isImage_FFT :
    (modelPacking true false true).IsImage (modelPacking false false true) frameN perm021 0 :=
  IsImage.of_eq (fin3_forall (by model_simp) (by model_simp) (by model_simp))

lemma model_TTF_isImage_FTF :
    (modelPacking true true false).IsImage (modelPacking false true false) frameN perm021 0 :=
  IsImage.of_eq (fin3_forall (by model_simp) (by model_simp) (by model_simp))

lemma model_TFF_isImage_FTT :
    (modelPacking true false false).IsImage (modelPacking false true true) frameN perm021 0 :=
  IsImage.of_eq (fin3_forall (by model_simp) (by model_simp) (by model_simp))

/-- `(false, true, false)` is the image of the mixed packing under the rotation `frameX4`. -/
lemma model_FTF_isImage_FFT :
    (modelPacking false true false).IsImage (modelPacking false false true) frameX4 perm120 0 := by
  apply IsImage.of_normals
  · refine fin3_forall ?_ ?_ ?_
    · model_simp
      rw [pentN_normal0, pentX1_normal0, Frame.act_sub, frameX4_act_nrm0, frameX4_act_nrm2]; abel
    · model_simp
      rw [pentX2_normal0, pentX3_normal0, Frame.act_sub, frameX4_act_nrm0, frameX4_act_nrm2]; abel
    · model_simp
      rw [pentX4_normal0, pentN_normal0, frameX4_act_nrm0]
  · refine fin3_forall ?_ ?_ ?_
    · model_simp
      rw [pentN_normal2, pentX1_normal2, Frame.act_neg, frameX4_act_nrm0, neg_neg]
    · model_simp
      rw [pentX2_normal2, pentX3_normal2, Frame.act_neg, frameX4_act_nrm2, neg_sub]
    · model_simp
      rw [pentX4_normal2, pentN_normal2, frameX4_act_nrm2]

/-- `(false, true, true)` is the image of the mixed packing under the rotation `frameX3`. -/
lemma model_FTT_isImage_FFT :
    (modelPacking false true true).IsImage (modelPacking false false true) frameX3 perm210 0 := by
  apply IsImage.of_normals
  · refine fin3_forall ?_ ?_ ?_
    · model_simp
      rw [pentN_normal0, pentX3_normal0, Frame.act_sub, frameX3_act_nrm0, frameX3_act_nrm2]; abel
    · model_simp
      rw [pentX2_normal0, pentX1_normal0, Frame.act_sub, frameX3_act_nrm0, frameX3_act_nrm2]; abel
    · model_simp
      rw [pentX3_normal0, pentN_normal0, frameX3_act_nrm0]
  · refine fin3_forall ?_ ?_ ?_
    · model_simp
      rw [pentN_normal2, pentX3_normal2, Frame.act_neg, frameX3_act_nrm2, neg_neg]
    · model_simp
      rw [pentX2_normal2, pentX1_normal2, Frame.act_neg, frameX3_act_nrm0, neg_sub]
    · model_simp
      rw [pentX3_normal2, pentN_normal2, frameX3_act_nrm2]

lemma congruent_refl {R : ℝ} (P : ThreePentagonPacking R) : P.Congruent P :=
  ⟨frameN, Equiv.refl _, 0, IsImage.of_eq (fun _ => rfl)⟩

lemma modelPacking_classes (f0 f1 f2 : Bool) :
    (modelPacking f0 f1 f2).Congruent icosahedralPacking ∨
      (modelPacking f0 f1 f2).Congruent mixedPacking := by
  cases f0 <;> cases f1 <;> cases f2
  · exact Or.inl ⟨_, _, _, model_FFF_isImage_icosahedral⟩
  · exact Or.inr (congruent_refl _)
  · exact Or.inr ⟨_, _, _, model_FTF_isImage_FFT⟩
  · exact Or.inr ⟨_, _, _, model_FTT_isImage_FFT⟩
  · exact Or.inr (Congruent.trans ⟨_, _, _, model_TFF_isImage_FTT⟩ ⟨_, _, _, model_FTT_isImage_FFT⟩)
  · exact Or.inr ⟨_, _, _, model_TFT_isImage_FFT⟩
  · exact Or.inr (Congruent.trans ⟨_, _, _, model_TTF_isImage_FTF⟩ ⟨_, _, _, model_FTF_isImage_FFT⟩)
  · exact Or.inl (Congruent.trans ⟨_, _, _, model_TTT_isImage_FFF⟩
      ⟨_, _, _, model_FFF_isImage_icosahedral⟩)

lemma ThreePentagonPacking.IsImage.congruent {R : ℝ} {Q P : ThreePentagonPacking R} {G : Frame}
    {σ : Equiv.Perm (Fin 3)} {s : Fin 3 → Fin 5} (h : Q.IsImage P G σ s) : Q.Congruent P :=
  ⟨G, σ, s, h⟩

/-- **Classification of optimal packings.** Every packing of three congruent regular spherical
pentagons of circumradius `arctan 2` is congruent — image under a rotation in `SO(3)`, after
relabeling the three pentagons and cyclically relabeling vertices — to the icosahedral packing or
to `mixedPacking`. -/
theorem n3_equality_classification (pk : ThreePentagonPacking (Real.arctan 2)) :
    pk.Congruent icosahedralPacking ∨ pk.Congruent mixedPacking := by
  obtain ⟨f0, f1, f2, G, s, h⟩ := n3_equality_models pk
  rcases modelPacking_classes f0 f1 f2 with h' | h'
  · exact Or.inl (h.congruent.trans h')
  · exact Or.inr (h.congruent.trans h')

/-! ### The two classes are different -/

lemma cos_atan2_ne : Real.cos (Real.arctan 2) ≠ 0 := by
  rw [cos_atan2]; have := sqrt5_gt_two; exact ne_of_gt (by positivity)

lemma icosahedral_center_dot (a b : Fin 3) (h : a ≠ b) :
    dot (icosahedralPacking.pent a).center (icosahedralPacking.pent b).center = -(sqrt5 / 5) := by
  fin_cases a <;> fin_cases b
  all_goals first
    | exact absurd rfl h
    | exact center_N_L0
    | exact center_L0_L2
    | exact center_L2_N
    | (rw [dot_comm]; exact center_N_L0)
    | (rw [dot_comm]; exact center_L0_L2)
    | (rw [dot_comm]; exact center_L2_N)

lemma mixed_center_dot_12 :
    dot (mixedPacking.pent 1).center (mixedPacking.pent 2).center = sqrt5 / 15 - 2 / 3 :=
  frameX1_c_dot_frameX3_c

lemma mixed_center_dot_ne : sqrt5 / 15 - 2 / 3 ≠ -(sqrt5 / 5) := by
  intro h
  have h1 : sqrt5 = 5 / 2 := by linarith
  have h2 := sqrt5_sq
  rw [h1] at h2; norm_num at h2

/-- The mixed packing is not congruent to the icosahedral packing. -/
theorem mixedPacking_not_congruent_icosahedral :
    ¬ mixedPacking.Congruent icosahedralPacking := by
  rintro ⟨G, σ, s, h⟩
  have hd := h.center_dot cos_atan2_ne 1 2
  rw [icosahedral_center_dot _ _ (σ.injective.ne (by decide)), mixed_center_dot_12] at hd
  exact mixed_center_dot_ne hd

/-- The icosahedral packing is not congruent to the mixed packing. -/
theorem icosahedral_not_congruent_mixedPacking :
    ¬ icosahedralPacking.Congruent mixedPacking := by
  rintro ⟨G, σ, s, h⟩
  have hd := h.center_dot cos_atan2_ne (σ.symm 1) (σ.symm 2)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, mixed_center_dot_12,
    icosahedral_center_dot _ _ (σ.symm.injective.ne (by decide))] at hd
  exact mixed_center_dot_ne hd.symm

/-- **Uniqueness fails.** There is an optimal packing (circumradius `arctan 2`) that is not
congruent to the icosahedral packing. -/
theorem n3_equality_not_unique :
    ∃ pk : ThreePentagonPacking (Real.arctan 2), ¬ pk.Congruent icosahedralPacking :=
  ⟨mixedPacking, mixedPacking_not_congruent_icosahedral⟩

/-- **Uniqueness under the icosahedral center condition.** An optimal packing whose three centers
are pairwise at inner product `-1/√5` (angle `2 arctan φ`) is congruent to the icosahedral
packing. -/
theorem n3_equality_unique_of_center_dots (pk : ThreePentagonPacking (Real.arctan 2))
    (hc : ∀ i j, i ≠ j → dot (pk.pent i).center (pk.pent j).center = -(sqrt5 / 5)) :
    pk.Congruent icosahedralPacking := by
  rcases n3_equality_classification pk with h | ⟨G, σ, s, h⟩
  · exact h
  · exfalso
    have hd := h.center_dot cos_atan2_ne (σ.symm 1) (σ.symm 2)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, mixed_center_dot_12,
      hc _ _ (σ.symm.injective.ne (by decide))] at hd
    exact mixed_center_dot_ne hd.symm

end

end PentagonN3
