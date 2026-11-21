/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RP², N = 2: classification of the optimal (`θ = 90°`, edge cosine `0`) packings.

Every optimal pair is two octant-shaped triangles `T₀, T₁` with two perpendicular great circles
`u⊥, w⊥` such that `T₀` lies in the quarter `{u ≥ 0, w ≥ 0}` and `-T₁` in the adjacent quarter
`{u ≥ 0, w ≤ 0}` of the hemisphere `u ≥ 0`.  Inside its quarter each triangle either
(A) has its vertex at the pole `u` and the opposite edge on the equator `u⊥` through `±w`, or
(B) has its vertex at `±w` and the opposite edge through the pole `u`.
Each type spins with one parameter (the position of `w`, resp. `u`, on the opposite edge).
Conversely every such configuration is an optimal RP² packing (`rp2_n2_of_quarters`).
-/
module

public import RP2.N2Bound
public meta import RP2.N2Bound

@[expose] public section

namespace SphereTriangles

open SphericalTriangle

namespace RP2

/-- All three vertices of `T` lie in the closed quarter `{u ≥ 0, w ≥ 0}`. -/
def InQuarter (T : SphericalTriangle) (u w : Vec3) : Prop :=
  ∀ k, 0 ≤ dot u (T.v k) ∧ 0 ≤ dot w (T.v k)

/-- `p` is the vertex `T.v k`, and `q` lies on the closed opposite edge. -/
def VertexEdge (T : SphericalTriangle) (p q : Vec3) : Prop :=
  ∃ k : Fin 3, T.v k = p ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 + b ^ 2 = 1 ∧
    q = a • T.v (k + 1) + b • T.v (k + 2)

/-- Type (A): vertex at `u`, `w` on the opposite edge; or type (B): vertex at `w`, `u` on the
    opposite edge. -/
def QuarterType (T : SphericalTriangle) (u w : Vec3) : Prop :=
  VertexEdge T u w ∨ VertexEdge T w u

section Octant

variable {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
include hT

lemma oct_h02 : dot (T.v 0) (T.v 2) = 0 := by rw [dot_comm]; exact hT.2.2

lemma oct_parseval (x y : Vec3) :
    dot (T.v 0) x * dot (T.v 0) y + dot (T.v 1) x * dot (T.v 1) y +
      dot (T.v 2) x * dot (T.v 2) y = dot x y :=
  N8.parseval_onb _ _ _ x y (T.unit_vertices 0) (T.unit_vertices 1) (T.unit_vertices 2)
    hT.1 (oct_h02 hT) hT.2.1

lemma oct_norm (x : Vec3) :
    dot x x = dot (T.v 0) x ^ 2 + dot (T.v 1) x ^ 2 + dot (T.v 2) x ^ 2 :=
  N8.norm_from_coords hT x

lemma oct_coord (x : Vec3) (j : Fin 3) :
    x j = dot (T.v 0) x * T.v 0 j + dot (T.v 1) x * T.v 1 j + dot (T.v 2) x * T.v 2 j :=
  congrFun (N8.coords_recompose hT x) j

lemma ve_core0 (p q : Vec3) (h1 : dot (T.v 1) p = 0) (h2 : dot (T.v 2) p = 0)
    (h0 : 0 ≤ dot (T.v 0) p) (hp : dot p p = 1) (hq0 : dot (T.v 0) q = 0)
    (hq1 : 0 ≤ dot (T.v 1) q) (hq2 : 0 ≤ dot (T.v 2) q) (hq : dot q q = 1) :
    VertexEdge T p q := by
  have hn := oct_norm hT p
  rw [h1, h2, hp] at hn
  have ha : dot (T.v 0) p = 1 := by nlinarith
  have hnq := oct_norm hT q
  rw [hq0, hq] at hnq
  refine ⟨0, ?_, dot (T.v 1) q, dot (T.v 2) q, hq1, hq2, by linarith, ?_⟩
  · funext j; rw [oct_coord hT p j, ha, h1, h2]; ring
  · funext j
    show q j = dot (T.v 1) q * T.v 1 j + dot (T.v 2) q * T.v 2 j
    rw [oct_coord hT q j, hq0]; ring

lemma ve_core1 (p q : Vec3) (h0 : dot (T.v 0) p = 0) (h2 : dot (T.v 2) p = 0)
    (h1 : 0 ≤ dot (T.v 1) p) (hp : dot p p = 1) (hq1 : dot (T.v 1) q = 0)
    (hq0 : 0 ≤ dot (T.v 0) q) (hq2 : 0 ≤ dot (T.v 2) q) (hq : dot q q = 1) :
    VertexEdge T p q := by
  have hn := oct_norm hT p
  rw [h0, h2, hp] at hn
  have ha : dot (T.v 1) p = 1 := by nlinarith
  have hnq := oct_norm hT q
  rw [hq1, hq] at hnq
  refine ⟨1, ?_, dot (T.v 2) q, dot (T.v 0) q, hq2, hq0, by linarith, ?_⟩
  · funext j; rw [oct_coord hT p j, ha, h0, h2]; ring
  · funext j
    show q j = dot (T.v 2) q * T.v 2 j + dot (T.v 0) q * T.v 0 j
    rw [oct_coord hT q j, hq1]; ring

lemma ve_core2 (p q : Vec3) (h0 : dot (T.v 0) p = 0) (h1 : dot (T.v 1) p = 0)
    (h2 : 0 ≤ dot (T.v 2) p) (hp : dot p p = 1) (hq2 : dot (T.v 2) q = 0)
    (hq0 : 0 ≤ dot (T.v 0) q) (hq1 : 0 ≤ dot (T.v 1) q) (hq : dot q q = 1) :
    VertexEdge T p q := by
  have hn := oct_norm hT p
  rw [h0, h1, hp] at hn
  have ha : dot (T.v 2) p = 1 := by nlinarith
  have hnq := oct_norm hT q
  rw [hq2, hq] at hnq
  refine ⟨2, ?_, dot (T.v 0) q, dot (T.v 1) q, hq0, hq1, by linarith, ?_⟩
  · funext j; rw [oct_coord hT p j, ha, h0, h1]; ring
  · funext j
    show q j = dot (T.v 0) q * T.v 0 j + dot (T.v 1) q * T.v 1 j
    rw [oct_coord hT q j, hq2]; ring

/-- The dichotomy inside one quarter: nonnegative coordinates with disjoint supports. -/
lemma quarterType_of (u w : Vec3) (hu : dot u u = 1) (hw : dot w w = 1)
    (hU : ∀ k, 0 ≤ dot (T.v k) u) (hW : ∀ k, 0 ≤ dot (T.v k) w)
    (hP : ∀ k, dot (T.v k) u * dot (T.v k) w = 0) : QuarterType T u w := by
  have nu := oct_norm hT u
  have nw := oct_norm hT w
  rw [hu] at nu
  rw [hw] at nw
  have z : ∀ k, dot (T.v k) u = 0 ∨ dot (T.v k) w = 0 := fun k => mul_eq_zero.1 (hP k)
  rcases z 0 with a0 | b0 <;> rcases z 1 with a1 | b1 <;> rcases z 2 with a2 | b2
  · exfalso; rw [a0, a1, a2] at nu; linarith
  · -- u = v₂-type? only α₂ may be nonzero
    left; exact ve_core2 hT u w a0 a1 (hU 2) hu b2 (hW 0) (hW 1) hw
  · left; exact ve_core1 hT u w a0 a2 (hU 1) hu b1 (hW 0) (hW 2) hw
  · -- α₁, α₂ free, β₁ = β₂ = 0 ⇒ w = v₀
    right
    have hb : dot (T.v 0) w ^ 2 = 1 := by rw [b1, b2] at nw; linarith
    refine ve_core0 hT w u b1 b2 (hW 0) hw a0 (hU 1) (hU 2) hu
  · left; exact ve_core0 hT u w a1 a2 (hU 0) hu b0 (hW 1) (hW 2) hw
  · right; exact ve_core1 hT w u b0 b2 (hW 1) hw a1 (hU 0) (hU 2) hu
  · right; exact ve_core2 hT w u b0 b1 (hW 2) hw a2 (hU 0) (hU 1) hu
  · exfalso; rw [b0, b1, b2] at nw; linarith

end Octant

/-- **RP², N = 2 classification at `θ = 90°`.** -/
theorem rp2_n2_classification (P : RP2Packing 2 0) :
    ∃ u w : Vec3, dot u u = 1 ∧ dot w w = 1 ∧ dot u w = 0 ∧
      InQuarter (P.triangles 0) u w ∧ InQuarter (neg (P.triangles 1)) u (-w) ∧
      QuarterType (P.triangles 0) u w ∧ QuarterType (neg (P.triangles 1)) u (-w) := by
  obtain ⟨u, w, hu, hw, hU1, hW1, hU2, hW2⟩ :=
    pair_quarters (P.disjoint 0 1 (by decide)) (P.disjoint_neg 0 1 (by decide))
  set A := P.triangles 0
  set B := neg (P.triangles 1)
  have hA : A.IsEquilateralWithEdgeCos 0 := P.equilateral 0
  have hB : B.IsEquilateralWithEdgeCos 0 := neg_equilateral (P.equilateral 1)
  have hw' : dot (-w) (-w) = 1 := by rw [dot_neg_neg]; exact hw
  have hW2' : ∀ k, 0 ≤ dot (-w) (B.v k) := fun k => by rw [dot_neg_left]; linarith [hW2 k]
  -- coordinates in the two frames
  have cA : ∀ k, 0 ≤ dot (A.v k) u * dot (A.v k) w := fun k => by
    rw [dot_comm (A.v k) u, dot_comm (A.v k) w]; exact mul_nonneg (hU1 k) (hW1 k)
  have cB : ∀ k, 0 ≤ dot (B.v k) u * dot (B.v k) (-w) := fun k => by
    rw [dot_comm (B.v k) u, dot_comm (B.v k) (-w)]; exact mul_nonneg (hU2 k) (hW2' k)
  have pA := oct_parseval hA u w
  have pB := oct_parseval hB u (-w)
  have hneg : dot u (-w) = -dot u w := dot_neg_right u w
  have a0 := cA 0; have a1 := cA 1; have a2 := cA 2
  have b0 := cB 0; have b1 := cB 1; have b2 := cB 2
  have hg : dot u w = 0 := by linarith
  have zA : ∀ k, dot (A.v k) u * dot (A.v k) w = 0 := by
    intro k; fin_cases k
    · show dot (A.v 0) u * dot (A.v 0) w = 0; linarith
    · show dot (A.v 1) u * dot (A.v 1) w = 0; linarith
    · show dot (A.v 2) u * dot (A.v 2) w = 0; linarith
  have zB : ∀ k, dot (B.v k) u * dot (B.v k) (-w) = 0 := by
    intro k; fin_cases k
    · show dot (B.v 0) u * dot (B.v 0) (-w) = 0; linarith
    · show dot (B.v 1) u * dot (B.v 1) (-w) = 0; linarith
    · show dot (B.v 2) u * dot (B.v 2) (-w) = 0; linarith
  refine ⟨u, w, hu, hw, hg, fun k => ⟨hU1 k, hW1 k⟩, fun k => ⟨hU2 k, hW2' k⟩, ?_, ?_⟩
  · exact quarterType_of hA u w hu hw (fun k => by rw [dot_comm]; exact hU1 k)
      (fun k => by rw [dot_comm]; exact hW1 k) zA
  · exact quarterType_of hB u (-w) hu hw' (fun k => by rw [dot_comm]; exact hU2 k)
      (fun k => by rw [dot_comm]; exact hW2' k) zB

/-- **Converse.** Two octant-shaped triangles with `T₀` in the quarter `{u ≥ 0, w ≥ 0}` and `-T₁` in
    `{u ≥ 0, w ≤ 0}` (`u, w ≠ 0`) form an optimal RP² packing. -/
def rp2_n2_of_quarters (T₀ T₁ : SphericalTriangle) (h₀ : T₀.IsEquilateralWithEdgeCos 0)
    (h₁ : T₁.IsEquilateralWithEdgeCos 0) (u w : Vec3) (hu : dot u u ≠ 0) (hw : dot w w ≠ 0)
    (hq₀ : InQuarter T₀ u w) (hq₁ : InQuarter (neg T₁) u (-w)) : RP2Packing 2 0 where
  triangles i := if i = 0 then T₀ else T₁
  equilateral i := by
    by_cases h : i = 0
    · simp only [h, if_true]; exact h₀
    · simp only [h, if_false]; exact h₁
  disjoint i j hij := by
    have d01 : DisjointInteriors T₀ T₁ := by
      -- `u` separates `T₀` from `T₁`
      apply disjoint_of_weak_sep T₀ T₁ u hu (fun k => (hq₀ k).1)
      intro k
      have e0 := (hq₁ 0).1; have e1 := (hq₁ 1).1; have e2 := (hq₁ 2).1
      simp only [neg_v0, neg_v1, neg_v2, dot_neg_right] at e0 e1 e2
      fin_cases k
      · show dot u (T₁.v 0) ≤ 0; linarith
      · show dot u (T₁.v 1) ≤ 0; linarith
      · show dot u (T₁.v 2) ≤ 0; linarith
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa using d01
    · simpa using d01.symm
    · exact absurd rfl hij
  disjoint_neg i j hij := by
    have d : DisjointInteriors T₀ (neg T₁) := by
      have hw' : dot (-w) (-w) ≠ 0 := by rw [dot_neg_neg]; exact hw
      apply disjoint_of_weak_sep T₀ (neg T₁) w hw (fun k => (hq₀ k).2)
      intro k; have := (hq₁ k).2; rw [dot_neg_left] at this; linarith
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa using d
    · simpa using disjoint_neg_comm d
    · exact absurd rfl hij

end RP2

end SphereTriangles
