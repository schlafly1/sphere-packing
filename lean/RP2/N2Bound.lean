/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RP², N = 2 upper bound: `θ ≤ 90°` (edge cosine `c ≥ 0`).

* `lune_pair_nonneg` (quarter-lune lemma): if the vertices of a triangle satisfy `u·x ≥ 0`,
  `w·x ≥ 0` for unit `u, w` with `u·w ≤ 0` (a lune of angle `≤ 90°`), then some pair of vertices has
  nonnegative inner product.
* `rp2_n2_cos_nonneg`: separate `T₁, T₂` by `u` and `T₁, -T₂` by `w`; then `T₁` and `-T₂` lie in the
  two quarter-lunes of the hemisphere `u ≥ 0`, one of which has angle `≤ 90°`.
* `rp2_n2_sharp_bound`, `rp2_n3_cos_nonneg`, `rp2_n4_cos_nonneg`: by restriction.
-/
module

public import RP2.Basic
public meta import RP2.Basic
public import SphereTriangles.N8Attain
public meta import SphereTriangles.N8Attain

@[expose] public section

namespace SphereTriangles

open SphericalTriangle

namespace RP2

/-- Gram identity in ℝ³ for the frame `(u, w, u × w)`. -/
lemma gram_identity (u w x y : Vec3) :
    (dot u u * dot w w - dot u w ^ 2) * dot x y =
      dot (cross u w) x * dot (cross u w) y + dot w w * (dot u x * dot u y) +
      dot u u * (dot w x * dot w y) - dot u w * (dot u x * dot w y + dot w x * dot u y) := by
  unfold dot cross; simp [Matrix.vecHead, Matrix.vecTail]; ring

/-- Two vectors in a lune of angle `≤ 90°` have inner product at least the product of their
    components along the lune axis (divided by `1 - (u·w)²`). -/
lemma lune_dot_ge (u w x y : Vec3) (hu : dot u u = 1) (hw : dot w w = 1) (hg : dot u w ≤ 0)
    (hux : 0 ≤ dot u x) (hwx : 0 ≤ dot w x) (huy : 0 ≤ dot u y) (hwy : 0 ≤ dot w y) :
    dot (cross u w) x * dot (cross u w) y ≤ (1 - dot u w ^ 2) * dot x y := by
  have hid := gram_identity u w x y
  rw [hu, hw] at hid
  have h1 : 0 ≤ dot u x * dot u y := mul_nonneg hux huy
  have h2 : 0 ≤ dot w x * dot w y := mul_nonneg hwx hwy
  have h3 : 0 ≤ dot u x * dot w y + dot w x * dot u y := by positivity
  have h4 : 0 ≤ -dot u w * (dot u x * dot w y + dot w x * dot u y) :=
    mul_nonneg (by linarith) h3
  nlinarith

/-- **Quarter-lune lemma.** A triangle inside a lune of angle `≤ 90°` has two vertices with
    nonnegative inner product. -/
theorem lune_pair_nonneg (T : SphericalTriangle) (u w : Vec3) (hu : dot u u = 1)
    (hw : dot w w = 1) (hg : dot u w ≤ 0)
    (hU : ∀ k, 0 ≤ dot u (T.v k)) (hW : ∀ k, 0 ≤ dot w (T.v k)) :
    0 ≤ dot (T.v 0) (T.v 1) ∨ 0 ≤ dot (T.v 1) (T.v 2) ∨ 0 ≤ dot (T.v 2) (T.v 0) := by
  by_cases hD : dot u w ^ 2 = 1
  · -- degenerate lune `w = -u`: all vertices on the great circle `u⊥`, impossible.
    exfalso
    have hg1 : dot u w = -1 := by nlinarith
    have hs : ∀ j, u j + w j = 0 := by
      have : (u 0 + w 0) ^ 2 + (u 1 + w 1) ^ 2 + (u 2 + w 2) ^ 2 = 0 := by
        have e : (u 0 + w 0) ^ 2 + (u 1 + w 1) ^ 2 + (u 2 + w 2) ^ 2 =
            dot u u + dot w w + 2 * dot u w := by unfold dot; ring
        rw [e, hu, hw, hg1]; ring
      have z0 : u 0 + w 0 = 0 := by nlinarith [sq_nonneg (u 0 + w 0), sq_nonneg (u 1 + w 1), sq_nonneg (u 2 + w 2)]
      have z1 : u 1 + w 1 = 0 := by nlinarith [sq_nonneg (u 0 + w 0), sq_nonneg (u 1 + w 1), sq_nonneg (u 2 + w 2)]
      have z2 : u 2 + w 2 = 0 := by nlinarith [sq_nonneg (u 0 + w 0), sq_nonneg (u 1 + w 1), sq_nonneg (u 2 + w 2)]
      intro j; fin_cases j
      · exact z0
      · exact z1
      · exact z2
    have horth : ∀ k, dot u (T.v k) = 0 := by
      intro k
      have hsum : dot u (T.v k) + dot w (T.v k) = 0 := by
        have e : dot u (T.v k) + dot w (T.v k) =
            (u 0 + w 0) * T.v k 0 + (u 1 + w 1) * T.v k 1 + (u 2 + w 2) * T.v k 2 := by
          unfold dot; ring
        rw [e, hs 0, hs 1, hs 2]; ring
      have := hU k; have := hW k; linarith
    have := dot_self_eq_zero_of_orth T u horth
    linarith
  · have hpos : 0 < 1 - dot u w ^ 2 := by
      have : dot u w ^ 2 ≤ 1 := by
        have hcs := N8.cross_norm_sq u w
        rw [hu, hw] at hcs
        have : 0 ≤ dot (cross u w) (cross u w) := by
          unfold dot; nlinarith [sq_nonneg (cross u w 0), sq_nonneg (cross u w 1),
            sq_nonneg (cross u w 2)]
        linarith
      rcases lt_or_eq_of_le this with h | h
      · linarith
      · exact absurd h hD
    set n := cross u w
    have e01 := lune_dot_ge u w (T.v 0) (T.v 1) hu hw hg (hU 0) (hW 0) (hU 1) (hW 1)
    have e12 := lune_dot_ge u w (T.v 1) (T.v 2) hu hw hg (hU 1) (hW 1) (hU 2) (hW 2)
    have e20 := lune_dot_ge u w (T.v 2) (T.v 0) hu hw hg (hU 2) (hW 2) (hU 0) (hW 0)
    by_contra hall
    push_neg at hall
    obtain ⟨a01, a12, a20⟩ := hall
    have p01 : dot n (T.v 0) * dot n (T.v 1) < 0 := by nlinarith
    have p12 : dot n (T.v 1) * dot n (T.v 2) < 0 := by nlinarith
    have p20 : dot n (T.v 2) * dot n (T.v 0) < 0 := by nlinarith
    have hsq : 0 ≤ (dot n (T.v 0) * dot n (T.v 1)) * (dot n (T.v 1) * dot n (T.v 2)) *
        (dot n (T.v 2) * dot n (T.v 0)) := by
      have : (dot n (T.v 0) * dot n (T.v 1)) * (dot n (T.v 1) * dot n (T.v 2)) *
          (dot n (T.v 2) * dot n (T.v 0)) = (dot n (T.v 0) * dot n (T.v 1) * dot n (T.v 2)) ^ 2 := by
        ring
      rw [this]; positivity
    have pa := mul_pos_of_neg_of_neg p01 p12
    have := mul_neg_of_pos_of_neg pa p20
    linarith

/-- Equilateral triangle: some pair has nonnegative inner product ⇒ `c ≥ 0`. -/
lemma cos_nonneg_of_pair {T : SphericalTriangle} {c : ℝ} (hT : T.IsEquilateralWithEdgeCos c)
    (h : 0 ≤ dot (T.v 0) (T.v 1) ∨ 0 ≤ dot (T.v 1) (T.v 2) ∨ 0 ≤ dot (T.v 2) (T.v 0)) :
    0 ≤ c := by
  obtain ⟨h01, h12, h20⟩ := hT
  rcases h with h | h | h
  · linarith
  · linarith
  · linarith

/-- The two separating normals of an RP² pair: `T₁` in the quarter `u ≥ 0, w ≥ 0`, and `-T₂` in the
    quarter `u ≥ 0, w ≤ 0`. -/
theorem pair_quarters {T₁ T₂ : SphericalTriangle} (h : DisjointInteriors T₁ T₂)
    (hn : DisjointInteriors T₁ (neg T₂)) :
    ∃ u w : Vec3, dot u u = 1 ∧ dot w w = 1 ∧
      (∀ k, 0 ≤ dot u (T₁.v k)) ∧ (∀ k, 0 ≤ dot w (T₁.v k)) ∧
      (∀ k, 0 ≤ dot u ((neg T₂).v k)) ∧ (∀ k, dot w ((neg T₂).v k) ≤ 0) := by
  obtain ⟨u, hu, hu1, hu2⟩ := exists_separating_unit_normal h
  obtain ⟨w, hw, hw1, hw2⟩ := exists_separating_unit_normal hn
  refine ⟨u, w, hu, hw, hu1, hw1, ?_, hw2⟩
  intro k
  fin_cases k
  · show 0 ≤ dot u (-T₂.v 0); rw [dot_neg_right]; linarith [hu2 0]
  · show 0 ≤ dot u (-T₂.v 2); rw [dot_neg_right]; linarith [hu2 2]
  · show 0 ≤ dot u (-T₂.v 1); rw [dot_neg_right]; linarith [hu2 1]

/-- **RP², N = 2 bound**: `c ≥ 0`, i.e. `θ ≤ 90°`. -/
theorem rp2_n2_cos_nonneg {c : ℝ} (P : RP2Packing 2 c) : 0 ≤ c := by
  obtain ⟨u, w, hu, hw, hU1, hW1, hU2, hW2⟩ :=
    pair_quarters (P.disjoint 0 1 (by decide)) (P.disjoint_neg 0 1 (by decide))
  by_cases hg : dot u w ≤ 0
  · exact cos_nonneg_of_pair (P.equilateral 0) (lune_pair_nonneg _ u w hu hw hg hU1 hW1)
  · push_neg at hg
    have hw' : dot (-w) (-w) = 1 := by rw [dot_neg_neg]; exact hw
    have hg' : dot u (-w) ≤ 0 := by rw [dot_neg_right]; linarith
    have hW' : ∀ k, 0 ≤ dot (-w) ((neg (P.triangles 1)).v k) := by
      intro k; rw [dot_neg_left]; linarith [hW2 k]
    exact cos_nonneg_of_pair (neg_equilateral (P.equilateral 1))
      (lune_pair_nonneg _ u (-w) hu hw' hg' hU2 hW')

/-- Two coordinate octants `(+,+,+)` and `(+,-,+)`: an RP² packing at `c = 0`. -/
noncomputable def n2Octants : RP2Packing 2 0 where
  triangles i := if i = 0 then N8.octTri true true true else N8.octTri true false true
  equilateral i := by
    by_cases h : i = 0
    · simp only [h, if_true]; exact N8.octTri_equilateral _ _ _
    · simp only [h, if_false]; exact N8.octTri_equilateral _ _ _
  disjoint i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · apply disjoint_of_weak_sep _ _ ![0, 1, 0] (by simp [dot])
      · intro k; fin_cases k <;> simp [N8.octTri, N8.octV, N8.sg, dot]
      · intro k; fin_cases k <;> simp [N8.octTri, N8.octV, N8.sg, dot]
    · apply disjoint_of_weak_sep _ _ ![0, -1, 0] (by simp [dot])
      · intro k; fin_cases k <;> simp [N8.octTri, N8.octV, N8.sg, dot]
      · intro k; fin_cases k <;> simp [N8.octTri, N8.octV, N8.sg, dot]
    · exact absurd rfl hij
  disjoint_neg i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · apply disjoint_of_weak_sep _ _ ![1, 0, 0] (by simp [dot])
      · intro k; fin_cases k <;> simp [N8.octTri, N8.octV, N8.sg, dot]
      · intro k; fin_cases k <;> simp [neg, N8.octTri, N8.octV, N8.sg, dot]
    · apply disjoint_of_weak_sep _ _ ![1, 0, 0] (by simp [dot])
      · intro k; fin_cases k <;> simp [N8.octTri, N8.octV, N8.sg, dot]
      · intro k; fin_cases k <;> simp [neg, N8.octTri, N8.octV, N8.sg, dot]
    · exact absurd rfl hij

/-- **RP², N = 2 sharp bound**: `θ ≤ 90°`, attained. -/
theorem rp2_n2_sharp_bound :
    (∀ c : ℝ, ∀ _ : RP2Packing 2 c, 0 ≤ c) ∧ Nonempty (RP2Packing 2 0) :=
  ⟨fun _ P => rp2_n2_cos_nonneg P, ⟨n2Octants⟩⟩

/-- **RP², N ≥ 2 bound**: every RP² packing with at least two triangles has `θ ≤ 90°`. -/
theorem rp2_cos_nonneg_of_two_le {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (P : RP2Packing N c) : 0 ≤ c :=
  rp2_n2_cos_nonneg (P.restrict (fun i => Fin.castLE hN i) (Fin.castLE_injective hN))

end RP2

end SphereTriangles
