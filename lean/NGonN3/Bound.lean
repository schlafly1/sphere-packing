/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The sharp bound for three regular spherical `n`-gons.

For three regular spherical `n`-gons (`n ≥ 3`) of circumradius `R ∈ (0, π/2)` with pairwise
disjoint interiors, `tan R ≤ tan R*(n)`, i.e. `R ≤ R*(n)`.

Proof: choose cyclic separating unit normals `u₀₁, u₁₂, u₂₀` (`exists_separator`, geometric
Hahn–Banach):
  `u₀₁ ∈ P₀*, -u₀₁ ∈ P₁*`,  `u₁₂ ∈ P₁*, -u₁₂ ∈ P₂*`,  `u₂₀ ∈ P₂*, -u₂₀ ∈ P₀*`.
If `tan R > tan R*`, then `gmin > g0/2 > 0` and the dual-cone inequality on `P₀` for the pair
`u₀₁, -u₂₀` gives `g0 ⟨u₀₁, u₂₀⟩ ≤ -gmin`; similarly on `P₁`, `P₂`. Summing,
`g0 (sum of dots) ≤ -3 gmin`, while `|u₀₁ + u₁₂ + u₂₀|² = 3 + 2 (sum of dots) ≥ 0`.
Hence `2 gmin ≤ g0`: contradiction.

At `R = R*` all inequalities are equalities: the three separators have pairwise inner products
`-1/2` and sum to zero (`n3_equality_separators`).

This dual-cone argument is uniform in `n`. (For even `n` the inscribed-cap bound `r ≤ 60°` is also
sharp, but for odd `n` it is not, so we do not use it.)
-/
module

public import NGonN3.DualCone
public meta import NGonN3.DualCone

@[expose] public section

namespace NGonN3

noncomputable section

open Real RegularNGon

/-- `|u + v + w|² ≥ 0` for unit vectors: the sum of pairwise dots is at least `-3/2`. -/
lemma sum_three_unit_dots (u v w : Vec3) (hu : dot u u = 1) (hv : dot v v = 1)
    (hw : dot w w = 1) : -3 / 2 ≤ dot u v + dot v w + dot w u := by
  have h := dot_self_nonneg (u + v + w)
  have e : dot (u + v + w) (u + v + w) =
      dot u u + dot v v + dot w w + 2 * (dot u v + dot v w + dot w u) := by
    simp only [dot, Pi.add_apply]; ring
  linarith

lemma neg_mem_dualCone {n : ℕ} {R : ℝ} (P : RegularNGon n R) {u : Vec3}
    (h : ∀ k, dot u (P.vertex k) ≤ 0) : -u ∈ P.dualCone := by
  intro k; rw [dot_neg_left]; linarith [h k]

lemma unit_neg {u : Vec3} (hu : dot u u = 1) : dot (-u) (-u) = 1 := by
  rw [dot_neg_left, dot_neg_right, neg_neg, hu]

/-- Every packing of three regular `n`-gons admits cyclic separating unit normals. -/
theorem ThreeNGonPacking.exists_cyclic_separators {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R)
    (hR1 : R < π / 2) (pk : ThreeNGonPacking n R) :
    ∃ u₀₁ u₁₂ u₂₀ : Vec3, dot u₀₁ u₀₁ = 1 ∧ dot u₁₂ u₁₂ = 1 ∧ dot u₂₀ u₂₀ = 1 ∧
      (∀ k, 0 ≤ dot u₀₁ ((pk.poly 0).vertex k)) ∧ (∀ k, dot u₀₁ ((pk.poly 1).vertex k) ≤ 0) ∧
      (∀ k, 0 ≤ dot u₁₂ ((pk.poly 1).vertex k)) ∧ (∀ k, dot u₁₂ ((pk.poly 2).vertex k) ≤ 0) ∧
      (∀ k, 0 ≤ dot u₂₀ ((pk.poly 2).vertex k)) ∧ (∀ k, dot u₂₀ ((pk.poly 0).vertex k) ≤ 0) := by
  obtain ⟨u₀₁, h1, h2, h3⟩ := exists_separator hn hR0 hR1 _ _ (pk.disjoint 0 1 (by decide))
  obtain ⟨u₁₂, h4, h5, h6⟩ := exists_separator hn hR0 hR1 _ _ (pk.disjoint 1 2 (by decide))
  obtain ⟨u₂₀, h7, h8, h9⟩ := exists_separator hn hR0 hR1 _ _ (pk.disjoint 2 0 (by decide))
  exact ⟨u₀₁, u₁₂, u₂₀, h1, h4, h7, h2, h3, h5, h6, h8, h9⟩

/-- **Lune bound for cyclically separated `n`-gons.** -/
theorem lune_bound_of_separators {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (P₀ P₁ P₂ : RegularNGon n R) (u₀₁ u₁₂ u₂₀ : Vec3)
    (hu01 : dot u₀₁ u₀₁ = 1) (hu12 : dot u₁₂ u₁₂ = 1) (hu20 : dot u₂₀ u₂₀ = 1)
    (h01_0 : ∀ k, 0 ≤ dot u₀₁ (P₀.vertex k)) (h01_1 : ∀ k, dot u₀₁ (P₁.vertex k) ≤ 0)
    (h12_1 : ∀ k, 0 ≤ dot u₁₂ (P₁.vertex k)) (h12_2 : ∀ k, dot u₁₂ (P₂.vertex k) ≤ 0)
    (h20_2 : ∀ k, 0 ≤ dot u₂₀ (P₂.vertex k)) (h20_0 : ∀ k, dot u₂₀ (P₀.vertex k) ≤ 0) :
    tan R ≤ tauStar n := by
  by_contra htan
  push Not at htan
  have hlt := two_gmin_gt hn hR0 hR1 htan
  have hg0 := g0_pos (n := n) hR0 hR1
  have hgm : 0 ≤ gmin n R := by linarith
  have a := dual_cone_inequality hn hR0 hR1 P₀ hgm u₀₁ (-u₂₀) h01_0 (neg_mem_dualCone P₀ h20_0)
    hu01 (unit_neg hu20)
  have b := dual_cone_inequality hn hR0 hR1 P₁ hgm u₁₂ (-u₀₁) h12_1 (neg_mem_dualCone P₁ h01_1)
    hu12 (unit_neg hu01)
  have c := dual_cone_inequality hn hR0 hR1 P₂ hgm u₂₀ (-u₁₂) h20_2 (neg_mem_dualCone P₂ h12_2)
    hu20 (unit_neg hu12)
  rw [dot_neg_right] at a b c
  have hsum := sum_three_unit_dots u₀₁ u₁₂ u₂₀ hu01 hu12 hu20
  rw [dot_comm u₀₁ u₂₀] at a
  rw [dot_comm u₁₂ u₀₁] at b
  rw [dot_comm u₂₀ u₁₂] at c
  have hs : g0 n R * (-3 / 2) ≤ g0 n R * (dot u₀₁ u₁₂ + dot u₁₂ u₂₀ + dot u₂₀ u₀₁) :=
    mul_le_mul_of_nonneg_left hsum hg0.le
  nlinarith

/-- **Sharp upper bound (tangent form).** Any packing of three congruent regular spherical
`n`-gons (`n ≥ 3`) of circumradius `R ∈ (0, π/2)` has `tan R ≤ tan R*(n)`. -/
theorem n3_tan_circumradius_le {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (pk : ThreeNGonPacking n R) : tan R ≤ tauStar n := by
  obtain ⟨u₀₁, u₁₂, u₂₀, h1, h2, h3, a, b, c, d, e, f⟩ :=
    pk.exists_cyclic_separators hn hR0 hR1
  exact lune_bound_of_separators hn hR0 hR1 _ _ _ u₀₁ u₁₂ u₂₀ h1 h2 h3 a b c d e f

/-- **Sharp upper bound.** Any packing of three congruent regular spherical `n`-gons (`n ≥ 3`) of
circumradius `R ∈ (0, π/2)` (pairwise disjoint interiors) has `R ≤ R*(n)`. -/
theorem n3_circumradius_le {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (pk : ThreeNGonPacking n R) : R ≤ Rstar n := by
  have h := n3_tan_circumradius_le hn hR0 hR1 pk
  rw [← arctan_tan (by linarith) hR1]
  exact arctan_strictMono.monotone h

/-- **Equality case, rigidity of the separators.** In any packing at `R = R*(n)`, the cyclic
separating unit normals have pairwise inner products `-1/2` and sum to zero (the three separating
great circles are meridians `120°` apart about a common axis). -/
theorem n3_equality_separators {n : ℕ} (hn : 3 ≤ n) (pk : ThreeNGonPacking n (Rstar n)) :
    ∃ u₀₁ u₁₂ u₂₀ : Vec3, dot u₀₁ u₀₁ = 1 ∧ dot u₁₂ u₁₂ = 1 ∧ dot u₂₀ u₂₀ = 1 ∧
      (∀ k, 0 ≤ dot u₀₁ ((pk.poly 0).vertex k)) ∧ (∀ k, dot u₀₁ ((pk.poly 1).vertex k) ≤ 0) ∧
      (∀ k, 0 ≤ dot u₁₂ ((pk.poly 1).vertex k)) ∧ (∀ k, dot u₁₂ ((pk.poly 2).vertex k) ≤ 0) ∧
      (∀ k, 0 ≤ dot u₂₀ ((pk.poly 2).vertex k)) ∧ (∀ k, dot u₂₀ ((pk.poly 0).vertex k) ≤ 0) ∧
      dot u₀₁ u₁₂ = -1 / 2 ∧ dot u₁₂ u₂₀ = -1 / 2 ∧ dot u₂₀ u₀₁ = -1 / 2 ∧
      u₀₁ + u₁₂ + u₂₀ = 0 := by
  have hR0 := Rstar_pos hn
  have hR1 : Rstar n < π / 2 := Rstar_lt
  obtain ⟨u₀₁, u₁₂, u₂₀, h1, h2, h3, a, b, c, d, e, f⟩ :=
    pk.exists_cyclic_separators hn hR0 hR1
  refine ⟨u₀₁, u₁₂, u₂₀, h1, h2, h3, a, b, c, d, e, f, ?_⟩
  have hge : tauStar n ≤ tan (Rstar n) := by rw [tan_Rstar']
  have hf := fTan_tauStar hn
  rw [← tan_Rstar'] at hf
  have x := dual_cone_inequality_fTan hn hR0 hR1 _ hge u₀₁ (-u₂₀) a (neg_mem_dualCone _ f)
    h1 (unit_neg h3)
  have y := dual_cone_inequality_fTan hn hR0 hR1 _ hge u₁₂ (-u₀₁) c (neg_mem_dualCone _ b)
    h2 (unit_neg h1)
  have z := dual_cone_inequality_fTan hn hR0 hR1 _ hge u₂₀ (-u₁₂) e (neg_mem_dualCone _ d)
    h3 (unit_neg h2)
  rw [hf, dot_neg_right] at x y z
  have hsum := sum_three_unit_dots u₀₁ u₁₂ u₂₀ h1 h2 h3
  rw [dot_comm u₀₁ u₂₀] at x
  rw [dot_comm u₁₂ u₀₁] at y
  rw [dot_comm u₂₀ u₁₂] at z
  have e1 : dot u₀₁ u₁₂ = -1 / 2 := by linarith
  have e2 : dot u₁₂ u₂₀ = -1 / 2 := by linarith
  have e3 : dot u₂₀ u₀₁ = -1 / 2 := by linarith
  refine ⟨e1, e2, e3, ?_⟩
  have hnorm : dot (u₀₁ + u₁₂ + u₂₀) (u₀₁ + u₁₂ + u₂₀) = 0 := by
    have : dot (u₀₁ + u₁₂ + u₂₀) (u₀₁ + u₁₂ + u₂₀) =
        dot u₀₁ u₀₁ + dot u₁₂ u₁₂ + dot u₂₀ u₂₀ +
          2 * (dot u₀₁ u₁₂ + dot u₁₂ u₂₀ + dot u₂₀ u₀₁) := by
      simp only [dot, Pi.add_apply]; ring
    rw [this, h1, h2, h3, e1, e2, e3]; norm_num
  exact eq_zero_of_dot_self_eq_zero _ hnorm

end

end NGonN3
