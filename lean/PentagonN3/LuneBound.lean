/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The sharp three-pentagon lune bound.

For three regular spherical pentagons of circumradius `R ∈ (0, π/2)` with pairwise disjoint
interiors, `tan R ≤ 2`, i.e. `R ≤ arctan 2`.

Proof: choose cyclic separating unit normals `u₀₁, u₁₂, u₂₀` (`exists_separator`):
  `u₀₁ ∈ P₀*, -u₀₁ ∈ P₁*`,  `u₁₂ ∈ P₁*, -u₁₂ ∈ P₂*`,  `u₂₀ ∈ P₂*, -u₂₀ ∈ P₀*`.
If `tan R > 2`, then `gram2 > 0` and the dual-cone inequality on `P₀` for the pair
`u₀₁, -u₂₀` gives `gram0 ⟨u₀₁, u₂₀⟩ ≤ -gram2`; similarly on `P₁`, `P₂`. Summing,
`gram0 (sum of dots) ≤ -3 gram2`, while `|u₀₁ + u₁₂ + u₂₀|² = 3 + 2 (sum of dots) ≥ 0`.
Hence `2 gram2 ≤ gram0`, i.e. `(5 + √5) S (S - 4C) ≤ 0`, so `sin² R ≤ 4 cos² R`: contradiction.
-/
module

public import PentagonN3.DualConeInequality
public meta import PentagonN3.DualConeInequality
public import PentagonN3.Separation
public meta import PentagonN3.Separation

@[expose] public section

namespace PentagonN3

open Fin.CommRing

noncomputable section

open RegularPentagon

/-- `|u + v + w|² ≥ 0` for unit vectors: the sum of pairwise dots is at least `-3/2`. -/
lemma sum_three_unit_dots (u v w : Vec3) (hu : dot u u = 1) (hv : dot v v = 1)
    (hw : dot w w = 1) : -3 / 2 ≤ dot u v + dot v w + dot w u := by
  have h := dot_self_nonneg (u + v + w)
  have e : dot (u + v + w) (u + v + w) =
      dot u u + dot v v + dot w w + 2 * (dot u v + dot v w + dot w u) := by
    simp only [dot, Pi.add_apply]; ring
  linarith

lemma neg_mem_dualCone {R : ℝ} (P : RegularPentagon R) {u : Vec3}
    (h : ∀ k, dot u (P.vertex k) ≤ 0) : -u ∈ P.dualCone := by
  intro k; rw [dot_neg_left]; linarith [h k]

/-- The three cyclic dual-cone inequalities, summed: `gram0 · (sum of dots) ≤ -3 gram2`, provided
`gram2 ≥ 0`. -/
lemma cyclic_dual_cone_sum {R : ℝ} (hR0 : 0 < R) (hR1 : R < Real.pi / 2) (h2 : 0 ≤ gram2 R)
    (P₀ P₁ P₂ : RegularPentagon R) (u₀₁ u₁₂ u₂₀ : Vec3)
    (hu01 : dot u₀₁ u₀₁ = 1) (hu12 : dot u₁₂ u₁₂ = 1) (hu20 : dot u₂₀ u₂₀ = 1)
    (h01_0 : ∀ k, 0 ≤ dot u₀₁ (P₀.vertex k)) (h01_1 : ∀ k, dot u₀₁ (P₁.vertex k) ≤ 0)
    (h12_1 : ∀ k, 0 ≤ dot u₁₂ (P₁.vertex k)) (h12_2 : ∀ k, dot u₁₂ (P₂.vertex k) ≤ 0)
    (h20_2 : ∀ k, 0 ≤ dot u₂₀ (P₂.vertex k)) (h20_0 : ∀ k, dot u₂₀ (P₀.vertex k) ≤ 0) :
    gram2 R ≤ -(gram0 R * dot u₀₁ u₂₀) ∧ gram2 R ≤ -(gram0 R * dot u₁₂ u₀₁) ∧
      gram2 R ≤ -(gram0 R * dot u₂₀ u₁₂) := by
  have nu : ∀ u : Vec3, dot u u = 1 → dot (-u) (-u) = 1 := fun u hu => by
    rw [dot_neg_left, dot_neg_right, neg_neg, hu]
  have a := dual_cone_inequality hR0 hR1 P₀ h2 u₀₁ (-u₂₀) h01_0 (neg_mem_dualCone P₀ h20_0)
    hu01 (nu _ hu20)
  have b := dual_cone_inequality hR0 hR1 P₁ h2 u₁₂ (-u₀₁) h12_1 (neg_mem_dualCone P₁ h01_1)
    hu12 (nu _ hu01)
  have c := dual_cone_inequality hR0 hR1 P₂ h2 u₂₀ (-u₁₂) h20_2 (neg_mem_dualCone P₂ h12_2)
    hu20 (nu _ hu12)
  rw [dot_neg_right] at a b c
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Lune bound for cyclically separated pentagons.** Three regular pentagons of circumradius
`R ∈ (0, π/2)` separated cyclically by unit normals satisfy `tan R ≤ 2`. -/
theorem lune_bound_of_separators {R : ℝ} (hR0 : 0 < R) (hR1 : R < Real.pi / 2)
    (P₀ P₁ P₂ : RegularPentagon R) (u₀₁ u₁₂ u₂₀ : Vec3)
    (hu01 : dot u₀₁ u₀₁ = 1) (hu12 : dot u₁₂ u₁₂ = 1) (hu20 : dot u₂₀ u₂₀ = 1)
    (h01_0 : ∀ k, 0 ≤ dot u₀₁ (P₀.vertex k)) (h01_1 : ∀ k, dot u₀₁ (P₁.vertex k) ≤ 0)
    (h12_1 : ∀ k, 0 ≤ dot u₁₂ (P₁.vertex k)) (h12_2 : ∀ k, dot u₁₂ (P₂.vertex k) ≤ 0)
    (h20_2 : ∀ k, 0 ≤ dot u₂₀ (P₂.vertex k)) (h20_0 : ∀ k, dot u₂₀ (P₀.vertex k) ≤ 0) :
    Real.tan R ≤ 2 := by
  obtain ⟨hs, hc⟩ := trig_pos hR0 hR1
  by_contra htan
  push Not at htan
  have h4 : 4 * Real.cos R ^ 2 < Real.sin R ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at htan
    nlinarith
  obtain ⟨a, b, c⟩ := cyclic_dual_cone_sum hR0 hR1 (gram2_nonneg h4.le) P₀ P₁ P₂ u₀₁ u₁₂ u₂₀
    hu01 hu12 hu20 h01_0 h01_1 h12_1 h12_2 h20_2 h20_0
  have hsum := sum_three_unit_dots u₀₁ u₁₂ u₂₀ hu01 hu12 hu20
  have hg0 := gram0_pos hR0 hR1
  have hscaled : gram0 R * (-3 / 2) ≤ gram0 R * (dot u₀₁ u₁₂ + dot u₁₂ u₂₀ + dot u₂₀ u₀₁) :=
    mul_le_mul_of_nonneg_left hsum hg0.le
  rw [dot_comm u₀₁ u₂₀] at a
  rw [dot_comm u₁₂ u₀₁] at b
  rw [dot_comm u₂₀ u₁₂] at c
  rw [mul_add, mul_add] at hscaled
  have key : 2 * gram2 R - gram0 R ≤ 0 := by linarith
  rw [two_gram2_sub_gram0] at key
  have h5 : 0 < 5 + sqrt5 := by linarith [sqrt5_nonneg]
  have : 0 < (5 + sqrt5) * Real.sin R ^ 2 * (Real.sin R ^ 2 - 4 * Real.cos R ^ 2) / 8 := by
    have : 0 < Real.sin R ^ 2 - 4 * Real.cos R ^ 2 := by linarith
    positivity
  linarith

/-- Every packing of three regular pentagons admits cyclic separating unit normals. -/
theorem ThreePentagonPacking.exists_cyclic_separators {R : ℝ} (hR0 : 0 < R)
    (hR1 : R < Real.pi / 2) (pk : ThreePentagonPacking R) :
    ∃ u₀₁ u₁₂ u₂₀ : Vec3, dot u₀₁ u₀₁ = 1 ∧ dot u₁₂ u₁₂ = 1 ∧ dot u₂₀ u₂₀ = 1 ∧
      (∀ k, 0 ≤ dot u₀₁ ((pk.pent 0).vertex k)) ∧ (∀ k, dot u₀₁ ((pk.pent 1).vertex k) ≤ 0) ∧
      (∀ k, 0 ≤ dot u₁₂ ((pk.pent 1).vertex k)) ∧ (∀ k, dot u₁₂ ((pk.pent 2).vertex k) ≤ 0) ∧
      (∀ k, 0 ≤ dot u₂₀ ((pk.pent 2).vertex k)) ∧ (∀ k, dot u₂₀ ((pk.pent 0).vertex k) ≤ 0) := by
  obtain ⟨u₀₁, h1, h2, h3⟩ := exists_separator hR0 hR1 _ _ (pk.disjoint 0 1 (by decide))
  obtain ⟨u₁₂, h4, h5, h6⟩ := exists_separator hR0 hR1 _ _ (pk.disjoint 1 2 (by decide))
  obtain ⟨u₂₀, h7, h8, h9⟩ := exists_separator hR0 hR1 _ _ (pk.disjoint 2 0 (by decide))
  exact ⟨u₀₁, u₁₂, u₂₀, h1, h4, h7, h2, h3, h5, h6, h8, h9⟩

/-- **Sharp upper bound (tangent form).** Any packing of three congruent regular spherical
pentagons of circumradius `R ∈ (0, π/2)` has `tan R ≤ 2`. -/
theorem n3_regular_pentagon_tan_circumradius_le {R : ℝ} (hR0 : 0 < R) (hR1 : R < Real.pi / 2)
    (pk : ThreePentagonPacking R) : Real.tan R ≤ 2 := by
  obtain ⟨u₀₁, u₁₂, u₂₀, h1, h2, h3, a, b, c, d, e, f⟩ := pk.exists_cyclic_separators hR0 hR1
  exact lune_bound_of_separators hR0 hR1 _ _ _ u₀₁ u₁₂ u₂₀ h1 h2 h3 a b c d e f

/-- **Sharp upper bound.** Any packing of three congruent regular spherical pentagons on `S²` of
circumradius `R ∈ (0, π/2)` (pairwise disjoint interiors) has `R ≤ arctan 2`. Equality is attained
by the icosahedral packing `icosahedralPacking` (see `n3_regular_pentagon_existence`). -/
theorem n3_regular_pentagon_circumradius_le {R : ℝ} (hR0 : 0 < R) (hR1 : R < Real.pi / 2)
    (pk : ThreePentagonPacking R) : R ≤ Real.arctan 2 := by
  have h := n3_regular_pentagon_tan_circumradius_le hR0 hR1 pk
  rw [← Real.arctan_tan (by linarith) hR1]
  exact Real.arctan_strictMono.monotone h

/-! ### The equality case (partial uniqueness) -/

/-- **Equality case, rigidity of the separators.** In any packing with `R = arctan 2`, the cyclic
separating unit normals form an equilateral triple on a great circle: they sum to zero and
have pairwise inner products `-1/2` (the three separating great circles are meridians `120°`
apart about a common axis). -/
theorem n3_equality_separators (pk : ThreePentagonPacking (Real.arctan 2)) :
    ∃ u₀₁ u₁₂ u₂₀ : Vec3, dot u₀₁ u₀₁ = 1 ∧ dot u₁₂ u₁₂ = 1 ∧ dot u₂₀ u₂₀ = 1 ∧
      (∀ k, 0 ≤ dot u₀₁ ((pk.pent 0).vertex k)) ∧ (∀ k, dot u₀₁ ((pk.pent 1).vertex k) ≤ 0) ∧
      (∀ k, 0 ≤ dot u₁₂ ((pk.pent 1).vertex k)) ∧ (∀ k, dot u₁₂ ((pk.pent 2).vertex k) ≤ 0) ∧
      (∀ k, 0 ≤ dot u₂₀ ((pk.pent 2).vertex k)) ∧ (∀ k, dot u₂₀ ((pk.pent 0).vertex k) ≤ 0) ∧
      dot u₀₁ u₁₂ = -1 / 2 ∧ dot u₁₂ u₂₀ = -1 / 2 ∧ dot u₂₀ u₀₁ = -1 / 2 ∧
      u₀₁ + u₁₂ + u₂₀ = 0 := by
  have hR0 : 0 < Real.arctan 2 := by
    rw [← Real.arctan_zero]; exact Real.arctan_strictMono (by norm_num)
  have hR1 : Real.arctan 2 < Real.pi / 2 := Real.arctan_lt_pi_div_two 2
  obtain ⟨u₀₁, u₁₂, u₂₀, h1, h2, h3, a, b, c, d, e, f⟩ := pk.exists_cyclic_separators hR0 hR1
  refine ⟨u₀₁, u₁₂, u₂₀, h1, h2, h3, a, b, c, d, e, f, ?_⟩
  obtain ⟨hs, hc⟩ := trig_pos hR0 hR1
  have htan : Real.tan (Real.arctan 2) = 2 := Real.tan_arctan 2
  have h4 : Real.sin (Real.arctan 2) ^ 2 = 4 * Real.cos (Real.arctan 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hc.ne'] at htan
    rw [htan]; ring
  have hhalf : 2 * gram2 (Real.arctan 2) = gram0 (Real.arctan 2) := by
    have := two_gram2_sub_gram0 (Real.arctan 2)
    rw [h4] at this; linarith
  have hg0 := gram0_pos hR0 hR1
  obtain ⟨x, y, z⟩ := cyclic_dual_cone_sum hR0 hR1 (gram2_nonneg h4.ge) _ _ _ u₀₁ u₁₂ u₂₀
    h1 h2 h3 a b c d e f
  -- each dot is ≤ -1/2
  have half : ∀ t : ℝ, gram2 (Real.arctan 2) ≤ -(gram0 (Real.arctan 2) * t) → t ≤ -1 / 2 := by
    intro t ht
    have : gram0 (Real.arctan 2) * (t + 1 / 2) ≤ gram0 (Real.arctan 2) * 0 := by linarith
    linarith [le_of_mul_le_mul_left this hg0]
  have dx : dot u₀₁ u₂₀ ≤ -1 / 2 := half _ x
  have dy : dot u₁₂ u₀₁ ≤ -1 / 2 := half _ y
  have dz : dot u₂₀ u₁₂ ≤ -1 / 2 := half _ z
  have hsum := sum_three_unit_dots u₀₁ u₁₂ u₂₀ h1 h2 h3
  rw [dot_comm u₀₁ u₂₀] at dx
  rw [dot_comm u₁₂ u₀₁] at dy
  rw [dot_comm u₂₀ u₁₂] at dz
  have e1 : dot u₀₁ u₁₂ = -1 / 2 := by linarith
  have e2 : dot u₁₂ u₂₀ = -1 / 2 := by linarith
  have e3 : dot u₂₀ u₀₁ = -1 / 2 := by linarith
  refine ⟨e1, e2, e3, ?_⟩
  -- |u₀₁ + u₁₂ + u₂₀|² = 0
  have hnorm : dot (u₀₁ + u₁₂ + u₂₀) (u₀₁ + u₁₂ + u₂₀) = 0 := by
    have : dot (u₀₁ + u₁₂ + u₂₀) (u₀₁ + u₁₂ + u₂₀) =
        dot u₀₁ u₀₁ + dot u₁₂ u₁₂ + dot u₂₀ u₂₀ +
          2 * (dot u₀₁ u₁₂ + dot u₁₂ u₂₀ + dot u₂₀ u₀₁) := by
      simp only [dot, Pi.add_apply]; ring
    rw [this, h1, h2, h3, e1, e2, e3]; norm_num
  exact eq_zero_of_dot_self_eq_zero _ hnorm

end

end PentagonN3
