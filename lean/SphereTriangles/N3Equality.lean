/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Equality analysis for N = 3 at the optimum `cos a = -1/3` (`θ = 120°`).

`n3_optimal_lune_structure`: in ANY optimal 3-packing, the three separating great circles
(unit normals `u₀₁, u₁₂, u₂₀`) satisfy `u₀₁ + u₁₂ + u₂₀ = 0` (pairwise at 120°, so all three
circles pass through a common axis and cut S² into three 120° lunes), and every triangle has
a vertex on that common axis (orthogonal to all three normals). Moreover each triangle has
two of its edges on the two great circles bounding its lune (`pairsum = 0` facts).

This is the structural core of the Class I / Class II classification; turning it into explicit
congruence with `n3TetrahedralPacking` / `n3FlippedLunePacking` is NOT yet formalized.
-/
module

public import SphereTriangles.SeparationBound
public meta import SphereTriangles.SeparationBound


@[expose] public section

namespace SphereTriangles

open SphericalTriangle

noncomputable section

/-- Equality case of `dual_cone_algebraic_step` (for `c < 0`). -/
lemma dual_cone_equality_step
    (D c α₀ α₁ α₂ β₀ β₁ β₂ ip : ℝ)
    (hD : 0 < D) (hc_gt : -1 / 2 < c) (hc_lt : c < 0)
    (hα0 : 0 ≤ α₀) (hα1 : 0 ≤ α₁) (hα2 : 0 ≤ α₂)
    (hβ0 : 0 ≤ β₀) (hβ1 : 0 ≤ β₁) (hβ2 : 0 ≤ β₂)
    (hnorm1 : (1 - c ^ 2) * (α₀ + α₁ + α₂) ^ 2 - D ^ 2 =
      2 * (1 - c) * (1 + 2 * c) * (α₀ * α₁ + α₁ * α₂ + α₂ * α₀))
    (hnorm2 : (1 - c ^ 2) * (β₀ + β₁ + β₂) ^ 2 - D ^ 2 =
      2 * (1 - c) * (1 + 2 * c) * (β₀ * β₁ + β₁ * β₂ + β₂ * β₀))
    (hid : D ^ 2 * ip =
      (1 - c) * ((1 + 2 * c) * (α₀ * β₀ + α₁ * β₁ + α₂ * β₂) -
                 c * (α₀ + α₁ + α₂) * (β₀ + β₁ + β₂)))
    (heq : (1 + c) * ip = -c) :
    α₀ * α₁ + α₁ * α₂ + α₂ * α₀ = 0 ∧ β₀ * β₁ + β₁ * β₂ + β₂ * β₀ = 0 ∧
      α₀ * β₀ + α₁ * β₁ + α₂ * β₂ = 0 := by
  have hpa : 0 ≤ α₀ * α₁ + α₁ * α₂ + α₂ * α₀ :=
    add_nonneg (add_nonneg (mul_nonneg hα0 hα1) (mul_nonneg hα1 hα2)) (mul_nonneg hα2 hα0)
  have hpb : 0 ≤ β₀ * β₁ + β₁ * β₂ + β₂ * β₀ :=
    add_nonneg (add_nonneg (mul_nonneg hβ0 hβ1) (mul_nonneg hβ1 hβ2)) (mul_nonneg hβ2 hβ0)
  have hdg : 0 ≤ α₀ * β₀ + α₁ * β₁ + α₂ * β₂ :=
    add_nonneg (add_nonneg (mul_nonneg hα0 hβ0) (mul_nonneg hα1 hβ1)) (mul_nonneg hα2 hβ2)
  have h1c : 0 < 1 - c := by linarith
  have h1pc : 0 < 1 + c := by linarith
  have h12c : 0 < 1 + 2 * c := by linarith
  have hK : 0 < 2 * (1 - c) * (1 + 2 * c) := mul_pos (mul_pos two_pos h1c) h12c
  have h1mc2 : 0 < 1 - c ^ 2 := by
    have : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
    rw [this]; exact mul_pos h1c h1pc
  have hSa : 0 ≤ α₀ + α₁ + α₂ := by linarith
  have hSb : 0 ≤ β₀ + β₁ + β₂ := by linarith
  set A := (1 - c ^ 2) * (α₀ + α₁ + α₂) ^ 2 with hAdef
  set B := (1 - c ^ 2) * (β₀ + β₁ + β₂) ^ 2 with hBdef
  set P := (1 - c ^ 2) * (α₀ + α₁ + α₂) * (β₀ + β₁ + β₂) with hPdef
  have hA : D ^ 2 ≤ A := by linarith [mul_nonneg hK.le hpa]
  have hB : D ^ 2 ≤ B := by linarith [mul_nonneg hK.le hpb]
  have hP0 : 0 ≤ P := mul_nonneg (mul_nonneg h1mc2.le hSa) hSb
  have hPsq : P * P = A * B := by rw [hAdef, hBdef, hPdef]; ring
  have hD2 : 0 < D ^ 2 := pow_pos hD 2
  have hDD : D ^ 2 * D ^ 2 ≤ A * B := mul_le_mul hA hB hD2.le (le_trans hD2.le hA)
  have hPge : D ^ 2 ≤ P := by
    by_contra hlt; push_neg at hlt
    have := mul_self_lt_mul_self hP0 hlt
    linarith
  have hid2 : D ^ 2 * ((1 + c) * ip) + c * P =
      (1 - c ^ 2) * (1 + 2 * c) * (α₀ * β₀ + α₁ * β₁ + α₂ * β₂) := by
    rw [hPdef]; linear_combination (1 + c) * hid
  rw [heq] at hid2
  have hl : c * (P - D ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc_lt.le (by linarith)
  have hr : 0 ≤ (1 - c ^ 2) * (1 + 2 * c) * (α₀ * β₀ + α₁ * β₁ + α₂ * β₂) :=
    mul_nonneg (mul_pos h1mc2 h12c).le hdg
  have hz : (1 - c ^ 2) * (1 + 2 * c) * (α₀ * β₀ + α₁ * β₁ + α₂ * β₂) = 0 := by linarith
  have hdiag0 : α₀ * β₀ + α₁ * β₁ + α₂ * β₂ = 0 := by
    rcases mul_eq_zero.1 hz with h | h
    · exfalso; have : 0 < (1 - c ^ 2) * (1 + 2 * c) := mul_pos h1mc2 h12c
      linarith
    · exact h
  have hPeq : P = D ^ 2 := by
    have h0 : c * (P - D ^ 2) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · linarith
  have hAB : A * B = D ^ 2 * D ^ 2 := by rw [← hPsq, hPeq]
  have hAeq : A = D ^ 2 := by
    by_contra hne
    have hgt : D ^ 2 < A := lt_of_le_of_ne hA (Ne.symm hne)
    have : D ^ 2 * D ^ 2 < A * B :=
      calc D ^ 2 * D ^ 2 < A * D ^ 2 := mul_lt_mul_of_pos_right hgt hD2
        _ ≤ A * B := mul_le_mul_of_nonneg_left hB (by linarith)
    linarith
  have hBeq : B = D ^ 2 := by
    by_contra hne
    have hgt : D ^ 2 < B := lt_of_le_of_ne hB (Ne.symm hne)
    have : D ^ 2 * D ^ 2 < A * B :=
      calc D ^ 2 * D ^ 2 < D ^ 2 * B := mul_lt_mul_of_pos_left hgt hD2
        _ ≤ A * B := mul_le_mul_of_nonneg_right hA (by linarith)
    linarith
  refine ⟨?_, ?_, hdiag0⟩
  · have : 2 * (1 - c) * (1 + 2 * c) * (α₀ * α₁ + α₁ * α₂ + α₂ * α₀) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  · have : 2 * (1 - c) * (1 + 2 * c) * (β₀ * β₁ + β₁ * β₂ + β₂ * β₀) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h

/-- Nonnegative triple with zero pairwise-product sum has at most one nonzero entry. -/
lemma single_support {a₀ a₁ a₂ : ℝ} (h0 : 0 ≤ a₀) (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂)
    (hp : a₀ * a₁ + a₁ * a₂ + a₂ * a₀ = 0) :
    (a₀ = 0 ∧ a₁ = 0) ∨ (a₁ = 0 ∧ a₂ = 0) ∨ (a₂ = 0 ∧ a₀ = 0) := by
  have p01 : a₀ * a₁ = 0 := by nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h2 h0]
  have p12 : a₁ * a₂ = 0 := by nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h2 h0]
  have p20 : a₂ * a₀ = 0 := by nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h2 h0]
  rcases mul_eq_zero.1 p01 with ha0 | ha1
  · rcases mul_eq_zero.1 p12 with ha1 | ha2
    · exact Or.inl ⟨ha0, ha1⟩
    · exact Or.inr (Or.inr ⟨ha2, ha0⟩)
  · rcases mul_eq_zero.1 p20 with ha2 | ha0
    · exact Or.inr (Or.inl ⟨ha1, ha2⟩)
    · exact Or.inl ⟨ha0, ha1⟩

/-- At `c = -1/3`, if two dual-cone unit normals of `T` meet at exactly 60°
    (`⟨n₁,n₂⟩ = 1/2`, i.e. the lune angle is 120°), then each is orthogonal to two vertices (lies on an edge great circle)
    and they share an orthogonal vertex: `T` has a vertex on both great circles. -/
theorem triangle_vertex_on_both_circles (T : SphericalTriangle)
    (heq : T.IsEquilateralWithEdgeCos (-1 / 3)) (n₁ n₂ : Vec3)
    (hn₁ : dot n₁ n₁ = 1) (hn₂ : dot n₂ n₂ = 1)
    (h₁ : ∀ k : Fin 3, 0 ≤ dot n₁ (T.v k)) (h₂ : ∀ k : Fin 3, 0 ≤ dot n₂ (T.v k))
    (hip : dot n₁ n₂ = 1 / 2) :
    ∃ m : Fin 3, dot n₁ (T.v m) = 0 ∧ dot n₂ (T.v m) = 0 := by
  obtain ⟨hpa, hpb, _⟩ := dual_cone_equality_step
    (det3 (T.v 0) (T.v 1) (T.v 2)) (-1 / 3)
    (dot n₁ (T.v 0)) (dot n₁ (T.v 1)) (dot n₁ (T.v 2))
    (dot n₂ (T.v 0)) (dot n₂ (T.v 1)) (dot n₂ (T.v 2)) (dot n₁ n₂)
    T.pos_oriented (by norm_num) (by norm_num)
    (h₁ 0) (h₁ 1) (h₁ 2) (h₂ 0) (h₂ 1) (h₂ 2)
    (equilateral_dual_cone_norm_identity T _ heq n₁ hn₁)
    (equilateral_dual_cone_norm_identity T _ heq n₂ hn₂)
    (equilateral_dual_cone_inner_identity T _ heq n₁ n₂)
    (by rw [hip]; norm_num)
  rcases single_support (h₁ 0) (h₁ 1) (h₁ 2) hpa with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
  rcases single_support (h₂ 0) (h₂ 1) (h₂ 2) hpb with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;>
  first
    | exact ⟨0, by assumption, by assumption⟩
    | exact ⟨1, by assumption, by assumption⟩
    | exact ⟨2, by assumption, by assumption⟩

lemma dot_sum3_self (a b c : Vec3) :
    dot (a + b + c) (a + b + c) =
      dot a a + dot b b + dot c c + 2 * (dot a b + dot b c + dot c a) := by
  unfold dot; simp only [Pi.add_apply]; ring

lemma eq_zero_of_dot_self_zero {x : Vec3} (h : dot x x = 0) : x = 0 := by
  unfold dot at h
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  ext i; fin_cases i <;> simp [h0, h1, h2]

lemma dot_mid_of_sum_zero {u v w : Vec3} (h : u + v + w = 0) (x : Vec3) :
    dot v x = -(dot u x + dot w x) := by
  have e : ∀ i, v i = -u i - w i := by
    intro i; have := congrFun h i; simp only [Pi.add_apply, Pi.zero_apply] at this; linarith
  unfold dot; rw [e 0, e 1, e 2]; ring

/-- **Structure of every optimal N = 3 packing** (`cos a = -1/3`, `θ = 120°`). -/
theorem n3_optimal_lune_structure (P : ThreeTrianglePacking n3OptimalCosEdge) :
    ∃ u₀₁ u₁₂ u₂₀ : Vec3,
      dot u₀₁ u₀₁ = 1 ∧ dot u₁₂ u₁₂ = 1 ∧ dot u₂₀ u₂₀ = 1 ∧
      u₀₁ + u₁₂ + u₂₀ = 0 ∧
      dot u₀₁ u₁₂ = -1 / 2 ∧ dot u₁₂ u₂₀ = -1 / 2 ∧ dot u₂₀ u₀₁ = -1 / 2 ∧
      (∀ i : Fin 3, ∃ m : Fin 3,
        dot u₀₁ ((P.triangles i).v m) = 0 ∧ dot u₁₂ ((P.triangles i).v m) = 0 ∧
        dot u₂₀ ((P.triangles i).v m) = 0) := by
  obtain ⟨u01, hu01, a0, a1⟩ := exists_separating_unit_normal (P.pairwise_disjoint 0 1 (by decide))
  obtain ⟨u12, hu12, b1, b2⟩ := exists_separating_unit_normal (P.pairwise_disjoint 1 2 (by decide))
  obtain ⟨u20, hu20, c2, c0⟩ := exists_separating_unit_normal (P.pairwise_disjoint 2 0 (by decide))
  have e0 : (P.triangles 0).IsEquilateralWithEdgeCos (-1 / 3) := P.equilateral 0
  have e1 : (P.triangles 1).IsEquilateralWithEdgeCos (-1 / 3) := P.equilateral 1
  have e2 : (P.triangles 2).IsEquilateralWithEdgeCos (-1 / 3) := P.equilateral 2
  have neg_ge : ∀ (u : Vec3) (T : SphericalTriangle), (∀ k, dot u (T.v k) ≤ 0) →
      ∀ k, 0 ≤ dot (negVec u) (T.v k) := fun u T h k => by rw [dot_negVec_left]; linarith [h k]
  have hneg : ∀ u : Vec3, dot u u = 1 → dot (negVec u) (negVec u) = 1 := fun u h => by
    rw [dot_negVec_self, h]
  -- the three dual-cone inequalities
  have i0 := equilateral_dual_cone_inequality _ _ (by norm_num) (by norm_num) e0 u01 (negVec u20)
    hu01 (hneg _ hu20) a0 (neg_ge _ _ c0)
  have i1 := equilateral_dual_cone_inequality _ _ (by norm_num) (by norm_num) e1 u12 (negVec u01)
    hu12 (hneg _ hu01) b1 (neg_ge _ _ a1)
  have i2 := equilateral_dual_cone_inequality _ _ (by norm_num) (by norm_num) e2 u20 (negVec u12)
    hu20 (hneg _ hu12) c2 (neg_ge _ _ b2)
  rw [dot_negVec_right] at i0 i1 i2
  have s := dot_sum3_self u01 u12 u20
  have sn := dot_self_nonneg' (u01 + u12 + u20)
  rw [dot_comm u12 u01] at i1
  rw [dot_comm u01 u20] at i0
  rw [dot_comm u20 u12] at i2
  have j0 : dot u20 u01 ≤ -1 / 2 := by linarith
  have j1 : dot u01 u12 ≤ -1 / 2 := by linarith
  have j2 : dot u12 u20 ≤ -1 / 2 := by linarith
  rw [hu01, hu12, hu20] at s
  have d01 : dot u01 u12 = -1 / 2 := by linarith
  have d12 : dot u12 u20 = -1 / 2 := by linarith
  have d20 : dot u20 u01 = -1 / 2 := by linarith
  have hsum : u01 + u12 + u20 = 0 := eq_zero_of_dot_self_zero (by linarith)
  refine ⟨u01, u12, u20, hu01, hu12, hu20, hsum, d01, d12, d20, ?_⟩
  have fin : ∀ (T : SphericalTriangle), T.IsEquilateralWithEdgeCos (-1 / 3) →
      ∀ (x y z : Vec3), x + y + z = 0 → dot x x = 1 → dot z z = 1 →
      (∀ k, 0 ≤ dot x (T.v k)) → (∀ k, dot z (T.v k) ≤ 0) → dot x z = -1 / 2 →
      ∃ m, dot x (T.v m) = 0 ∧ dot y (T.v m) = 0 ∧ dot z (T.v m) = 0 := by
    intro T hT x y z hs hx hz hxk hzk hxz
    obtain ⟨m, hm1, hm2⟩ := triangle_vertex_on_both_circles T hT x (negVec z) hx (hneg _ hz)
      hxk (neg_ge _ _ hzk) (by rw [dot_negVec_right, hxz]; norm_num)
    rw [dot_negVec_left] at hm2
    refine ⟨m, hm1, ?_, by linarith⟩
    rw [dot_mid_of_sum_zero hs]; linarith
  intro i
  fin_cases i
  · exact fin _ e0 u01 u12 u20 hsum hu01 hu20 a0 c0 (by rw [dot_comm]; exact d20)
  · obtain ⟨m, h1, h2, h3⟩ := fin _ e1 u12 u20 u01 (by rw [← hsum]; abel) hu12 hu01 b1 a1 (by
      rw [dot_comm]; exact d01)
    exact ⟨m, h3, h1, h2⟩
  · obtain ⟨m, h1, h2, h3⟩ := fin _ e2 u20 u01 u12 (by rw [← hsum]; abel) hu20 hu12 c2 b2 (by rw [dot_comm]; exact d12)
    exact ⟨m, h2, h3, h1⟩

end

end SphereTriangles
