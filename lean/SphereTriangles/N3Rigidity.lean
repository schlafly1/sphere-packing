/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
N = 3 rigidity at the optimum `cos a = -1/3` (θ = 120°).

* `unit_vec_unique`: a unit vector is determined by its dots with an orthonormal pair `p, n₁`
  together with the sign of its dot with a third vector `n₂ ⊥ p`.
* `pole_pm`: two unit vectors orthogonal to both lune normals are equal or antipodal
  (the lune axis is `±a`).
* `lune_triangle_unique`: a 120° equilateral triangle in a 120° lune (dual-cone normals
  `n₁, n₂` with `⟨n₁,n₂⟩ = 1/2`) with a given vertex `p` on the lune axis is unique
  (as a vertex set).
* `n3_rigidity`: two optimal 3-packings separated by the same three great circles and with
  the same pole (`+a` or `-a`) for each triangle have identical triangles (as vertex sets).
  Together with `n3_optimal_lune_structure` and `pole_pm`, an optimal packing is determined by
  its lune system and 3 pole signs.
-/
module

public import SphereTriangles.N3Equality
public meta import SphereTriangles.N3Equality


@[expose] public section

namespace SphereTriangles

open SphericalTriangle

noncomputable section

/-- Cauchy–Binet: `det3(a,b,c) · det3(a,b,d)` is the determinant of mixed dot products. -/
lemma det3_mul_det3 (a b c d : Vec3) :
    det3 a b c * det3 a b d =
      dot a a * (dot b b * dot c d - dot b d * dot c b)
        - dot a b * (dot b a * dot c d - dot b d * dot c a)
        + dot a d * (dot b a * dot c b - dot b b * dot c a) := by
  unfold det3 dot cross
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

lemma dot_sub_self (a b : Vec3) :
    dot (a - b) (a - b) = dot a a - 2 * dot a b + dot b b := by
  unfold dot; simp only [Pi.sub_apply]; ring

lemma dot_neg_left' (a b : Vec3) : dot (-a) b = -dot a b := by
  unfold dot; simp only [Pi.neg_apply]; ring

lemma eq_of_dot_eq_one {w w' : Vec3} (hw : dot w w = 1) (hw' : dot w' w' = 1)
    (h : dot w w' = 1) : w = w' := by
  have := dot_sub_self w w'
  rw [hw, hw', h] at this
  exact sub_eq_zero.1 (eq_zero_of_dot_self_zero (by linarith))

theorem unit_vec_unique (p n₁ n₂ w w' : Vec3) (s : ℝ)
    (hp : dot p p = 1) (hn₁ : dot n₁ n₁ = 1) (hpn : dot p n₁ = 0) (hn₂p : dot n₂ p = 0)
    (hw : dot w w = 1) (hw' : dot w' w' = 1) (hs : dot p w = s) (hs' : dot p w' = s)
    (h0 : dot n₁ w = 0) (h0' : dot n₁ w' = 0) (hq : 0 < dot n₂ w) (hq' : 0 < dot n₂ w') :
    w = w' := by
  have hnp : dot n₁ p = 0 := by rw [dot_comm]; exact hpn
  have hwp : dot w p = s := by rw [dot_comm]; exact hs
  have hwp' : dot w' p = s := by rw [dot_comm]; exact hs'
  have hwn : dot w n₁ = 0 := by rw [dot_comm]; exact h0
  have hwn' : dot w' n₁ = 0 := by rw [dot_comm]; exact h0'
  have I1 := det3_mul_det3 p n₁ n₂ w
  have I2 := det3_mul_det3 p n₁ n₂ w'
  have I3 := det3_mul_det3 p n₁ w w
  have I4 := det3_mul_det3 p n₁ w' w'
  have I5 := det3_mul_det3 p n₁ w w'
  simp only [hp, hn₁, hpn, hnp, hn₂p, hs, hs', hwp, hwp', hwn, hwn', h0, h0', hw, hw']
    at I1 I2 I3 I4 I5
  obtain ⟨E, hE⟩ : ∃ E, E = det3 p n₁ n₂ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = det3 p n₁ w := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = det3 p n₁ w' := ⟨_, rfl⟩
  rw [← hE, ← hD] at I1
  rw [← hE, ← hD'] at I2
  rw [← hD] at I3
  rw [← hD'] at I4
  rw [← hD, ← hD'] at I5
  have e1 : E * D = dot n₂ w := by linear_combination I1
  have e2 : E * D' = dot n₂ w' := by linear_combination I2
  have e3 : D * D = 1 - s ^ 2 := by linear_combination I3
  have e4 : D' * D' = 1 - s ^ 2 := by linear_combination I4
  have e5 : D * D' = dot w w' - s ^ 2 := by linear_combination I5
  have hpos : 0 < (E * D) * (E * D') := by rw [e1, e2]; exact mul_pos hq hq'
  have hDD : 0 < D * D' := by
    have h3 : (E * D) * (E * D') = (E * E) * (D * D') := by ring
    rw [h3] at hpos
    exact pos_of_mul_pos_right hpos (mul_self_nonneg E)
  have hsq : (D * D') * (D * D') = (1 - s ^ 2) * (1 - s ^ 2) := by
    have h3 : (D * D') * (D * D') = (D * D) * (D' * D') := by ring
    rw [h3, e3, e4]
  have hnn : 0 ≤ 1 - s ^ 2 := by rw [← e3]; exact mul_self_nonneg D
  have heq : D * D' = 1 - s ^ 2 := by
    rcases mul_self_eq_mul_self_iff.1 hsq with h | h
    · exact h
    · exfalso; linarith
  exact eq_of_dot_eq_one hw hw' (by linarith)

/-- The lune axis is `±a`: unit vectors orthogonal to both normals are equal or antipodal. -/
theorem pole_pm (n₁ n₂ x y : Vec3) (h : ℝ) (hn₁ : dot n₁ n₁ = 1) (hn₂ : dot n₂ n₂ = 1)
    (h12 : dot n₁ n₂ = h) (hh : h ^ 2 < 1)
    (hx : dot x x = 1) (hy : dot y y = 1)
    (hx1 : dot n₁ x = 0) (hx2 : dot n₂ x = 0) (hy1 : dot n₁ y = 0) (hy2 : dot n₂ y = 0) :
    y = x ∨ y = -x := by
  have h21 : dot n₂ n₁ = h := by rw [dot_comm]; exact h12
  have hx1' : dot x n₁ = 0 := by rw [dot_comm]; exact hx1
  have hx2' : dot x n₂ = 0 := by rw [dot_comm]; exact hx2
  have hy1' : dot y n₁ = 0 := by rw [dot_comm]; exact hy1
  have hy2' : dot y n₂ = 0 := by rw [dot_comm]; exact hy2
  have I1 := det3_mul_det3 n₁ n₂ x y
  have I2 := det3_mul_det3 n₁ n₂ x x
  have I3 := det3_mul_det3 n₁ n₂ y y
  simp only [hn₁, hn₂, h12, h21, hx1, hx2, hy1, hy2, hx1', hx2', hy1', hy2', hx, hy] at I1 I2 I3
  obtain ⟨Dx, hDx⟩ : ∃ D, D = det3 n₁ n₂ x := ⟨_, rfl⟩
  obtain ⟨Dy, hDy⟩ : ∃ D, D = det3 n₁ n₂ y := ⟨_, rfl⟩
  rw [← hDx, ← hDy] at I1
  rw [← hDx] at I2
  rw [← hDy] at I3
  have e1 : Dx * Dy = (1 - h ^ 2) * dot x y := by linear_combination I1
  have e2 : Dx * Dx = 1 - h ^ 2 := by linear_combination I2
  have e3 : Dy * Dy = 1 - h ^ 2 := by linear_combination I3
  have hk : 0 < 1 - h ^ 2 := by linarith
  have hh2 : (Dx * Dy) * (Dx * Dy) = (Dx * Dx) * (Dy * Dy) := by ring
  rw [e1, e2, e3] at hh2
  have h2 : (1 - h ^ 2) ^ 2 * ((dot x y - 1) * (dot x y + 1)) = 0 := by
    linear_combination hh2
  have hk2 : (1 - h ^ 2) ^ 2 ≠ 0 := by positivity
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hk2) with h4 | h4
  · left; exact (eq_of_dot_eq_one hx hy (by linarith)).symm
  · right
    have hnx : dot (-x) (-x) = 1 := by rw [dot_neg_left', dot_comm, dot_neg_left']; linarith
    have : dot (-x) y = 1 := by rw [dot_neg_left']; linarith
    exact (eq_of_dot_eq_one hnx hy this).symm

/-- No two vertices of a 120° triangle (`⟨x,y⟩ = -1/3`) both lie on the lune axis. -/
lemma no_two_on_axis (n₁ n₂ x y : Vec3) (hn₁ : dot n₁ n₁ = 1) (hn₂ : dot n₂ n₂ = 1)
    (h12 : dot n₁ n₂ = 1 / 2) (hx : dot x x = 1) (hy : dot y y = 1) (hxy : dot x y = -1 / 3)
    (hx1 : dot n₁ x = 0) (hx2 : dot n₂ x = 0) (hy1 : dot n₁ y = 0) (hy2 : dot n₂ y = 0) :
    False := by
  rcases pole_pm n₁ n₂ x y (1 / 2) hn₁ hn₂ h12 (by norm_num) hx hy hx1 hx2 hy1 hy2 with h | h
  · rw [h] at hxy; linarith
  · rw [h, dot_comm, dot_neg_left'] at hxy; linarith

lemma eq_dot_of_ne (T : SphericalTriangle) {c : ℝ} (heq : T.IsEquilateralWithEdgeCos c)
    (m k : Fin 3) (hmk : m ≠ k) : dot (T.v m) (T.v k) = c := by
  obtain ⟨h01, h12, h20⟩ := heq
  fin_cases m <;> fin_cases k <;>
    first
      | exact absurd rfl hmk
      | exact h01 | exact h12 | exact h20
      | (rw [dot_comm]; exact h01) | (rw [dot_comm]; exact h12) | (rw [dot_comm]; exact h20)

lemma others (m : Fin 3) : ∃ j₁ j₂ : Fin 3, j₁ ≠ m ∧ j₂ ≠ m ∧ j₁ ≠ j₂ ∧
    ∀ k : Fin 3, k ≠ m → k = j₁ ∨ k = j₂ := by
  fin_cases m
  · exact ⟨1, 2, by decide, by decide, by decide, by intro k hk; fin_cases k <;> simp_all⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by intro k hk; fin_cases k <;> simp_all⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by intro k hk; fin_cases k <;> simp_all⟩

/-- Hypotheses: `T` is a 120° triangle with dual-cone normals `n₁, n₂` at 60°. -/
structure LuneTriangle (T : SphericalTriangle) (n₁ n₂ : Vec3) : Prop where
  heq : T.IsEquilateralWithEdgeCos (-1 / 3)
  hn₁ : dot n₁ n₁ = 1
  hn₂ : dot n₂ n₂ = 1
  h12 : dot n₁ n₂ = 1 / 2
  h₁ : ∀ k : Fin 3, 0 ≤ dot n₁ (T.v k)
  h₂ : ∀ k : Fin 3, 0 ≤ dot n₂ (T.v k)

lemma LuneTriangle.products {T : SphericalTriangle} {n₁ n₂ : Vec3} (L : LuneTriangle T n₁ n₂) :
    (∀ k, dot n₁ (T.v k) * dot n₂ (T.v k) = 0) ∧
    (∀ j k, j ≠ k → dot n₁ (T.v j) * dot n₁ (T.v k) = 0) ∧
    (∀ j k, j ≠ k → dot n₂ (T.v j) * dot n₂ (T.v k) = 0) := by
  obtain ⟨hpa, hpb, hdg⟩ := dual_cone_equality_step
    (det3 (T.v 0) (T.v 1) (T.v 2)) (-1 / 3)
    (dot n₁ (T.v 0)) (dot n₁ (T.v 1)) (dot n₁ (T.v 2))
    (dot n₂ (T.v 0)) (dot n₂ (T.v 1)) (dot n₂ (T.v 2)) (dot n₁ n₂)
    T.pos_oriented (by norm_num) (by norm_num)
    (L.h₁ 0) (L.h₁ 1) (L.h₁ 2) (L.h₂ 0) (L.h₂ 1) (L.h₂ 2)
    (equilateral_dual_cone_norm_identity T _ L.heq n₁ L.hn₁)
    (equilateral_dual_cone_norm_identity T _ L.heq n₂ L.hn₂)
    (equilateral_dual_cone_inner_identity T _ L.heq n₁ n₂)
    (by rw [L.h12]; norm_num)
  have a0 := L.h₁ 0; have a1 := L.h₁ 1; have a2 := L.h₁ 2
  have b0 := L.h₂ 0; have b1 := L.h₂ 1; have b2 := L.h₂ 2
  refine ⟨?_, ?_, ?_⟩
  · intro k
    match k with
    | 0 => nlinarith [mul_nonneg a0 b0, mul_nonneg a1 b1, mul_nonneg a2 b2]
    | 1 => nlinarith [mul_nonneg a0 b0, mul_nonneg a1 b1, mul_nonneg a2 b2]
    | 2 => nlinarith [mul_nonneg a0 b0, mul_nonneg a1 b1, mul_nonneg a2 b2]
  · intro j k hjk
    have q0 := mul_nonneg a0 a1; have q1 := mul_nonneg a1 a2; have q2 := mul_nonneg a2 a0
    match j, k with
    | 0, 0 => exact absurd rfl hjk
    | 1, 1 => exact absurd rfl hjk
    | 2, 2 => exact absurd rfl hjk
    | 0, 1 => linarith
    | 1, 2 => linarith
    | 2, 0 => linarith
    | 1, 0 => rw [mul_comm]; linarith
    | 2, 1 => rw [mul_comm]; linarith
    | 0, 2 => rw [mul_comm]; linarith
  · intro j k hjk
    have q0 := mul_nonneg b0 b1; have q1 := mul_nonneg b1 b2; have q2 := mul_nonneg b2 b0
    match j, k with
    | 0, 0 => exact absurd rfl hjk
    | 1, 1 => exact absurd rfl hjk
    | 2, 2 => exact absurd rfl hjk
    | 0, 1 => linarith
    | 1, 2 => linarith
    | 2, 0 => linarith
    | 1, 0 => rw [mul_comm]; linarith
    | 2, 1 => rw [mul_comm]; linarith
    | 0, 2 => rw [mul_comm]; linarith

/-- Every non-pole vertex lies on exactly one of the two lune great circles. -/
lemma LuneTriangle.vertex_type {T : SphericalTriangle} {n₁ n₂ : Vec3} (L : LuneTriangle T n₁ n₂)
    (m : Fin 3) (hm1 : dot n₁ (T.v m) = 0) (hm2 : dot n₂ (T.v m) = 0) (k : Fin 3) (hk : k ≠ m) :
    (dot n₁ (T.v k) = 0 ∧ 0 < dot n₂ (T.v k)) ∨ (dot n₂ (T.v k) = 0 ∧ 0 < dot n₁ (T.v k)) := by
  have hprod := L.products.1 k
  have nt : ¬ (dot n₁ (T.v k) = 0 ∧ dot n₂ (T.v k) = 0) := fun ⟨e1, e2⟩ =>
    no_two_on_axis n₁ n₂ (T.v m) (T.v k) L.hn₁ L.hn₂ L.h12 (T.unit_vertices m)
      (T.unit_vertices k) (eq_dot_of_ne T L.heq m k (Ne.symm hk)) hm1 hm2 e1 e2
  rcases mul_eq_zero.1 hprod with h | h
  · left; refine ⟨h, lt_of_le_of_ne (L.h₂ k) ?_⟩
    intro h'; exact nt ⟨h, h'.symm⟩
  · right; refine ⟨h, lt_of_le_of_ne (L.h₁ k) ?_⟩
    intro h'; exact nt ⟨h'.symm, h⟩

/-- **Uniqueness of the 120° triangle in a 120° lune with a given axis vertex.** -/
theorem lune_triangle_unique {T T' : SphericalTriangle} {n₁ n₂ : Vec3}
    (L : LuneTriangle T n₁ n₂) (L' : LuneTriangle T' n₁ n₂) (m m' : Fin 3)
    (hm1 : dot n₁ (T.v m) = 0) (hm2 : dot n₂ (T.v m) = 0) (hpole : T.v m = T'.v m') :
    ∀ k, ∃ k', T.v k = T'.v k' := by
  have hm1' : dot n₁ (T'.v m') = 0 := hpole ▸ hm1
  have hm2' : dot n₂ (T'.v m') = 0 := hpole ▸ hm2
  have hp := T.unit_vertices m
  have hpn1 : dot (T.v m) n₁ = 0 := by rw [dot_comm]; exact hm1
  have hpn2 : dot (T.v m) n₂ = 0 := by rw [dot_comm]; exact hm2
  obtain ⟨j₁, j₂, hj1, hj2, hj12, hcov⟩ := others m'
  intro k
  by_cases hk : k = m
  · exact ⟨m', hk ▸ hpole⟩
  have hs : dot (T.v m) (T.v k) = -1 / 3 := eq_dot_of_ne T L.heq m k (Ne.symm hk)
  have hs' : ∀ j, j ≠ m' → dot (T.v m) (T'.v j) = -1 / 3 := fun j hj => by
    rw [hpole]; exact eq_dot_of_ne T' L'.heq m' j (Ne.symm hj)
  have t1 := L'.vertex_type m' hm1' hm2' j₁ hj1
  have t2 := L'.vertex_type m' hm1' hm2' j₂ hj2
  have p1 := L'.products.2.1 j₁ j₂ hj12
  have p2 := L'.products.2.2 j₁ j₂ hj12
  rcases L.vertex_type m hm1 hm2 k hk with ⟨a, b⟩ | ⟨a, b⟩
  · -- k on circle n₁, positive on n₂: find same type in T'
    have key : ∃ j, j ≠ m' ∧ dot n₁ (T'.v j) = 0 ∧ 0 < dot n₂ (T'.v j) := by
      rcases t1 with h1 | h1
      · exact ⟨j₁, hj1, h1⟩
      rcases t2 with h2 | h2
      · exact ⟨j₂, hj2, h2⟩
      exfalso; have := mul_pos h1.2 h2.2; linarith
    obtain ⟨j, hj, c1, c2⟩ := key
    exact ⟨j, unit_vec_unique (T.v m) n₁ n₂ _ _ (-1 / 3) hp L.hn₁ hpn1 hm2
      (T.unit_vertices k) (T'.unit_vertices j) hs (hs' j hj) a c1 b c2⟩
  · have key : ∃ j, j ≠ m' ∧ dot n₂ (T'.v j) = 0 ∧ 0 < dot n₁ (T'.v j) := by
      rcases t1 with h1 | h1
      · rcases t2 with h2 | h2
        · exfalso; have := mul_pos h1.2 h2.2; linarith
        · exact ⟨j₂, hj2, h2⟩
      · exact ⟨j₁, hj1, h1⟩
    obtain ⟨j, hj, c1, c2⟩ := key
    exact ⟨j, unit_vec_unique (T.v m) n₂ n₁ _ _ (-1 / 3) hp L.hn₂ hpn2 hm1
      (T.unit_vertices k) (T'.unit_vertices j) hs (hs' j hj) a c1 b c2⟩

/-- Separating great circles of an optimal 3-packing: pairwise 120°, summing to zero. -/
structure Separators (P : ThreeTrianglePacking n3OptimalCosEdge) (u₀₁ u₁₂ u₂₀ : Vec3) : Prop where
  hu01 : dot u₀₁ u₀₁ = 1
  hu12 : dot u₁₂ u₁₂ = 1
  hu20 : dot u₂₀ u₂₀ = 1
  a0 : ∀ k, 0 ≤ dot u₀₁ ((P.triangles 0).v k)
  a1 : ∀ k, dot u₀₁ ((P.triangles 1).v k) ≤ 0
  b1 : ∀ k, 0 ≤ dot u₁₂ ((P.triangles 1).v k)
  b2 : ∀ k, dot u₁₂ ((P.triangles 2).v k) ≤ 0
  c2 : ∀ k, 0 ≤ dot u₂₀ ((P.triangles 2).v k)
  c0 : ∀ k, dot u₂₀ ((P.triangles 0).v k) ≤ 0

/-- Every optimal packing has separators (Hahn–Banach). -/
theorem exists_separators (P : ThreeTrianglePacking n3OptimalCosEdge) :
    ∃ u₀₁ u₁₂ u₂₀, Separators P u₀₁ u₁₂ u₂₀ := by
  obtain ⟨u01, h1, a0, a1⟩ := exists_separating_unit_normal (P.pairwise_disjoint 0 1 (by decide))
  obtain ⟨u12, h2, b1, b2⟩ := exists_separating_unit_normal (P.pairwise_disjoint 1 2 (by decide))
  obtain ⟨u20, h3, c2, c0⟩ := exists_separating_unit_normal (P.pairwise_disjoint 2 0 (by decide))
  exact ⟨u01, u12, u20, ⟨h1, h2, h3, a0, a1, b1, b2, c2, c0⟩⟩

lemma Separators.dots {P : ThreeTrianglePacking n3OptimalCosEdge} {u₀₁ u₁₂ u₂₀ : Vec3}
    (S : Separators P u₀₁ u₁₂ u₂₀) :
    dot u₀₁ u₁₂ = -1 / 2 ∧ dot u₁₂ u₂₀ = -1 / 2 ∧ dot u₂₀ u₀₁ = -1 / 2 := by
  have e0 : (P.triangles 0).IsEquilateralWithEdgeCos (-1 / 3) := P.equilateral 0
  have e1 : (P.triangles 1).IsEquilateralWithEdgeCos (-1 / 3) := P.equilateral 1
  have e2 : (P.triangles 2).IsEquilateralWithEdgeCos (-1 / 3) := P.equilateral 2
  have ng : ∀ (u : Vec3) (T : SphericalTriangle), (∀ k, dot u (T.v k) ≤ 0) →
      ∀ k, 0 ≤ dot (negVec u) (T.v k) := fun u T h k => by rw [dot_negVec_left]; linarith [h k]
  have nu : ∀ u : Vec3, dot u u = 1 → dot (negVec u) (negVec u) = 1 := fun u h => by
    rw [dot_negVec_self, h]
  have i0 := equilateral_dual_cone_inequality _ _ (by norm_num) (by norm_num) e0 u₀₁ (negVec u₂₀)
    S.hu01 (nu _ S.hu20) S.a0 (ng _ _ S.c0)
  have i1 := equilateral_dual_cone_inequality _ _ (by norm_num) (by norm_num) e1 u₁₂ (negVec u₀₁)
    S.hu12 (nu _ S.hu01) S.b1 (ng _ _ S.a1)
  have i2 := equilateral_dual_cone_inequality _ _ (by norm_num) (by norm_num) e2 u₂₀ (negVec u₁₂)
    S.hu20 (nu _ S.hu12) S.c2 (ng _ _ S.b2)
  rw [dot_negVec_right] at i0 i1 i2
  rw [dot_comm u₁₂ u₀₁] at i1
  rw [dot_comm u₀₁ u₂₀] at i0
  rw [dot_comm u₂₀ u₁₂] at i2
  have s := dot_sum3_self u₀₁ u₁₂ u₂₀
  have sn := dot_self_nonneg' (u₀₁ + u₁₂ + u₂₀)
  rw [S.hu01, S.hu12, S.hu20] at s
  refine ⟨by linarith, by linarith, by linarith⟩

lemma Separators.lune {P : ThreeTrianglePacking n3OptimalCosEdge} {u₀₁ u₁₂ u₂₀ : Vec3}
    (S : Separators P u₀₁ u₁₂ u₂₀) :
    LuneTriangle (P.triangles 0) u₀₁ (negVec u₂₀) ∧
    LuneTriangle (P.triangles 1) u₁₂ (negVec u₀₁) ∧
    LuneTriangle (P.triangles 2) u₂₀ (negVec u₁₂) := by
  obtain ⟨d01, d12, d20⟩ := S.dots
  have ng : ∀ (u : Vec3) (T : SphericalTriangle), (∀ k, dot u (T.v k) ≤ 0) →
      ∀ k, 0 ≤ dot (negVec u) (T.v k) := fun u T h k => by rw [dot_negVec_left]; linarith [h k]
  have nu : ∀ u : Vec3, dot u u = 1 → dot (negVec u) (negVec u) = 1 := fun u h => by
    rw [dot_negVec_self, h]
  refine ⟨⟨P.equilateral 0, S.hu01, nu _ S.hu20, ?_, S.a0, ng _ _ S.c0⟩,
    ⟨P.equilateral 1, S.hu12, nu _ S.hu01, ?_, S.b1, ng _ _ S.a1⟩,
    ⟨P.equilateral 2, S.hu20, nu _ S.hu12, ?_, S.c2, ng _ _ S.b2⟩⟩
  · rw [dot_negVec_right, dot_comm]; linarith
  · rw [dot_negVec_right, dot_comm]; linarith
  · rw [dot_negVec_right, dot_comm]; linarith

/-- **N = 3 rigidity**: two optimal packings with the same separating great circles and the
    same axis pole for each triangle have the same triangles (as vertex sets). -/
theorem n3_rigidity (P P' : ThreeTrianglePacking n3OptimalCosEdge) (u₀₁ u₁₂ u₂₀ : Vec3)
    (S : Separators P u₀₁ u₁₂ u₂₀) (S' : Separators P' u₀₁ u₁₂ u₂₀)
    (poles : ∀ i : Fin 3, ∃ m m' : Fin 3,
      (P.triangles i).v m = (P'.triangles i).v m' ∧
      dot u₀₁ ((P.triangles i).v m) = 0 ∧ dot u₁₂ ((P.triangles i).v m) = 0 ∧
      dot u₂₀ ((P.triangles i).v m) = 0) :
    ∀ i k, ∃ k', (P.triangles i).v k = (P'.triangles i).v k' := by
  obtain ⟨L0, L1, L2⟩ := S.lune
  obtain ⟨L0', L1', L2'⟩ := S'.lune
  intro i
  obtain ⟨m, m', hpm, z1, z2, z3⟩ := poles i
  fin_cases i
  · exact lune_triangle_unique L0 L0' m m' z1 (by rw [dot_negVec_left, z3]; norm_num) hpm
  · exact lune_triangle_unique L1 L1' m m' z2 (by rw [dot_negVec_left, z1]; norm_num) hpm
  · exact lune_triangle_unique L2 L2' m m' z3 (by rw [dot_negVec_left, z2]; norm_num) hpm

end

end SphereTriangles
