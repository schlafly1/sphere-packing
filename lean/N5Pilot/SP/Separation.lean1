/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Separation of interior-disjoint triangles and the centre-distance bound t ≥ 2r.

The open cones and `exists_separating_unit_normal` come from `SphereTriangles.SeparationBound`.
New here: `sumdot_sq_ge` (a unit normal with all three vertices of an equilateral (-1/8) triangle on one closed side
meets the vertex sum with `(n · Σv)² ≥ 27/28`) and `vsum_dot_le` (two interior-disjoint such triangles have
`Σv₁ · Σv₂ ≤ 9/28`, i.e. centre cosine `≤ 1/7 = cos 2r` with `r = arccos (2/√7)` the inradius).
-/
import N5Pilot.SP.N5Pinning
import SphereTriangles.SeparationBound

namespace SphereTriangles

open SphericalTriangle

noncomputable section

/-! ### New: the centre-distance bound -/

lemma gram_n (n a b c : Vec3) :
    det3 a b c ^ 2 * dot n n =
      dot n a ^ 2 * (dot b b * dot c c - dot b c ^ 2) + dot n b ^ 2 * (dot c c * dot a a - dot c a ^ 2)
      + dot n c ^ 2 * (dot a a * dot b b - dot a b ^ 2)
      + 2 * dot n a * dot n b * (dot b c * dot c a - dot a b * dot c c)
      + 2 * dot n b * dot n c * (dot c a * dot a b - dot b c * dot a a)
      + 2 * dot n c * dot n a * (dot a b * dot b c - dot c a * dot b b) := by
  unfold det3 dot cross
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

lemma det3_sq_dots (a b c : Vec3) :
    det3 a b c ^ 2 = dot a a * dot b b * dot c c + 2 * dot a b * dot b c * dot c a
      - dot a a * dot b c ^ 2 - dot b b * dot c a ^ 2 - dot c c * dot a b ^ 2 := by
  unfold det3 dot cross
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- the vertex sum -/
def vs (T : SphericalTriangle) : Vec3 := T.v 0 + T.v 1 + T.v 2

lemma dot_vs (n : Vec3) (T : SphericalTriangle) : dot n (vs T) = dot n (T.v 0) + dot n (T.v 1) + dot n (T.v 2) := by
  unfold vs; rw [dot_add_right', dot_add_right']

lemma vs_sq {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos (-1 / 8)) : dot (vs T) (vs T) = 9 / 4 := by
  obtain ⟨h01, h12, h20⟩ := hT
  have u0 := T.unit_vertices 0; have u1 := T.unit_vertices 1; have u2 := T.unit_vertices 2
  unfold vs dot at *
  simp only [Pi.add_apply] at *
  nlinarith [h01, h12, h20, u0, u1, u2]

/-- a unit normal with the three vertices on its closed positive side: `(n · Σv)² ≥ 27/28` -/
theorem sumdot_sq_ge {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos (-1 / 8)) {n : Vec3}
    (hn : dot n n = 1) (h : ∀ k : Fin 3, 0 ≤ dot n (T.v k)) :
    27 / 28 ≤ dot n (vs T) ^ 2 ∧ 0 ≤ dot n (vs T) := by
  obtain ⟨h01, h12, h20⟩ := hT
  have u0 := T.unit_vertices 0; have u1 := T.unit_vertices 1; have u2 := T.unit_vertices 2
  have hg := gram_n n (T.v 0) (T.v 1) (T.v 2)
  have hd := det3_sq_dots (T.v 0) (T.v 1) (T.v 2)
  rw [hd, hn, u0, u1, u2, h01, h12, h20] at hg
  rw [dot_vs]
  have b0 := h 0; have b1 := h 1; have b2 := h 2
  set x := dot n (T.v 0); set y := dot n (T.v 1); set z := dot n (T.v 2)
  constructor
  · nlinarith [mul_nonneg b0 b1, mul_nonneg b1 b2, mul_nonneg b2 b0]
  · linarith

lemma dot_neg_left (n x : Vec3) : dot ((-1 : ℝ) • n) x = - dot n x := by rw [dot_smul_left']; ring

/-- **Centre separation.** Two interior-disjoint equilateral (-1/8) triangles have vertex sums with
`Σv₁ · Σv₂ ≤ 9/28`, i.e. unit centres `c = (2/3) Σv` with `c₁ · c₂ ≤ 1/7`. -/
theorem vs_dot_le {T₁ T₂ : SphericalTriangle} (h1 : T₁.IsEquilateralWithEdgeCos (-1 / 8))
    (h2 : T₂.IsEquilateralWithEdgeCos (-1 / 8)) (hd : DisjointInteriors T₁ T₂) :
    dot (vs T₁) (vs T₂) ≤ 9 / 28 := by
  obtain ⟨u, hu, hp, hm⟩ := exists_separating_unit_normal hd
  obtain ⟨a2, a0⟩ := sumdot_sq_ge h1 hu hp
  have hu' : dot ((-1 : ℝ) • u) ((-1 : ℝ) • u) = 1 := by rw [dot_neg_left, dot_smul_right']; linarith
  obtain ⟨b2, b0⟩ := sumdot_sq_ge h2 hu' (fun k => by rw [dot_neg_left]; linarith [hm k])
  rw [dot_neg_left] at b2 b0
  have s1 := vs_sq h1; have s2 := vs_sq h2
  set a := dot u (vs T₁); set b := dot u (vs T₂)
  have key : 0 ≤ dot (vs T₁) (vs T₁) + dot (vs T₂) (vs T₂) - 2 * dot (vs T₁) (vs T₂)
      - 2 * (a - b) * (a - b) + (a - b) ^ 2 * dot u u := by
    have e : dot (vs T₁) (vs T₁) + dot (vs T₂) (vs T₂) - 2 * dot (vs T₁) (vs T₂)
        - 2 * (a - b) * (a - b) + (a - b) ^ 2 * dot u u =
        (vs T₁ 0 - vs T₂ 0 - (a - b) * u 0) ^ 2 + (vs T₁ 1 - vs T₂ 1 - (a - b) * u 1) ^ 2
          + (vs T₁ 2 - vs T₂ 2 - (a - b) * u 2) ^ 2 := by
      simp only [a, b]; unfold dot; ring
    rw [e]; positivity
  rw [s1, s2, hu] at key
  have hab : 27 / 28 ≤ a * (-b) := by nlinarith [mul_nonneg a0 b0]
  nlinarith

end

end SphereTriangles

#print axioms SphereTriangles.vs_dot_le
