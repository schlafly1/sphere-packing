/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Shrinking a packing. If `c < c' < 1`, every packing of five equilateral triangles with edge cosine `c`
  yields one with edge cosine `c'` whose closed triangles lie in the open interiors of the original ones.

  Construction: for a triangle with vertices `v₀, v₁, v₂` (pairwise dot `c`, `u = 1 + 2c > 0`) and vertex
  sum `m`, put `wᵢ = r • (vᵢ + s • m)` with `s > 0` solving `1 + 2su + 3s²u = K := (1 - c)/(1 - c')` and
  `r = 1/√K`. Then the `wᵢ` are unit vectors with pairwise dot `1 - (1 - c)/K = c'`,
  `det(w) = r³(1 + 3s) det(v) > 0`, and the edge normals `Nₖ` of the new triangle satisfy
  `r²(1 + 3s) ⟨nₖ, x⟩ = ⟨Nₖ, x⟩ + s Σⱼ ⟨Nⱼ, x⟩`, so a unit vector in the closed new triangle is in the open
  old one (not all `⟨Nⱼ, x⟩` vanish, by Cramer's identity).

  Used by `N5Native.Optimal` (strict bound `c < -1/8 ⇒ no packing` from the uniqueness theorem at `-1/8`), and
  for `c' ∈ (-1/8, 1)` it shows packings exist for every edge cosine above the optimum.
-/
module

public import SphereTriangles.SeparationBound
public meta import SphereTriangles.SeparationBound


@[expose] public section

namespace SphereTriangles.N5Shrink

open SphericalTriangle

noncomputable section

lemma dot_comm' (x y : Vec3) : dot x y = dot y x := by unfold dot; ring

lemma det3_sq_gram (a b c : Vec3) :
    det3 a b c ^ 2 = dot a a * dot b b * dot c c + 2 * dot a b * dot b c * dot c a
      - dot a a * dot b c ^ 2 - dot b b * dot c a ^ 2 - dot c c * dot a b ^ 2 := by
  unfold det3 dot cross
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- `1 + 2c > 0` for a positively oriented equilateral triangle with edge cosine `c`. -/
lemma one_add_two_mul_pos {T : SphericalTriangle} {c : ℝ} (hT : T.IsEquilateralWithEdgeCos c) :
    0 < 1 + 2 * c := by
  obtain ⟨h01, h12, h20⟩ := hT
  have hd := det3_sq_gram (T.v 0) (T.v 1) (T.v 2)
  rw [T.unit_vertices 0, T.unit_vertices 1, T.unit_vertices 2, h01, h12, h20] at hd
  have hpos : 0 < det3 (T.v 0) (T.v 1) (T.v 2) ^ 2 := by have := T.pos_oriented; positivity
  have : 0 < (1 - c) ^ 2 * (1 + 2 * c) := by nlinarith
  by_contra h
  push Not at h
  nlinarith [sq_nonneg (1 - c)]

/-- `c < 1` for a positively oriented equilateral triangle with edge cosine `c`. -/
lemma edgeCos_lt_one {T : SphericalTriangle} {c : ℝ} (hT : T.IsEquilateralWithEdgeCos c) : c < 1 := by
  have hu := one_add_two_mul_pos hT
  obtain ⟨h01, h12, h20⟩ := hT
  have hd := det3_sq_gram (T.v 0) (T.v 1) (T.v 2)
  rw [T.unit_vertices 0, T.unit_vertices 1, T.unit_vertices 2, h01, h12, h20] at hd
  have hpos : 0 < det3 (T.v 0) (T.v 1) (T.v 2) ^ 2 := by have := T.pos_oriented; positivity
  have hne : c ≠ 1 := by rintro rfl; norm_num at hd; rw [hd] at hpos; norm_num at hpos
  have hle : c ≤ 1 := by
    have := T.unit_vertices 0; have := T.unit_vertices 1
    have hsq : 0 ≤ dot (T.v 0 - T.v 1) (T.v 0 - T.v 1) := by
      unfold dot; simp only [Pi.sub_apply]; nlinarith [sq_nonneg (T.v 0 0 - T.v 1 0),
        sq_nonneg (T.v 0 1 - T.v 1 1), sq_nonneg (T.v 0 2 - T.v 1 2)]
    have hexp : dot (T.v 0 - T.v 1) (T.v 0 - T.v 1) =
        dot (T.v 0) (T.v 0) - 2 * dot (T.v 0) (T.v 1) + dot (T.v 1) (T.v 1) := by
      unfold dot; simp only [Pi.sub_apply]; ring
    linarith
  exact lt_of_le_of_ne hle hne

/-- The shrunk vertices `r • (vₖ + s • (v₀ + v₁ + v₂))`. -/
def shrinkV (T : SphericalTriangle) (s r : ℝ) (k : Fin 3) : Vec3 :=
  r • (T.v k + s • (T.v 0 + T.v 1 + T.v 2))

lemma dot_shrinkV (T : SphericalTriangle) (s r : ℝ) (i j : Fin 3) :
    dot (shrinkV T s r i) (shrinkV T s r j) =
      r ^ 2 * (dot (T.v i) (T.v j)
        + s * (dot (T.v i) (T.v 0) + dot (T.v i) (T.v 1) + dot (T.v i) (T.v 2)
          + dot (T.v j) (T.v 0) + dot (T.v j) (T.v 1) + dot (T.v j) (T.v 2))
        + s ^ 2 * (dot (T.v 0) (T.v 0) + dot (T.v 1) (T.v 1) + dot (T.v 2) (T.v 2)
          + 2 * (dot (T.v 0) (T.v 1) + dot (T.v 1) (T.v 2) + dot (T.v 2) (T.v 0)))) := by
  unfold shrinkV dot
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- All nine vertex dots of an equilateral triangle. -/
lemma dot_v {T : SphericalTriangle} {c : ℝ} (hT : T.IsEquilateralWithEdgeCos c) (i j : Fin 3) :
    dot (T.v i) (T.v j) = if i = j then 1 else c := by
  obtain ⟨h01, h12, h20⟩ := hT
  have h10 : dot (T.v 1) (T.v 0) = c := by rw [dot_comm']; exact h01
  have h21 : dot (T.v 2) (T.v 1) = c := by rw [dot_comm']; exact h12
  have h02 : dot (T.v 0) (T.v 2) = c := by rw [dot_comm']; exact h20
  fin_cases i <;> fin_cases j <;> simp [T.unit_vertices, h01, h12, h20, h10, h21, h02]

lemma dot_shrinkV_eq {T : SphericalTriangle} {c : ℝ} (hT : T.IsEquilateralWithEdgeCos c) (s r : ℝ)
    (i j : Fin 3) :
    dot (shrinkV T s r i) (shrinkV T s r j) =
      r ^ 2 * ((if i = j then 1 else c) + 2 * s * (1 + 2 * c) + 3 * s ^ 2 * (1 + 2 * c)) := by
  rw [dot_shrinkV]
  simp only [dot_v hT]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Fin.reduceEq, ↓reduceIte] <;> ring

lemma det3_shrinkV (T : SphericalTriangle) (s r : ℝ) :
    det3 (shrinkV T s r 0) (shrinkV T s r 1) (shrinkV T s r 2) =
      r ^ 3 * (1 + 3 * s) * det3 (T.v 0) (T.v 1) (T.v 2) := by
  unfold shrinkV det3 dot cross
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- The edge-normal identity `r²(1 + 3s) ⟨nₖ, x⟩ = ⟨Nₖ, x⟩ + s Σⱼ ⟨Nⱼ, x⟩` (a polynomial identity). -/
lemma edgeNormal_identity (T : SphericalTriangle) (s r : ℝ) (x : Vec3) (k : Fin 3)
    (N : Fin 3 → Vec3) (hN0 : N 0 = cross (shrinkV T s r 1) (shrinkV T s r 2))
    (hN1 : N 1 = cross (shrinkV T s r 2) (shrinkV T s r 0))
    (hN2 : N 2 = cross (shrinkV T s r 0) (shrinkV T s r 1)) :
    r ^ 2 * (1 + 3 * s) * dot (T.edgeNormal k) x =
      dot (N k) x + s * (dot (N 0) x + dot (N 1) x + dot (N 2) x) := by
  fin_cases k <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, edgeNormal_zero, edgeNormal_one, edgeNormal_two,
      hN0, hN1, hN2]
    unfold shrinkV dot cross
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring

/-- The shrunk triangle, for `s > 0`, `r > 0`. -/
def shrinkTri (T : SphericalTriangle) {c : ℝ} (hT : T.IsEquilateralWithEdgeCos c) (s r : ℝ)
    (hs : 0 < s) (hr : 0 < r)
    (hunit : r ^ 2 * (1 + 2 * s * (1 + 2 * c) + 3 * s ^ 2 * (1 + 2 * c)) = 1) : SphericalTriangle where
  v := shrinkV T s r
  unit_vertices k := by rw [dot_shrinkV_eq hT]; simpa using hunit
  pos_oriented := by
    rw [det3_shrinkV]
    have := T.pos_oriented
    have : 0 < 1 + 3 * s := by linarith
    positivity

lemma dot_eq_zero_iff (x : Vec3) (h : dot x x = 0) : x = 0 := by
  unfold dot at h
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  funext i; fin_cases i <;> simp [h0, h1, h2]

/-- The closed shrunk triangle lies in the open original one. -/
lemma closedRegion_shrinkTri_subset (T : SphericalTriangle) {c : ℝ} (hT : T.IsEquilateralWithEdgeCos c)
    (s r : ℝ) (hs : 0 < s) (hr : 0 < r) (hunit) :
    (shrinkTri T hT s r hs hr hunit).closedRegion ⊆ T.openInterior := by
  intro x hx
  obtain ⟨hxu, hxN⟩ := hx
  refine ⟨hxu, fun k => ?_⟩
  set Q := shrinkTri T hT s r hs hr hunit
  have hid := edgeNormal_identity T s r x k Q.edgeNormal rfl rfl rfl
  have hN : ∀ j, 0 ≤ dot (Q.edgeNormal j) x := fun j => hxN j
  -- not all three vanish
  have hsum : 0 < dot (Q.edgeNormal 0) x + dot (Q.edgeNormal 1) x + dot (Q.edgeNormal 2) x := by
    by_contra hle
    push Not at hle
    have e0 : dot (Q.edgeNormal 0) x = 0 := by linarith [hN 0, hN 1, hN 2]
    have e1 : dot (Q.edgeNormal 1) x = 0 := by linarith [hN 0, hN 1, hN 2]
    have e2 : dot (Q.edgeNormal 2) x = 0 := by linarith [hN 0, hN 1, hN 2]
    have hc := cramer3_identity (Q.v 0) (Q.v 1) (Q.v 2) x x
    simp only [edgeNormal_zero, edgeNormal_one, edgeNormal_two] at e0 e1 e2
    rw [e0, e1, e2, hxu] at hc
    have := Q.pos_oriented
    linarith
  have hk : dot (Q.edgeNormal k) x + s * (dot (Q.edgeNormal 0) x + dot (Q.edgeNormal 1) x
      + dot (Q.edgeNormal 2) x) > 0 := by
    have := hN k; have := mul_pos hs hsum; linarith
  have hpos : 0 < r ^ 2 * (1 + 3 * s) := by positivity
  have := hid.trans_gt hk
  exact pos_of_mul_pos_right (by linarith) hpos.le

/-- Existence of the shrink parameters: `s > 0`, `r > 0` with `r²(1 + 2su + 3s²u) = 1` and
`r²(c + 2su + 3s²u) = c'` (`u = 1 + 2c`). -/
lemma exists_params {c c' : ℝ} (hu : 0 < 1 + 2 * c) (hcc : c < c') (hc' : c' < 1) :
    ∃ s r : ℝ, 0 < s ∧ 0 < r ∧
      r ^ 2 * (1 + 2 * s * (1 + 2 * c) + 3 * s ^ 2 * (1 + 2 * c)) = 1 ∧
      r ^ 2 * (c + 2 * s * (1 + 2 * c) + 3 * s ^ 2 * (1 + 2 * c)) = c' := by
  set u := 1 + 2 * c with hu_def
  set K := (1 - c) / (1 - c') with hK
  have h1c' : 0 < 1 - c' := by linarith
  have hKc : K * (1 - c') = 1 - c := by rw [hK]; field_simp
  have hK1 : 1 < K := by
    rw [hK, lt_div_iff₀ h1c']; linarith
  set t := Real.sqrt (u ^ 2 + 3 * u * (K - 1)) with ht
  have harg : 0 ≤ u ^ 2 + 3 * u * (K - 1) := by nlinarith
  have ht2 : t ^ 2 = u ^ 2 + 3 * u * (K - 1) := Real.sq_sqrt harg
  have htu : u < t := by
    rw [ht]; apply Real.lt_sqrt_of_sq_lt; nlinarith
  refine ⟨(t - u) / (3 * u), (Real.sqrt K)⁻¹, by apply div_pos <;> linarith,
    by have := Real.sqrt_pos.2 (by linarith : (0:ℝ) < K); positivity, ?_, ?_⟩
  all_goals
    have hr2 : ((Real.sqrt K)⁻¹) ^ 2 = 1 / K := by
      rw [inv_pow, Real.sq_sqrt (by linarith)]; ring
    have hD : 1 + 2 * ((t - u) / (3 * u)) * u + 3 * ((t - u) / (3 * u)) ^ 2 * u = K := by
      field_simp
      nlinarith [ht2]
    rw [hr2]
  · rw [hD]; field_simp
  · have : c + 2 * ((t - u) / (3 * u)) * u + 3 * ((t - u) / (3 * u)) ^ 2 * u = K - (1 - c) := by linarith
    rw [this]; field_simp; linarith

/-- **Shrinking.** For `c < c' < 1`, every packing with edge cosine `c` gives a packing with edge cosine `c'`
whose closed triangles lie in the open interiors of the original triangles. -/
theorem exists_shrink {c c' : ℝ} (hcc : c < c') (hc' : c' < 1) (P : FiveTrianglePacking c) :
    ∃ Q : FiveTrianglePacking c', ∀ i, (Q.triangles i).closedRegion ⊆ (P.triangles i).openInterior := by
  have hu := one_add_two_mul_pos (P.equilateral 0)
  obtain ⟨s, r, hs, hr, hunit, hc'eq⟩ := exists_params hu hcc hc'
  let Qt : Fin 5 → SphericalTriangle := fun i => shrinkTri (P.triangles i) (P.equilateral i) s r hs hr hunit
  have hsub : ∀ i, (Qt i).closedRegion ⊆ (P.triangles i).openInterior := fun i =>
    closedRegion_shrinkTri_subset _ _ s r hs hr hunit
  have hint : ∀ i, (Qt i).openInterior ⊆ (Qt i).closedRegion := fun i x hx =>
    ⟨hx.1, fun k => le_of_lt (hx.2 k)⟩
  refine ⟨⟨Qt, fun i => ?_, fun i j hij => ?_⟩, hsub⟩
  · have e : ∀ a b : Fin 3, a ≠ b → dot ((Qt i).v a) ((Qt i).v b) = c' := by
      intro a b hab
      show dot (shrinkV _ s r a) (shrinkV _ s r b) = c'
      rw [dot_shrinkV_eq (P.equilateral i)]; simp only [hab, ↓reduceIte]; exact hc'eq
    exact ⟨e 0 1 (by decide), e 1 2 (by decide), e 2 0 (by decide)⟩
  · have hd := P.pairwise_disjoint i j hij
    rw [DisjointInteriors, Set.disjoint_left] at hd ⊢
    intro x hxi hxj
    exact hd (hsub i (hint i hxi)) (hsub j (hint j hxj))

/-- Every packing has edge cosine `c < 1` (`c ≤ 1` by Cauchy–Schwarz, `c ≠ 1` since `det > 0`). -/
theorem packing_edgeCos_lt_one {c : ℝ} (P : FiveTrianglePacking c) : c < 1 :=
  edgeCos_lt_one (P.equilateral 0)

/-- Monotonicity: if a packing exists at edge cosine `c`, one exists at every `c' ∈ (c, 1)`. -/
theorem nonempty_of_lt {c c' : ℝ} (hcc : c < c') (hc' : c' < 1) (h : Nonempty (FiveTrianglePacking c)) :
    Nonempty (FiveTrianglePacking c') :=
  let ⟨P⟩ := h; let ⟨Q, _⟩ := exists_shrink hcc hc' P; ⟨Q⟩

end

end SphereTriangles.N5Shrink
