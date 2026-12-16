/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
a1, packings and poses. tri(c) is the reference equilateral triangle with edge cosine c
(refVerts θ = tri (edgeCosOfAngle θ)). Every equilateral spherical triangle with edge cosine c
is Q·tri(c) for a rotation Q (no relabeling is needed, since vertices are positively oriented),
and then -1/2 < c < 1. Rotations and the mirror y ↦ -y (with reversed vertex order) carry
packings to packings.
-/
import N6.Exist.Rot

namespace N6.Global

open Real SphereTriangles Matrix

/-! ### The reference triangle for a general edge cosine -/

/-- Reference triangle with edge cosine c: centre e_z, vertex 0 at azimuth 0. -/
noncomputable def triC (c : ℝ) : Fin 3 → Vec3 :=
  let sr := Real.sqrt ((1 - c) * 2 / 3)
  let cr := Real.sqrt (1 - sr ^ 2)
  ![![sr, 0, cr], ![-sr / 2, Real.sqrt 3 / 2 * sr, cr], ![-sr / 2, -(Real.sqrt 3 / 2 * sr), cr]]

theorem refVerts_eq (θ : ℝ) : refVerts θ = triC (edgeCosOfAngle θ) := rfl

theorem triC_gram {c : ℝ} (h1 : -1 / 2 ≤ c) (h2 : c ≤ 1) (p q : Fin 3) :
    dot (triC c p) (triC c q) = if p = q then 1 else c := by
  have hs : Real.sqrt ((1 - c) * 2 / 3) ^ 2 = (1 - c) * 2 / 3 := Real.sq_sqrt (by linarith)
  have hk : Real.sqrt (1 - Real.sqrt ((1 - c) * 2 / 3) ^ 2) ^ 2 =
      1 - Real.sqrt ((1 - c) * 2 / 3) ^ 2 := Real.sq_sqrt (by rw [hs]; linarith)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [triC]
  generalize Real.sqrt ((1 - c) * 2 / 3) = s at hs hk ⊢
  generalize Real.sqrt (1 - s ^ 2) = k at hk ⊢
  generalize Real.sqrt 3 = t at h3 ⊢
  fin_cases p <;> fin_cases q <;> simp [dot] <;>
    first
    | linear_combination hk
    | linear_combination hk + s ^ 2 / 4 * h3
    | linear_combination hk - 3 / 2 * hs
    | linear_combination hk + s ^ 2 / 4 * h3 - 3 / 2 * hs
    | linear_combination hk - s ^ 2 / 4 * h3 - 3 / 2 * hs
    | linear_combination hk - s ^ 2 / 4 * h3

theorem triC_det {c : ℝ} (h1 : -1 / 2 < c) (h2 : c < 1) :
    0 < det3 (triC c 0) (triC c 1) (triC c 2) := by
  have hs0 : 0 < Real.sqrt ((1 - c) * 2 / 3) := Real.sqrt_pos.mpr (by linarith)
  have hs : Real.sqrt ((1 - c) * 2 / 3) ^ 2 = (1 - c) * 2 / 3 := Real.sq_sqrt (by linarith)
  have hk0 : 0 < Real.sqrt (1 - Real.sqrt ((1 - c) * 2 / 3) ^ 2) :=
    Real.sqrt_pos.mpr (by rw [hs]; linarith)
  have h30 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have e : det3 (triC c 0) (triC c 1) (triC c 2) = 3 * (Real.sqrt 3 / 2) *
      Real.sqrt (1 - Real.sqrt ((1 - c) * 2 / 3) ^ 2) * Real.sqrt ((1 - c) * 2 / 3) ^ 2 := by
    simp only [triC]
    generalize Real.sqrt ((1 - c) * 2 / 3) = s
    generalize Real.sqrt (1 - s ^ 2) = k
    generalize Real.sqrt 3 = t
    simp [det3, cross, dot]; ring
  rw [e]; positivity

/-! ### Gram identity and the range of c -/

theorem det3_sq (u v w : Vec3) : det3 u v w ^ 2 =
    dot u u * dot v v * dot w w + 2 * (dot u v * dot v w * dot w u) - dot u u * dot v w ^ 2 -
      dot v v * dot w u ^ 2 - dot w w * dot u v ^ 2 := by
  simp only [det3, dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem eq_bounds (T : SphericalTriangle) {c : ℝ} (hT : T.IsEquilateralWithEdgeCos c) :
    -1 / 2 < c ∧ c < 1 := by
  obtain ⟨h01, h12, h20⟩ := hT
  have u0 := T.unit_vertices 0; have u1 := T.unit_vertices 1; have u2 := T.unit_vertices 2
  have hD := T.pos_oriented
  have hsq := det3_sq (T.v 0) (T.v 1) (T.v 2)
  rw [u0, u1, u2, h01, h12, h20] at hsq
  have hpos : 0 < (1 - c) ^ 2 * (1 + 2 * c) := by
    have : 0 < det3 (T.v 0) (T.v 1) (T.v 2) ^ 2 := by positivity
    nlinarith
  have hle : c ≤ 1 := by
    have e : (T.v 0 0 - T.v 1 0) ^ 2 + (T.v 0 1 - T.v 1 1) ^ 2 + (T.v 0 2 - T.v 1 2) ^ 2 =
        dot (T.v 0) (T.v 0) - 2 * dot (T.v 0) (T.v 1) + dot (T.v 1) (T.v 1) := by
      simp only [dot]; ring
    have : 0 ≤ (T.v 0 0 - T.v 1 0) ^ 2 + (T.v 0 1 - T.v 1 1) ^ 2 + (T.v 0 2 - T.v 1 2) ^ 2 := by
      positivity
    linarith
  refine ⟨?_, lt_of_le_of_ne hle ?_⟩
  · by_contra h
    push_neg at h
    have : (1 - c) ^ 2 * (1 + 2 * c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    linarith
  · intro h; rw [h] at hpos; norm_num at hpos

/-! ### The pose theorem -/

/-- The matrix whose columns are the vectors v p. -/
def colM (v : Fin 3 → Vec3) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i p => v p i

theorem colM_gram (v : Fin 3 → Vec3) :
    (colM v)ᵀ * colM v = Matrix.of fun p q => dot (v p) (v q) := by
  ext p q; simp [colM, Matrix.mul_apply, Fin.sum_univ_three, dot]

theorem det_colM (v : Fin 3 → Vec3) : (colM v).det = det3 (v 0) (v 1) (v 2) := by
  simp [colM, Matrix.det_fin_three, det3, dot, cross]; ring

theorem gram_T (T : SphericalTriangle) {c : ℝ} (hT : T.IsEquilateralWithEdgeCos c) (p q : Fin 3) :
    dot (T.v p) (T.v q) = if p = q then 1 else c := by
  obtain ⟨h01, h12, h20⟩ := hT
  have sym : ∀ a b : Vec3, dot a b = dot b a := fun a b => by simp only [dot]; ring
  fin_cases p <;> fin_cases q <;> simp [T.unit_vertices, h01, h12, h20] <;>
    first | rwa [sym] | (rw [sym]; simp [h01, h12, h20])

/-- Every equilateral spherical triangle with edge cosine c is a rotation of tri(c). -/
theorem pose (T : SphericalTriangle) {c : ℝ} (hT : T.IsEquilateralWithEdgeCos c) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, IsRot Q ∧ ∀ p, T.v p = Q *ᵥ triC c p := by
  obtain ⟨hc1, hc2⟩ := eq_bounds T hT
  set W := colM (triC c)
  set V := colM T.v
  have hWd : 0 < W.det := by rw [det_colM]; exact triC_det hc1 hc2
  have hVd : 0 < V.det := by rw [det_colM]; exact T.pos_oriented
  have hu : IsUnit W.det := isUnit_iff_ne_zero.mpr hWd.ne'
  have hG : Vᵀ * V = Wᵀ * W := by
    rw [colM_gram, colM_gram]; ext p q
    simp only [Matrix.of_apply]
    rw [gram_T T hT, triC_gram hc1.le hc2.le]
  have h1 : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hQW : V * W⁻¹ * W = V := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  have hQt : (V * W⁻¹)ᵀ * (V * W⁻¹) = 1 := by
    calc (V * W⁻¹)ᵀ * (V * W⁻¹) = (W⁻¹)ᵀ * ((Vᵀ * V) * W⁻¹) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (W⁻¹)ᵀ * (Wᵀ * (W * W⁻¹)) := by rw [hG, Matrix.mul_assoc]
      _ = (W⁻¹)ᵀ * Wᵀ := by rw [h1, Matrix.mul_one]
      _ = (W * W⁻¹)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = 1 := by rw [h1, Matrix.transpose_one]
  have hdet : (V * W⁻¹).det * W.det = V.det := by rw [← Matrix.det_mul, hQW]
  have hd2 : (V * W⁻¹).det * (V * W⁻¹).det = 1 := by
    have := congrArg Matrix.det hQt
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have hdpos : 0 < (V * W⁻¹).det := by
    by_contra h; push_neg at h
    have : (V * W⁻¹).det * W.det ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hWd.le
    linarith
  refine ⟨V * W⁻¹, ⟨hQt, mul_eq_one_comm.mp hQt, by nlinarith⟩, fun p => ?_⟩
  have key : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, M *ᵥ triC c p = fun i => (M * W) i p := by
    intro M; funext i; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, W, colM]
  rw [key, hQW]; rfl

/-! ### Rotated and mirrored packings -/

theorem edgeNormal_eq (T : SphericalTriangle) (k : Fin 3) :
    T.edgeNormal k = cross (T.v (k + 1)) (T.v (k + 2)) := by
  fin_cases k <;> rfl

theorem isRot_transpose {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsRot Q) : IsRot Qᵀ :=
  ⟨by rw [Matrix.transpose_transpose]; exact hQ.2.1, by rw [Matrix.transpose_transpose]; exact hQ.1,
    by rw [Matrix.det_transpose]; exact hQ.2.2⟩

/-- The rotated triangle Q·T. -/
noncomputable def rotT (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : IsRot Q) (T : SphericalTriangle) :
    SphericalTriangle where
  v p := Q *ᵥ T.v p
  unit_vertices k := by rw [hQ.dot]; exact T.unit_vertices k
  pos_oriented := by rw [hQ.det3]; exact T.pos_oriented

theorem rotT_edgeNormal {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsRot Q) (T : SphericalTriangle)
    (k : Fin 3) : (rotT Q hQ T).edgeNormal k = Q *ᵥ T.edgeNormal k := by
  rw [edgeNormal_eq, edgeNormal_eq]; exact hQ.cross _ _

theorem rotT_mem {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsRot Q) (T : SphericalTriangle) {x : Vec3}
    (hx : x ∈ (rotT Q hQ T).openInterior) : Qᵀ *ᵥ x ∈ T.openInterior := by
  refine ⟨?_, fun k => ?_⟩
  · show dot _ _ = 1
    rw [(isRot_transpose hQ).dot]; exact hx.1
  · rw [dot_mulVec_transpose, ← rotT_edgeNormal hQ]; exact hx.2 k

/-- A rotation of a packing is a packing. -/
noncomputable def rotPacking {n : ℕ} {c : ℝ} (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : IsRot Q)
    (P : TrianglePacking n c) : TrianglePacking n c where
  triangles k := rotT Q hQ (P.triangles k)
  equilateral k := by
    obtain ⟨h1, h2, h3⟩ := P.equilateral k
    exact ⟨(hQ.dot _ _).trans h1, (hQ.dot _ _).trans h2, (hQ.dot _ _).trans h3⟩
  pairwise_disjoint i j hij := Set.disjoint_left.mpr fun _ hi hj =>
    Set.disjoint_left.mp (P.pairwise_disjoint i j hij) (rotT_mem hQ _ hi) (rotT_mem hQ _ hj)

/-- The mirror y ↦ -y. -/
def mir (x : Vec3) : Vec3 := ![x 0, -x 1, x 2]

theorem dot_mir (x y : Vec3) : dot (mir x) (mir y) = dot x y := by
  simp [mir, dot]

/-- The mirrored triangle, with vertices 1 and 2 swapped to keep the orientation. -/
noncomputable def mirT (T : SphericalTriangle) : SphericalTriangle where
  v := ![mir (T.v 0), mir (T.v 2), mir (T.v 1)]
  unit_vertices k := by
    fin_cases k <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dot_mir,
      T.unit_vertices] <;> simp [T.unit_vertices]
  pos_oriented := by
    have h := T.pos_oriented
    convert h using 1
    simp [det3, cross, dot, mir]; ring

theorem mirT_mem (T : SphericalTriangle) {x : Vec3} (hx : x ∈ (mirT T).openInterior) :
    mir x ∈ T.openInterior := by
  refine ⟨?_, fun k => ?_⟩
  · show dot _ _ = 1
    rw [dot_mir]; exact hx.1
  · have e0 : dot ((mirT T).edgeNormal 0) x = dot (T.edgeNormal 0) (mir x) := by
      simp [mirT, mir, dot, cross]; ring
    have e1 : dot ((mirT T).edgeNormal 1) x = dot (T.edgeNormal 2) (mir x) := by
      simp [mirT, mir, dot, cross]; ring
    have e2 : dot ((mirT T).edgeNormal 2) x = dot (T.edgeNormal 1) (mir x) := by
      simp [mirT, mir, dot, cross]; ring
    match k with
    | 0 => rw [← e0]; exact hx.2 0
    | 1 => rw [← e2]; exact hx.2 2
    | 2 => rw [← e1]; exact hx.2 1

/-- The mirror of a packing is a packing. -/
noncomputable def mirPacking {n : ℕ} {c : ℝ} (P : TrianglePacking n c) : TrianglePacking n c where
  triangles k := mirT (P.triangles k)
  equilateral k := by
    obtain ⟨h1, h2, h3⟩ := P.equilateral k
    have sym : ∀ a b : Vec3, dot a b = dot b a := fun a b => by simp only [dot]; ring
    refine ⟨?_, ?_, ?_⟩ <;> simp only [mirT, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, dot_mir]
    · rw [sym]; exact h3
    · rw [sym]; exact h2
    · rw [sym]; exact h1
  pairwise_disjoint i j hij := Set.disjoint_left.mpr fun _ hi hj =>
    Set.disjoint_left.mp (P.pairwise_disjoint i j hij) (mirT_mem _ hi) (mirT_mem _ hj)

/-- Poses of all triangles of a packing. -/
theorem packing_poses {n : ℕ} {c : ℝ} (P : TrianglePacking n c) (k : Fin n) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, IsRot Q ∧ ∀ p, (P.triangles k).v p = Q *ᵥ triC c p :=
  pose _ (P.equilateral k)

theorem packing_cos_bounds {n : ℕ} {c : ℝ} (P : TrianglePacking n c) (k : Fin n) :
    -1 / 2 < c ∧ c < 1 :=
  eq_bounds _ (P.equilateral k)

end N6.Global
