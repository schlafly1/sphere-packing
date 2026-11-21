/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Classification of optimal eight-triangle packings.

Every `EightTrianglePacking 0` is a twisted octahedron: after an orthogonal map of `ℝ³`,
its vertex sets are the four upper coordinate octants together with the four lower coordinate
octants rotated about the `z`-axis by an angle with cosine `c` and sine `s`. A multiple of
`90°` (`c = 0` or `s = 0`) is the regular octahedron, and that is exactly the corner-to-corner
case.
-/
module

public import SphereTriangles.N8Cover
public meta import SphereTriangles.N8Cover


@[expose] public section

namespace SphereTriangles

open SphericalTriangle

noncomputable section

namespace N8

/-! ### Vector algebra -/

def basisVec : Fin 3 → Vec3
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]

lemma basisVec_dot (i j : Fin 3) :
    dot (basisVec i) (basisVec j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [basisVec, dot, Matrix.vecHead, Matrix.vecTail]

lemma basisVec_expand (x : Vec3) :
    x = fun i => x 0 * basisVec 0 i + x 1 * basisVec 1 i + x 2 * basisVec 2 i := by
  funext i; fin_cases i <;> simp [basisVec, Matrix.vecHead, Matrix.vecTail]

def frameMatrix (q0 q1 q2 : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i with
    | 0 => q0 j
    | 1 => q1 j
    | 2 => q2 j

lemma frame_row (q0 q1 q2 : Vec3) :
    (frameMatrix q0 q1 q2 0 = q0) ∧ (frameMatrix q0 q1 q2 1 = q1) ∧
      (frameMatrix q0 q1 q2 2 = q2) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    simp [frameMatrix, Matrix.of_apply]

lemma onb_sum_coords (q0 q1 q2 : Vec3)
    (h00 : dot q0 q0 = 1) (h11 : dot q1 q1 = 1) (h22 : dot q2 q2 = 1)
    (h01 : dot q0 q1 = 0) (h02 : dot q0 q2 = 0) (h12 : dot q1 q2 = 0)
    (a b : Fin 3) :
    q0 a * q0 b + q1 a * q1 b + q2 a * q2 b = if a = b then 1 else 0 := by
  let Q := frameMatrix q0 q1 q2
  have hQT : Q * Q.transpose = 1 := by
    unfold dot at h00 h11 h22 h01 h02 h12
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, frameMatrix, Matrix.mul_apply, Matrix.transpose, Fin.sum_univ_three,
        Matrix.one_apply, Matrix.of_apply] <;> linarith
  have hTQ : Q.transpose * Q = 1 := mul_eq_one_comm.mp hQT
  have h := congr_fun (congr_fun hTQ a) b
  simpa [Q, frameMatrix, Matrix.mul_apply, Matrix.transpose, Fin.sum_univ_three, Matrix.one_apply,
    Matrix.of_apply] using h

lemma expand_onb (q0 q1 q2 x : Vec3)
    (h00 : dot q0 q0 = 1) (h11 : dot q1 q1 = 1) (h22 : dot q2 q2 = 1)
    (h01 : dot q0 q1 = 0) (h02 : dot q0 q2 = 0) (h12 : dot q1 q2 = 0) :
    ∀ j, x j = dot q0 x * q0 j + dot q1 x * q1 j + dot q2 x * q2 j := by
  intro j
  have hsum := onb_sum_coords q0 q1 q2 h00 h11 h22 h01 h02 h12
  have hform : dot q0 x * q0 j + dot q1 x * q1 j + dot q2 x * q2 j =
      x 0 * (q0 0 * q0 j + q1 0 * q1 j + q2 0 * q2 j) +
      x 1 * (q0 1 * q0 j + q1 1 * q1 j + q2 1 * q2 j) +
      x 2 * (q0 2 * q0 j + q1 2 * q1 j + q2 2 * q2 j) := by
    unfold dot; ring
  rw [hform, hsum 0 j, hsum 1 j, hsum 2 j]
  rcases j with ⟨v, hv⟩
  interval_cases v
  · have e : (⟨0, hv⟩ : Fin 3) = 0 := Fin.ext (by simp)
    simp [e]
  · have e : (⟨1, hv⟩ : Fin 3) = 1 := Fin.ext (by simp)
    simp [e, show (0 : Fin 3) ≠ 1 from by decide, show (2 : Fin 3) ≠ 1 from by decide]
  · have e : (⟨2, hv⟩ : Fin 3) = 2 := Fin.ext (by simp)
    simp [e, show (0 : Fin 3) ≠ 2 from by decide, show (1 : Fin 3) ≠ 2 from by decide]

lemma parseval_onb (q0 q1 q2 x y : Vec3)
    (h00 : dot q0 q0 = 1) (h11 : dot q1 q1 = 1) (h22 : dot q2 q2 = 1)
    (h01 : dot q0 q1 = 0) (h02 : dot q0 q2 = 0) (h12 : dot q1 q2 = 0) :
    dot q0 x * dot q0 y + dot q1 x * dot q1 y + dot q2 x * dot q2 y = dot x y := by
  have hx := expand_onb q0 q1 q2 x h00 h11 h22 h01 h02 h12
  calc dot q0 x * dot q0 y + dot q1 x * dot q1 y + dot q2 x * dot q2 y
      = dot q0 x * (q0 0 * y 0 + q0 1 * y 1 + q0 2 * y 2)
        + dot q1 x * (q1 0 * y 0 + q1 1 * y 1 + q1 2 * y 2)
        + dot q2 x * (q2 0 * y 0 + q2 1 * y 1 + q2 2 * y 2) := by simp only [dot]
    _ = (dot q0 x * q0 0 + dot q1 x * q1 0 + dot q2 x * q2 0) * y 0
        + (dot q0 x * q0 1 + dot q1 x * q1 1 + dot q2 x * q2 1) * y 1
        + (dot q0 x * q0 2 + dot q1 x * q1 2 + dot q2 x * q2 2) * y 2 := by ring
    _ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by rw [← hx 0, ← hx 1, ← hx 2]
    _ = dot x y := by simp [dot]

lemma dot_sub_self (a b : Vec3) :
    dot (a - b) (a - b) = dot a a + dot b b - 2 * dot a b := by
  unfold dot; simp [Pi.sub_apply]; ring

lemma eq_of_sub_norm_zero {a b : Vec3} (h : dot (a - b) (a - b) = 0) : a = b := by
  have hsq : (a 0 - b 0) * (a 0 - b 0) + (a 1 - b 1) * (a 1 - b 1) +
      (a 2 - b 2) * (a 2 - b 2) = 0 := by
    simpa [dot, Pi.sub_apply] using h
  have z0 : a 0 = b 0 := by nlinarith [sq_nonneg (a 1 - b 1), sq_nonneg (a 2 - b 2)]
  have z1 : a 1 = b 1 := by nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 2 - b 2)]
  have z2 : a 2 = b 2 := by nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)]
  ext i
  rcases i with ⟨v, hv⟩
  interval_cases v
  · exact z0
  · exact z1
  · exact z2

lemma cross_norm_sq (a b : Vec3) :
    dot (cross a b) (cross a b) = dot a a * dot b b - dot a b ^ 2 := by
  unfold dot cross
  simp [Matrix.vecHead, Matrix.vecTail]
  ring

lemma det3_cycle (a b c : Vec3) : det3 a b c = det3 b c a := by
  unfold det3 dot cross
  simp [Matrix.vecHead, Matrix.vecTail]
  ring

lemma det3_swap01 (a b c : Vec3) : det3 b a c = -det3 a b c := by
  unfold det3 dot cross
  simp [Matrix.vecHead, Matrix.vecTail]
  ring

lemma dot_cross_third (a b c : Vec3) : dot (cross a b) c = det3 a b c := rfl

lemma cross_cross_eq (a b c : Vec3) :
    cross a (cross b c) = fun i => dot a c * b i - dot a b * c i := by
  funext i; fin_cases i <;>
    simp [cross, dot, Matrix.vecHead, Matrix.vecTail] <;> ring

lemma J_sq {w y : Vec3} (hw : dot w w = 1) (hy : dot w y = 0) :
    cross w (cross w y) = -y := by
  funext i
  have h := congr_fun (cross_cross_eq w w y) i
  simp only [hw, hy, Pi.neg_apply] at h ⊢
  linarith

lemma J_orth (w y : Vec3) : dot w (cross w y) = 0 := by
  unfold dot cross; simp [Matrix.vecHead, Matrix.vecTail]; ring

lemma J_norm {w y : Vec3} (hw : dot w w = 1) (hy : dot w y = 0) :
    dot (cross w y) (cross w y) = dot y y := by
  rw [cross_norm_sq, hw, hy]; ring

lemma J_perp_start {w y : Vec3} : dot y (cross w y) = 0 := by
  unfold dot cross; simp [Matrix.vecHead, Matrix.vecTail]; ring

/-! ### Octant shape at edge cosine 0 -/

lemma orth_off {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    {i j : Fin 3} (hij : i ≠ j) : dot (T.v i) (T.v j) = 0 := by
  obtain ⟨h01, h12, h20⟩ := hT
  have h10 : dot (T.v 1) (T.v 0) = 0 := by rw [dot_comm]; exact h01
  have h21 : dot (T.v 2) (T.v 1) = 0 := by rw [dot_comm]; exact h12
  have h02 : dot (T.v 0) (T.v 2) = 0 := by rw [dot_comm]; exact h20
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption

lemma octant_det_eq_one {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0) :
    det3 (T.v 0) (T.v 1) (T.v 2) = 1 := by
  obtain ⟨h01, h12, h20⟩ := hT
  have h02 : dot (T.v 0) (T.v 2) = 0 := by rw [dot_comm]; exact h20
  have hg := det3_sq_gram (T.v 0) (T.v 1) (T.v 2)
  rw [T.unit_vertices 0, T.unit_vertices 1, T.unit_vertices 2, h01, h12, h02] at hg
  have hD := T.pos_oriented
  have hsq : det3 (T.v 0) (T.v 1) (T.v 2) ^ 2 = 1 := by linarith
  have hf : (det3 (T.v 0) (T.v 1) (T.v 2) - 1) *
      (det3 (T.v 0) (T.v 1) (T.v 2) + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.1 hf with h | h
  · linarith
  · linarith

lemma edgeNormal_eq_vertex {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (k : Fin 3) : T.edgeNormal k = T.v k := by
  have hD := octant_det_eq_one hT
  fin_cases k
  · have hn : dot (cross (T.v 1) (T.v 2)) (cross (T.v 1) (T.v 2)) = 1 := by
      rw [cross_norm_sq, T.unit_vertices 1, T.unit_vertices 2, orth_off hT (by decide : (1 : Fin 3) ≠ 2)]
      ring
    have hd : dot (cross (T.v 1) (T.v 2)) (T.v 0) = 1 := by
      rw [dot_cross_third, det3_cycle, det3_cycle]; exact hD
    have hs : dot (cross (T.v 1) (T.v 2) - T.v 0) (cross (T.v 1) (T.v 2) - T.v 0) = 0 := by
      rw [dot_sub_self, hn, T.unit_vertices 0, hd]; ring
    simpa [edgeNormal_zero] using eq_of_sub_norm_zero hs
  · have hn : dot (cross (T.v 2) (T.v 0)) (cross (T.v 2) (T.v 0)) = 1 := by
      rw [cross_norm_sq, T.unit_vertices 2, T.unit_vertices 0, orth_off hT (by decide : (2 : Fin 3) ≠ 0)]
      ring
    have hd : dot (cross (T.v 2) (T.v 0)) (T.v 1) = 1 := by
      simpa [dot_cross_third, det3_cycle] using hD
    have hs : dot (cross (T.v 2) (T.v 0) - T.v 1) (cross (T.v 2) (T.v 0) - T.v 1) = 0 := by
      rw [dot_sub_self, hn, T.unit_vertices 1, hd]; ring
    simpa [edgeNormal_one] using eq_of_sub_norm_zero hs
  · have hn : dot (cross (T.v 0) (T.v 1)) (cross (T.v 0) (T.v 1)) = 1 := by
      rw [cross_norm_sq, T.unit_vertices 0, T.unit_vertices 1, orth_off hT (by decide : (0 : Fin 3) ≠ 1)]
      ring
    have hd : dot (cross (T.v 0) (T.v 1)) (T.v 2) = 1 := by
      simpa [dot_cross_third] using hD
    have hs : dot (cross (T.v 0) (T.v 1) - T.v 2) (cross (T.v 0) (T.v 1) - T.v 2) = 0 := by
      rw [dot_sub_self, hn, T.unit_vertices 2, hd]; ring
    simpa [edgeNormal_two] using eq_of_sub_norm_zero hs

def closedCone (T : SphericalTriangle) : Set Vec3 :=
  {x | ∀ k, 0 ≤ dot (T.edgeNormal k) x}

lemma mem_closedCone_iff {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0) (x : Vec3) :
    x ∈ closedCone T ↔ ∀ k, 0 ≤ dot (T.v k) x := by
  constructor
  · intro hx k; simpa [closedCone, edgeNormal_eq_vertex hT k] using hx k
  · intro hx k; simpa [closedCone, edgeNormal_eq_vertex hT k] using hx k

lemma mem_openCone_iff {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0) (x : Vec3) :
    x ∈ openCone T ↔ ∀ k, 0 < dot (T.v k) x := by
  constructor
  · intro hx k; simpa [openCone, edgeNormal_eq_vertex hT k] using hx k
  · intro hx k; simpa [openCone, edgeNormal_eq_vertex hT k] using hx k

lemma closedCone_cover (P : EightTrianglePacking 0) (x : Vec3) :
    ∃ i, x ∈ closedCone (P.triangles i) := by
  obtain ⟨i, hi⟩ := n8_cover P x
  exact ⟨i, by simpa [closedCone] using hi⟩

lemma openCone_of_packing_disjoint (P : EightTrianglePacking 0) {i j : Fin 8} (hij : i ≠ j) :
    Disjoint (openCone (P.triangles i)) (openCone (P.triangles j)) :=
  openCone_disjoint (P.pairwise_disjoint i j hij)

/-- Coordinates of a vector in an octant frame. -/
lemma coords_recompose {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0) (x : Vec3) :
    x = fun j => dot (T.v 0) x * (T.v 0) j + dot (T.v 1) x * (T.v 1) j +
      dot (T.v 2) x * (T.v 2) j := by
  funext j
  exact expand_onb (T.v 0) (T.v 1) (T.v 2) x (T.unit_vertices 0) (T.unit_vertices 1)
    (T.unit_vertices 2) (by simpa using (hT).1) (by rw [dot_comm]; simpa using (hT).2.2)
    (by simpa using (hT).2.1) j

lemma norm_from_coords {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0) (x : Vec3) :
    dot x x = dot (T.v 0) x ^ 2 + dot (T.v 1) x ^ 2 + dot (T.v 2) x ^ 2 := by
  have h := parseval_onb (T.v 0) (T.v 1) (T.v 2) x x (T.unit_vertices 0) (T.unit_vertices 1)
    (T.unit_vertices 2) (by simpa using hT.1) (by rw [dot_comm]; simpa using hT.2.2)
    (by simpa using hT.2.1)
  simpa [sq] using h.symm

lemma fin3_succ_ne (k : Fin 3) : k + 1 ≠ k := by
  fin_cases k <;> decide

/-- A vertex of one octant of a packing does not lie in the open octant of any triangle. -/
lemma vertex_not_mem_openCone (P : EightTrianglePacking 0) (i j : Fin 8) (k : Fin 3) :
    (P.triangles i).v k ∉ openCone (P.triangles j) := by
  intro hj
  by_cases hij : i = j
  · subst hij
    rw [mem_openCone_iff (P.equilateral i)] at hj
    have hpos := hj (k + 1)
    have hzero := orth_off (P.equilateral i) (fin3_succ_ne k)
    linarith
  · -- step from the vertex into the open cone of i; for small ε it stays in the open cone of j
    let Ti := P.triangles i
    let Tj := P.triangles j
    have hTi := P.equilateral i
    have hTj := P.equilateral j
    rw [mem_openCone_iff hTj] at hj
    let s : Vec3 := fun t => Ti.v 0 t + Ti.v 1 t + Ti.v 2 t
    let δ : ℝ := min (dot (Tj.v 0) (Ti.v k))
      (min (dot (Tj.v 1) (Ti.v k)) (dot (Tj.v 2) (Ti.v k)))
    have hδ : 0 < δ := lt_min (hj 0) (lt_min (hj 1) (hj 2))
    let B : ℝ := |dot (Tj.v 0) s| + |dot (Tj.v 1) s| + |dot (Tj.v 2) s| + 1
    have hB : 0 < B := by positivity
    let ε : ℝ := δ / (2 * B)
    have hε : 0 < ε := div_pos hδ (by positivity)
    have hown : Ti.v k + ε • s ∈ openCone Ti := vertex_add_smul_mem_openCone Ti k hε
    have hother : Ti.v k + ε • s ∈ openCone Tj := by
      rw [mem_openCone_iff hTj]
      intro m
      have hd : dot (Tj.v m) (Ti.v k + ε • s) =
          dot (Tj.v m) (Ti.v k) + ε * dot (Tj.v m) s := by
        simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hd]
      have hδm : δ ≤ dot (Tj.v m) (Ti.v k) := by
        fin_cases m <;> simp [δ, min_le_left, min_le_right]
      have hBm : |dot (Tj.v m) s| + 1 ≤ B := by
        fin_cases m <;> simp [B] <;> linarith [abs_nonneg (dot (Tj.v 0) s),
          abs_nonneg (dot (Tj.v 1) s), abs_nonneg (dot (Tj.v 2) s)]
      have hlow : -(B - 1) ≤ dot (Tj.v m) s := by
        linarith [neg_abs_le (dot (Tj.v m) s), hBm]
      have hperturb : ε * dot (Tj.v m) s ≥ -δ / 2 := by
        have hεdef : ε * (2 * B) = δ := by
          unfold ε
          field_simp
        nlinarith [hε, hB, hlow, hεdef]
      linarith [hδm, hperturb]
    exact Set.disjoint_left.1 (openCone_of_packing_disjoint P hij) hown hother
