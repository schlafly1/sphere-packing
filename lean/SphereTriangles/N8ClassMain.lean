/-
Classification of an optimal eight-triangle packing as a twisted octahedron.
-/
import SphereTriangles.N8Done

namespace SphereTriangles

open SphericalTriangle

noncomputable section

namespace N8

/-- Upper coordinate octants, or lower coordinate octants rotated about `e₂`. -/
def refVertex (c s : ℝ) (upper : Bool) (b0 b1 : Bool) : Fin 3 → Vec3 :=
  if upper then octV b0 b1 true
  else fun k =>
    ![c * (octV b0 b1 false k) 0 - s * (octV b0 b1 false k) 1,
      s * (octV b0 b1 false k) 0 + c * (octV b0 b1 false k) 1,
      (octV b0 b1 false k) 2]

/-- No vertex of the packing lies in an open edge of any triangle. -/
def CornerToCorner (P : EightTrianglePacking 0) : Prop :=
  ∀ i j : Fin 8, ∀ k : Fin 3, ¬ OnOpenEdge (P.triangles j) ((P.triangles i).v k)

lemma dot_nonneg_same_closed {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    {x y : Vec3} (hx : x ∈ closedCone T) (hy : y ∈ closedCone T) : 0 ≤ dot x y := by
  rw [mem_closedCone_iff hT] at hx hy
  have hrec := coords_recompose hT x
  have hdot : dot x y =
      dot (T.v 0) x * dot (T.v 0) y + dot (T.v 1) x * dot (T.v 1) y +
        dot (T.v 2) x * dot (T.v 2) y := by
    conv_lhs => rw [hrec]
    simp only [dot]
    ring
  nlinarith [hx 0, hx 1, hx 2, hy 0, hy 1, hy 2, hdot]

/-- If `v₂ = -e₂`, the ordered legs are `(c,s,0)` and `(s,-c,0)`. -/
lemma legs_form {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (h2 : T.v 2 = negBasis 2) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ T.v 0 = ![c, s, 0] ∧ T.v 1 = ![s, -c, 0] := by
  obtain ⟨hz0raw, hz1raw⟩ := legs_equatorial hT h2
  have h0i : ((2 : Fin 3) + 1) = 0 := by decide
  have h1i : ((2 : Fin 3) + 2) = 1 := by decide
  have hz0 : (T.v 0) 2 = 0 := by simpa [h0i] using hz0raw
  have hz1 : (T.v 1) 2 = 0 := by simpa [h1i] using hz1raw
  set c : ℝ := (T.v 0) 0
  set s : ℝ := (T.v 0) 1
  have hv0 : T.v 0 = ![c, s, 0] := by
    ext i
    fin_cases i <;> simp [c, s, hz0, Matrix.vecHead, Matrix.vecTail]
  have hunit : c ^ 2 + s ^ 2 = 1 := by
    have h := T.unit_vertices 0
    rw [hv0] at h
    simp [dot, Matrix.vecHead, Matrix.vecTail] at h
    linarith
  have horth : c * (T.v 1) 0 + s * (T.v 1) 1 = 0 := by
    have h := orth_off hT (by decide : (0 : Fin 3) ≠ 1)
    have h' : (T.v 0) 0 * (T.v 1) 0 + (T.v 0) 1 * (T.v 1) 1 + (T.v 0) 2 * (T.v 1) 2 = 0 := by
      simpa [dot] using h
    rw [hz0, hz1] at h'
    simp [c, s] at h'
    linarith
  have hcross := cross_octant_01 hT
  have hxy := cross_xy (T.v 0) (T.v 1) hz0 hz1
  have hdet : c * (T.v 1) 1 - s * (T.v 1) 0 = -1 := by
    have hvz := congr_fun hcross 2
    have hcz := congr_fun hxy 2
    rw [hvz] at hcz
    have hneg : (T.v 2) 2 = -1 := by simp [h2, negBasis, basisVec]
    rw [hneg] at hcz
    have hcz' :
        (T.v 0) 0 * (T.v 1) 1 - (T.v 0) 1 * (T.v 1) 0 = -1 := by
      simpa [Matrix.vecHead, Matrix.vecTail] using hcz.symm
    simpa [c, s] using hcz'
  set x : ℝ := (T.v 1) 0
  set y : ℝ := (T.v 1) 1
  have horthx : c * x + s * y = 0 := by simpa [x, y] using horth
  have hdetx : c * y - s * x = -1 := by simpa [x, y] using hdet
  have hx : x = s := by
    have hpoly : (c ^ 2 + s ^ 2) * x = c * (c * x + s * y) - s * (c * y - s * x) := by ring
    rw [hunit, horthx, hdetx] at hpoly
    simpa using hpoly
  have hy : y = -c := by
    have hpoly : (c ^ 2 + s ^ 2) * y = s * (c * x + s * y) + c * (c * y - s * x) := by ring
    rw [hunit, horthx, hdetx] at hpoly
    simpa using hpoly
  refine ⟨c, s, hunit, hv0, ?_⟩
  ext i
  fin_cases i
  · simpa [x, Matrix.vecHead, Matrix.vecTail] using hx
  · simpa [y, Matrix.vecHead, Matrix.vecTail] using hy
  · simpa [hz1, Matrix.vecHead, Matrix.vecTail] using hz1

/-- Cycle until `-e₂` sits in slot 2, and read off the orthonormal legs. -/
lemma ordered_negE2 {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (hk : ∃ k, T.v k = negBasis 2) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      HasVertices T ![c, s, 0] ![s, -c, 0] (negBasis 2) ∧
      (∃ U : SphericalTriangle, U.IsEquilateralWithEdgeCos 0 ∧ U.v 0 = ![c, s, 0] ∧
        U.v 1 = ![s, -c, 0] ∧ U.v 2 = negBasis 2) := by
  obtain ⟨k, hk⟩ := hk
  rcases k with ⟨kv, hkv⟩
  interval_cases kv
  · -- k = 0: one cycle, new v2 = old v0
    have ek : (⟨0, hkv⟩ : Fin 3) = 0 := Fin.ext (by simp)
    rw [ek] at hk
    let U := cycleTri T
    have hU := cycleTri_equilateral hT
    have h2 : U.v 2 = negBasis 2 := by simpa [U, cycleTri] using hk
    obtain ⟨c, s, hcs, h0, h1⟩ := legs_form hU h2
    refine ⟨c, s, hcs, ?_, ⟨U, hU, h0, h1, h2⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      rcases j with ⟨jv, hjv⟩
      interval_cases jv
      · have ej : (⟨0, hjv⟩ : Fin 3) = 0 := Fin.ext (by simp)
        rw [ej]
        -- U.v 2 = T.v 0, U.v 0 = T.v 1, U.v 1 = T.v 2
        have hT0 : T.v 0 = negBasis 2 := hk
        exact Or.inr (Or.inr hT0)
      · have ej : (⟨1, hjv⟩ : Fin 3) = 1 := Fin.ext (by simp)
        rw [ej]
        have : T.v 1 = ![c, s, 0] := by simpa [U, cycleTri] using h0
        exact Or.inl this
      · have ej : (⟨2, hjv⟩ : Fin 3) = 2 := Fin.ext (by simp)
        rw [ej]
        have : T.v 2 = ![s, -c, 0] := by simpa [U, cycleTri] using h1
        exact Or.inr (Or.inl this)
    · exact ⟨1, by simpa [U, cycleTri] using h0⟩
    · exact ⟨2, by simpa [U, cycleTri] using h1⟩
    · exact ⟨0, hk⟩
  · -- k = 1: two cycles, new v2 = old v1
    have ek : (⟨1, hkv⟩ : Fin 3) = 1 := Fin.ext (by simp)
    rw [ek] at hk
    let U := cycleTri (cycleTri T)
    have hU := cycleTri_equilateral (cycleTri_equilateral hT)
    have h2 : U.v 2 = negBasis 2 := by simpa [U, cycleTri] using hk
    obtain ⟨c, s, hcs, h0, h1⟩ := legs_form hU h2
    refine ⟨c, s, hcs, ?_, ⟨U, hU, h0, h1, h2⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      rcases j with ⟨jv, hjv⟩
      interval_cases jv
      · have ej : (⟨0, hjv⟩ : Fin 3) = 0 := Fin.ext (by simp)
        rw [ej]
        have : T.v 0 = ![s, -c, 0] := by simpa [U, cycleTri] using h1
        exact Or.inr (Or.inl this)
      · have ej : (⟨1, hjv⟩ : Fin 3) = 1 := Fin.ext (by simp)
        rw [ej]
        exact Or.inr (Or.inr hk)
      · have ej : (⟨2, hjv⟩ : Fin 3) = 2 := Fin.ext (by simp)
        rw [ej]
        have : T.v 2 = ![c, s, 0] := by simpa [U, cycleTri] using h0
        exact Or.inl this
    · exact ⟨2, by simpa [U, cycleTri] using h0⟩
    · exact ⟨0, by simpa [U, cycleTri] using h1⟩
    · exact ⟨1, hk⟩
  · -- k = 2
    have ek : (⟨2, hkv⟩ : Fin 3) = 2 := Fin.ext (by simp)
    rw [ek] at hk
    obtain ⟨c, s, hcs, h0, h1⟩ := legs_form hT hk
    refine ⟨c, s, hcs, ?_, ⟨T, hT, h0, h1, hk⟩⟩
    refine ⟨?_, ⟨0, h0⟩, ⟨1, h1⟩, ⟨2, hk⟩⟩
    intro j
    rcases j with ⟨jv, hjv⟩
    interval_cases jv
    · have ej : (⟨0, hjv⟩ : Fin 3) = 0 := Fin.ext (by simp)
      rw [ej, h0]; exact Or.inl rfl
    · have ej : (⟨1, hjv⟩ : Fin 3) = 1 := Fin.ext (by simp)
      rw [ej, h1]; exact Or.inr (Or.inl rfl)
    · have ej : (⟨2, hjv⟩ : Fin 3) = 2 := Fin.ext (by simp)
      rw [ej, hk]; exact Or.inr (Or.inr rfl)

def legFrame (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : ONBFrame where
  q0 := ![c, s, 0]
  q1 := ![s, -c, 0]
  q2 := negBasis 2
  h00 := by simp [dot, Matrix.vecHead, Matrix.vecTail]; linarith
  h11 := by simp [dot, Matrix.vecHead, Matrix.vecTail]; linarith
  h22 := by simp [negBasis, basisVec, dot, Matrix.vecHead, Matrix.vecTail]
  h01 := by simp [dot, Matrix.vecHead, Matrix.vecTail]; ring
  h02 := by simp [negBasis, basisVec, dot, Matrix.vecHead, Matrix.vecTail]
  h12 := by simp [negBasis, basisVec, dot, Matrix.vecHead, Matrix.vecTail]
  hdet := by
    simp [negBasis, basisVec, det3, dot, cross, Matrix.vecHead, Matrix.vecTail]
    ring_nf
    linarith

lemma hasVertices_pull_frame (F : ONBFrame) {T : SphericalTriangle}
    (h : HasVertices T F.q0 F.q1 F.q2) :
    HasVertices (pullTri F T) (basisVec 0) (basisVec 1) (basisVec 2) := by
  have hpull := hasVertices_pull F h
  have hb := pull_basis F
  rw [hb.1, hb.2.1, hb.2.2] at hpull
  exact hpull

lemma hasVertices_std_of_octant {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0) :
    HasVertices (pullTri (ONBFrame.ofOctant hT) T) (basisVec 0) (basisVec 1) (basisVec 2) := by
  refine ⟨?_, ⟨0, pull_octant_vertex hT 0⟩, ⟨1, pull_octant_vertex hT 1⟩,
    ⟨2, pull_octant_vertex hT 2⟩⟩
  intro k
  fin_cases k
  · exact Or.inl (pull_octant_vertex hT 0)
  · exact Or.inr (Or.inl (pull_octant_vertex hT 1))
  · exact Or.inr (Or.inr (pull_octant_vertex hT 2))

lemma south_of_four (P : EightTrianglePacking 0) (i0 i1 i2 i3 : Fin 8)
    (h0 : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (h1 : HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0))
    (h2 : HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1))
    (h3 : HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0)) :
    ∃ j c s, j ≠ i0 ∧ j ≠ i1 ∧ j ≠ i2 ∧ j ≠ i3 ∧ c ^ 2 + s ^ 2 = 1 ∧
      HasVertices (P.triangles j) ![c, s, 0] ![s, -c, 0] (negBasis 2) := by
  obtain ⟨j, hj0, hj1, hj2, hj3, a, b, hab, ha, hb⟩ :=
    exists_double_equatorial P i0 i1 i2 i3 h0 h1 h2 h3
  have hz := lower_vertex_z P i0 i1 i2 i3 j h0 h1 h2 h3 hj0 hj1 hj2 hj3
  obtain ⟨k, hk⟩ := any_pair_negE2 (P.equilateral j) hz hab ha hb
  obtain ⟨c, s, hcs, hv, _⟩ := ordered_negE2 (P.equilateral j) ⟨k, hk⟩
  exact ⟨j, c, s, hj0, hj1, hj2, hj3, hcs, hv⟩

/-- A triangle with vertex `-e₂` has its closed cone in `z ≤ 0`. -/
lemma closed_negE2_z {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (he : ∃ k, T.v k = negBasis 2) {x : Vec3} (hx : x ∈ closedCone T) : x 2 ≤ 0 := by
  obtain ⟨k, hk⟩ := he
  rw [mem_closedCone_iff hT] at hx
  have h := hx k
  rw [hk, dot_negBasis] at h
  linarith

lemma pullVertex_e2_neg (F : ONBFrame) (hF : F.q2 = negBasis 2) :
    pullVertex F (basisVec 2) = negBasis 2 := by
  have h02 : dot F.q0 (negBasis 2) = 0 := by simpa [hF] using F.h02
  have h12 : dot F.q1 (negBasis 2) = 0 := by simpa [hF] using F.h12
  have h0 : dot F.q0 (basisVec 2) = 0 := by
    have h := h02
    rw [dot_comm, dot_negBasis] at h
    have hb : dot (basisVec 2) F.q0 = F.q0 2 := basis_coord 2 F.q0
    have hdot : dot F.q0 (basisVec 2) = F.q0 2 := by rw [dot_comm]; exact hb
    linarith
  have h1 : dot F.q1 (basisVec 2) = 0 := by
    have h := h12
    rw [dot_comm, dot_negBasis] at h
    have hb : dot (basisVec 2) F.q1 = F.q1 2 := basis_coord 2 F.q1
    have hdot : dot F.q1 (basisVec 2) = F.q1 2 := by rw [dot_comm]; exact hb
    linarith
  have h2 : dot (negBasis 2) (basisVec 2) = -1 := by simp [dot_negBasis, basisVec]
  have n0 : (negBasis 2) 0 = 0 := by simp [negBasis, basisVec]
  have n1 : (negBasis 2) 1 = 0 := by simp [negBasis, basisVec]
  have n2 : (negBasis 2) 2 = -1 := by simp [negBasis, basisVec]
  ext i
  fin_cases i
  · simpa [pullVertex, n0, Matrix.vecHead, Matrix.vecTail] using h0
  · simpa [pullVertex, n1, Matrix.vecHead, Matrix.vecTail] using h1
  · simpa [pullVertex, hF, n2, Matrix.vecHead, Matrix.vecTail] using h2

lemma edge_x_nonpos {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (hk : ∃ k, T.v k = negBasis 0) {x : Vec3} (hx : x ∈ closedCone T) : x 0 ≤ 0 := by
  obtain ⟨k, hk⟩ := hk
  rw [mem_closedCone_iff hT] at hx
  have h := hx k
  rw [hk, dot_negBasis] at h
  linarith

end N8

end

end SphereTriangles
