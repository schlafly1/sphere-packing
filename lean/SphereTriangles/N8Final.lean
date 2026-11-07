/-
From the probe dichotomy, walk around a pole and read the opposite hemisphere.
-/
import SphereTriangles.N8Classify

namespace SphereTriangles

open SphericalTriangle

noncomputable section

namespace N8

lemma preimage_basis (F : ONBFrame) :
    preimage F (basisVec 0) = F.q0 ∧ preimage F (basisVec 1) = F.q1 ∧
      preimage F (basisVec 2) = F.q2 := by
  refine ⟨?_, ?_, ?_⟩
  · funext j; simp [preimage, basisVec]
  · funext j; simp [preimage, basisVec]
  · funext j; simp [preimage, basisVec]

lemma preimage_negBasis0 (F : ONBFrame) :
    preimage F (negBasis 0) = fun t => -F.q0 t := by
  funext t
  simp [preimage, negBasis, basisVec]

/-- Even cycle `(e₁, e₂, e₀)`. Pulling by it moves the pole from `e₂` to `e₀`. -/
def frame120 : ONBFrame where
  q0 := basisVec 1
  q1 := basisVec 2
  q2 := basisVec 0
  h00 := by simp [basisVec, dot]
  h11 := by simp [basisVec, dot]
  h22 := by simp [basisVec, dot]
  h01 := by simp [basisVec, dot]
  h02 := by simp [basisVec, dot]
  h12 := by simp [basisVec, dot]
  hdet := by simp [basisVec, det3, dot, cross, Matrix.vecHead, Matrix.vecTail]

/-- Quarter turn `(e₁, -e₀, e₂)`, available once the west octant is present. -/
def frameWest : ONBFrame where
  q0 := basisVec 1
  q1 := negBasis 0
  q2 := basisVec 2
  h00 := by simp [basisVec, dot]
  h11 := by simp [negBasis, basisVec, dot]
  h22 := by simp [basisVec, dot]
  h01 := by simp [basisVec, negBasis, dot]
  h02 := by simp [basisVec, dot]
  h12 := by simp [basisVec, negBasis, dot]
  hdet := by simp [basisVec, negBasis, det3, dot, cross, Matrix.vecHead, Matrix.vecTail]

lemma hasVertices_e2e0e1 {T : SphericalTriangle}
    (h : HasVertices T (basisVec 2) (basisVec 0) (basisVec 1)) :
    HasVertices T (basisVec 0) (basisVec 1) (basisVec 2) := by
  refine ⟨?_, h.2.2.1, h.2.2.2, h.2.1⟩
  intro k
  rcases h.1 k with hk | hk | hk
  · exact Or.inr (Or.inr hk)
  · exact Or.inl hk
  · exact Or.inr (Or.inl hk)

lemma std_pull120 {T : SphericalTriangle}
    (h : HasVertices T (basisVec 0) (basisVec 1) (basisVec 2)) :
    HasVertices (pullTri frame120 T) (basisVec 0) (basisVec 1) (basisVec 2) := by
  have hpull := hasVertices_pull frame120 h
  have hb := pull_basis frame120
  have h0 : pullVertex frame120 (basisVec 0) = basisVec 2 := by
    simpa [frame120] using hb.2.2
  have h1 : pullVertex frame120 (basisVec 1) = basisVec 0 := by
    simpa [frame120] using hb.1
  have h2 : pullVertex frame120 (basisVec 2) = basisVec 1 := by
    simpa [frame120] using hb.2.1
  rw [h0, h1, h2] at hpull
  exact hasVertices_e2e0e1 hpull

lemma std_pull_west {T : SphericalTriangle}
    (h : HasVertices T (basisVec 2) (basisVec 1) (negBasis 0)) :
    HasVertices (pullTri frameWest T) (basisVec 0) (basisVec 1) (basisVec 2) := by
  have hpull := hasVertices_pull frameWest h
  have hb := pull_basis frameWest
  have h2 : pullVertex frameWest (basisVec 2) = basisVec 2 := by
    simpa [frameWest] using hb.2.2
  have h1 : pullVertex frameWest (basisVec 1) = basisVec 0 := by
    simpa [frameWest] using hb.1
  have h0 : pullVertex frameWest (negBasis 0) = basisVec 1 := by
    simpa [frameWest] using hb.2.1
  rw [h2, h1, h0] at hpull
  exact hasVertices_e2e0e1 hpull

/-- Once the west octant is present, the next probe is the southwest octant or an
edge through `e₂` with apex `-e₁`. -/
theorem past_owner_after_west (P : EightTrianglePacking 0) (i0 : Fin 8)
    (hwest : HasVertices (P.triangles i0) (basisVec 2) (basisVec 1) (negBasis 0)) :
    ∃ i, i ≠ i0 ∧
      (HasVertices (P.triangles i) (basisVec 2) (negBasis 0) (negBasis 1) ∨
        OnOpenEdge (P.triangles i) (basisVec 2) ∧
          ∃ k, (P.triangles i).v k = negBasis 1) := by
  have hstd' := std_pull_west hwest
  obtain ⟨i, hine, howner⟩ := past_e1_owner (pullPack frameWest P) i0 hstd'
  refine ⟨i, hine, ?_⟩
  rcases howner with hquad | hedge
  · left
    have hback := hasVertices_of_pull frameWest hquad
    have h2 : preimage frameWest (basisVec 2) = basisVec 2 := by
      simpa [frameWest] using (preimage_basis frameWest).2.2
    have h1 : preimage frameWest (basisVec 1) = negBasis 0 := by
      simpa [frameWest] using (preimage_basis frameWest).2.1
    have h0 : preimage frameWest (negBasis 0) = negBasis 1 := by
      simpa [frameWest, negBasis, basisVec] using preimage_negBasis0 frameWest
    rw [h2, h1, h0] at hback
    exact hback
  · right
    obtain ⟨hedge, k, hk⟩ := hedge
    have h2 : preimage frameWest (basisVec 2) = basisVec 2 := by
      simpa [frameWest] using (preimage_basis frameWest).2.2
    have h0 : preimage frameWest (negBasis 0) = negBasis 1 := by
      simpa [frameWest, negBasis, basisVec] using preimage_negBasis0 frameWest
    refine ⟨?_, k, ?_⟩
    · simpa [h2] using onOpenEdge_of_pull frameWest hedge
    · have : (P.triangles i).v k = preimage frameWest (negBasis 0) := by
        rw [← preimage_pull frameWest ((P.triangles i).v k)]
        simpa [pullTri] using congrArg (preimage frameWest) hk
      rw [h0] at this
      exact this

/-- Quarter turn `(-e₀, -e₁, e₂)`, available once the southwest octant is present. -/
def frameSW : ONBFrame where
  q0 := negBasis 0
  q1 := negBasis 1
  q2 := basisVec 2
  h00 := by simp [negBasis, basisVec, dot]
  h11 := by simp [negBasis, basisVec, dot]
  h22 := by simp [basisVec, dot]
  h01 := by simp [negBasis, basisVec, dot]
  h02 := by simp [negBasis, basisVec, dot]
  h12 := by simp [negBasis, basisVec, dot]
  hdet := by simp [negBasis, basisVec, det3, dot, cross, Matrix.vecHead, Matrix.vecTail]

lemma std_pull_sw {T : SphericalTriangle}
    (h : HasVertices T (basisVec 2) (negBasis 0) (negBasis 1)) :
    HasVertices (pullTri frameSW T) (basisVec 0) (basisVec 1) (basisVec 2) := by
  have hpull := hasVertices_pull frameSW h
  have hb := pull_basis frameSW
  have h2 : pullVertex frameSW (basisVec 2) = basisVec 2 := by
    simpa [frameSW] using hb.2.2
  have h0 : pullVertex frameSW (negBasis 0) = basisVec 0 := by
    simpa [frameSW] using hb.1
  have h1 : pullVertex frameSW (negBasis 1) = basisVec 1 := by
    simpa [frameSW] using hb.2.1
  rw [h2, h0, h1] at hpull
  exact hasVertices_e2e0e1 hpull

theorem past_owner_after_sw (P : EightTrianglePacking 0) (i0 : Fin 8)
    (hsw : HasVertices (P.triangles i0) (basisVec 2) (negBasis 0) (negBasis 1)) :
    ∃ i, i ≠ i0 ∧
      (HasVertices (P.triangles i) (basisVec 2) (negBasis 1) (basisVec 0) ∨
        OnOpenEdge (P.triangles i) (basisVec 2) ∧
          ∃ k, (P.triangles i).v k = basisVec 0) := by
  have hstd' := std_pull_sw hsw
  obtain ⟨i, hine, howner⟩ := past_e1_owner (pullPack frameSW P) i0 hstd'
  refine ⟨i, hine, ?_⟩
  rcases howner with hquad | hedge
  · left
    have hback := hasVertices_of_pull frameSW hquad
    have h2 : preimage frameSW (basisVec 2) = basisVec 2 := by
      simpa [frameSW] using (preimage_basis frameSW).2.2
    have h1 : preimage frameSW (basisVec 1) = negBasis 1 := by
      simpa [frameSW] using (preimage_basis frameSW).2.1
    have h0 : preimage frameSW (negBasis 0) = basisVec 0 := by
      have hn := preimage_negBasis0 frameSW
      simpa [frameSW, negBasis, basisVec] using hn
    rw [h2, h1, h0] at hback
    exact hback
  · right
    obtain ⟨hedge, k, hk⟩ := hedge
    have h2 : preimage frameSW (basisVec 2) = basisVec 2 := by
      simpa [frameSW] using (preimage_basis frameSW).2.2
    have h0 : preimage frameSW (negBasis 0) = basisVec 0 := by
      simpa [frameSW, negBasis, basisVec] using preimage_negBasis0 frameSW
    refine ⟨?_, k, ?_⟩
    · simpa [h2] using onOpenEdge_of_pull frameSW hedge
    · have : (P.triangles i).v k = preimage frameSW (negBasis 0) := by
        rw [← preimage_pull frameSW ((P.triangles i).v k)]
        simpa [pullTri] using congrArg (preimage frameSW) hk
      rw [h0] at this
      exact this

/-- The probe dichotomy at `e₀`, obtained by cycling the standard frame. -/
theorem past_owner_at_e0 (P : EightTrianglePacking 0) (i0 : Fin 8)
    (hstd : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2)) :
    ∃ i, i ≠ i0 ∧
      (HasVertices (P.triangles i) (basisVec 0) (basisVec 2) (negBasis 1) ∨
        OnOpenEdge (P.triangles i) (basisVec 0) ∧
          ∃ k, (P.triangles i).v k = negBasis 1) := by
  have hstd' := std_pull120 hstd
  obtain ⟨i, hine, howner⟩ := past_e1_owner (pullPack frame120 P) i0 hstd'
  refine ⟨i, hine, ?_⟩
  rcases howner with hquad | hedge
  · left
    have hback := hasVertices_of_pull frame120 hquad
    have h2 : preimage frame120 (basisVec 2) = basisVec 0 := by
      simpa [frame120] using (preimage_basis frame120).2.2
    have h1 : preimage frame120 (basisVec 1) = basisVec 2 := by
      simpa [frame120] using (preimage_basis frame120).2.1
    have h0 : preimage frame120 (negBasis 0) = negBasis 1 := by
      simpa [frame120, negBasis, basisVec] using preimage_negBasis0 frame120
    rw [h2, h1, h0] at hback
    exact hback
  · right
    obtain ⟨hedge, k, hk⟩ := hedge
    have h2 : preimage frame120 (basisVec 2) = basisVec 0 := by
      simpa [frame120] using (preimage_basis frame120).2.2
    have h0 : preimage frame120 (negBasis 0) = negBasis 1 := by
      simpa [frame120, negBasis, basisVec] using preimage_negBasis0 frame120
    refine ⟨?_, k, ?_⟩
    · simpa [h2] using onOpenEdge_of_pull frame120 hedge
    · have : (P.triangles i).v k = preimage frame120 (negBasis 0) := by
        rw [← preimage_pull frame120 ((P.triangles i).v k)]
        simpa [pullTri] using congrArg (preimage frame120) hk
      rw [h0] at this
      exact this

end N8

end

end SphereTriangles
