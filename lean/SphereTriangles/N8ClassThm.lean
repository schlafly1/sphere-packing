/-
Once the four upper coordinate octants are present, every other open cone lies in `z ≤ 0`.
-/
import SphereTriangles.N8Pole

namespace SphereTriangles

open SphericalTriangle

noncomputable section

namespace N8

lemma dot_negBasis (i : Fin 3) (x : Vec3) : dot (negBasis i) x = -x i := by
  rcases i with ⟨n, hn⟩
  interval_cases n
  · simp [negBasis, basisVec, dot, Matrix.vecHead, Matrix.vecTail]
  · simp [negBasis, basisVec, dot, Matrix.vecHead, Matrix.vecTail]
  · simp [negBasis, basisVec, dot, Matrix.vecHead, Matrix.vecTail]

lemma openCone_std {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (h : HasVertices T (basisVec 0) (basisVec 1) (basisVec 2)) (x : Vec3) :
    x ∈ openCone T ↔ 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 := by
  rw [mem_openCone_iff hT]
  constructor
  · intro hx
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := h.2.1
      simpa [hk, basis_coord] using hx k
    · obtain ⟨k, hk⟩ := h.2.2.1
      simpa [hk, basis_coord] using hx k
    · obtain ⟨k, hk⟩ := h.2.2.2
      simpa [hk, basis_coord] using hx k
  · intro ⟨hx0, hx1, hx2⟩ k
    rcases h.1 k with hk | hk | hk
    · simpa [hk, basis_coord] using hx0
    · simpa [hk, basis_coord] using hx1
    · simpa [hk, basis_coord] using hx2

lemma openCone_west {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (h : HasVertices T (basisVec 2) (basisVec 1) (negBasis 0)) (x : Vec3) :
    x ∈ openCone T ↔ x 0 < 0 ∧ 0 < x 1 ∧ 0 < x 2 := by
  rw [mem_openCone_iff hT]
  constructor
  · intro hx
    obtain ⟨k2, hk2⟩ := h.2.1
    obtain ⟨k1, hk1⟩ := h.2.2.1
    obtain ⟨k0, hk0⟩ := h.2.2.2
    refine ⟨?_, ?_, ?_⟩
    · have : 0 < dot (negBasis 0) x := by simpa [hk0] using hx k0
      simpa [dot_negBasis] using this
    · simpa [hk1, basis_coord] using hx k1
    · simpa [hk2, basis_coord] using hx k2
  · intro ⟨hx0, hx1, hx2⟩ k
    rcases h.1 k with hk | hk | hk
    · simpa [hk, basis_coord] using hx2
    · simpa [hk, basis_coord] using hx1
    · have : 0 < dot (negBasis 0) x := by simpa [dot_negBasis] using hx0
      simpa [hk] using this

lemma openCone_sw {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (h : HasVertices T (basisVec 2) (negBasis 0) (negBasis 1)) (x : Vec3) :
    x ∈ openCone T ↔ x 0 < 0 ∧ x 1 < 0 ∧ 0 < x 2 := by
  rw [mem_openCone_iff hT]
  constructor
  · intro hx
    obtain ⟨k2, hk2⟩ := h.2.1
    obtain ⟨k0, hk0⟩ := h.2.2.1
    obtain ⟨k1, hk1⟩ := h.2.2.2
    refine ⟨?_, ?_, ?_⟩
    · have : 0 < dot (negBasis 0) x := by simpa [hk0] using hx k0
      simpa [dot_negBasis] using this
    · have : 0 < dot (negBasis 1) x := by simpa [hk1] using hx k1
      simpa [dot_negBasis] using this
    · simpa [hk2, basis_coord] using hx k2
  · intro ⟨hx0, hx1, hx2⟩ k
    rcases h.1 k with hk | hk | hk
    · simpa [hk, basis_coord] using hx2
    · have : 0 < dot (negBasis 0) x := by simpa [dot_negBasis] using hx0
      simpa [hk] using this
    · have : 0 < dot (negBasis 1) x := by simpa [dot_negBasis] using hx1
      simpa [hk] using this

lemma openCone_se {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (h : HasVertices T (basisVec 2) (negBasis 1) (basisVec 0)) (x : Vec3) :
    x ∈ openCone T ↔ 0 < x 0 ∧ x 1 < 0 ∧ 0 < x 2 := by
  rw [mem_openCone_iff hT]
  constructor
  · intro hx
    obtain ⟨k2, hk2⟩ := h.2.1
    obtain ⟨k1, hk1⟩ := h.2.2.1
    obtain ⟨k0, hk0⟩ := h.2.2.2
    refine ⟨?_, ?_, ?_⟩
    · simpa [hk0, basis_coord] using hx k0
    · have : 0 < dot (negBasis 1) x := by simpa [hk1] using hx k1
      simpa [dot_negBasis] using this
    · simpa [hk2, basis_coord] using hx k2
  · intro ⟨hx0, hx1, hx2⟩ k
    rcases h.1 k with hk | hk | hk
    · simpa [hk, basis_coord] using hx2
    · have : 0 < dot (negBasis 1) x := by simpa [dot_negBasis] using hx1
      simpa [hk] using this
    · simpa [hk, basis_coord] using hx0

/-- A point with positive height and no zero horizontal coordinate lies in one open upper octant. -/
lemma upper_open_of_signs (P : EightTrianglePacking 0)
    (i0 i1 i2 i3 : Fin 8)
    (h0 : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (h1 : HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0))
    (h2 : HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1))
    (h3 : HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0))
    {x : Vec3} (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : 0 < x 2) :
    x ∈ openCone (P.triangles i0) ∨ x ∈ openCone (P.triangles i1) ∨
      x ∈ openCone (P.triangles i2) ∨ x ∈ openCone (P.triangles i3) := by
  by_cases s0 : 0 < x 0 <;> by_cases s1 : 0 < x 1
  · exact Or.inl ((openCone_std (P.equilateral i0) h0 x).2 ⟨s0, s1, hx2⟩)
  · have hx1' : x 1 < 0 := lt_of_le_of_ne (le_of_not_gt s1) hx1
    exact Or.inr (Or.inr (Or.inr ((openCone_se (P.equilateral i3) h3 x).2 ⟨s0, hx1', hx2⟩)))
  · have hx0' : x 0 < 0 := lt_of_le_of_ne (le_of_not_gt s0) hx0
    exact Or.inr (Or.inl ((openCone_west (P.equilateral i1) h1 x).2 ⟨hx0', s1, hx2⟩))
  · have hx0' : x 0 < 0 := lt_of_le_of_ne (le_of_not_gt s0) hx0
    have hx1' : x 1 < 0 := lt_of_le_of_ne (le_of_not_gt s1) hx1
    exact Or.inr (Or.inr (Or.inl ((openCone_sw (P.equilateral i2) h2 x).2 ⟨hx0', hx1', hx2⟩)))

end N8

end

end SphereTriangles
