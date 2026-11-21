/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Once the four upper coordinate octants are present, every other open cone lies in `z ≤ 0`.
-/
module

public import SphereTriangles.N8Pole
public meta import SphereTriangles.N8Pole


@[expose] public section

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

lemma closedCone_std {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (h : HasVertices T (basisVec 0) (basisVec 1) (basisVec 2)) (x : Vec3) :
    x ∈ closedCone T ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 := by
  rw [mem_closedCone_iff hT]
  constructor
  · intro hx
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := h.2.1; simpa [hk, basis_coord] using hx k
    · obtain ⟨k, hk⟩ := h.2.2.1; simpa [hk, basis_coord] using hx k
    · obtain ⟨k, hk⟩ := h.2.2.2; simpa [hk, basis_coord] using hx k
  · intro ⟨hx0, hx1, hx2⟩ k
    rcases h.1 k with hk | hk | hk
    · simpa [hk, basis_coord] using hx0
    · simpa [hk, basis_coord] using hx1
    · simpa [hk, basis_coord] using hx2

lemma negE2_not_upper (P : EightTrianglePacking 0) (i0 i1 i2 i3 : Fin 8)
    (h0 : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (h1 : HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0))
    (h2 : HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1))
    (h3 : HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0))
    {j : Fin 8} (hj : negBasis 2 ∈ closedCone (P.triangles j)) :
    j ≠ i0 ∧ j ≠ i1 ∧ j ≠ i2 ∧ j ≠ i3 := by
  have hz : (negBasis 2) 2 = -1 := by simp [negBasis, basisVec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hj' : negBasis 2 ∈ closedCone (P.triangles i0) := by simpa [h] using hj
    have := (closedCone_std (P.equilateral i0) h0 (negBasis 2)).1 hj'
    linarith [hz, this.2.2]
  · intro h
    have hj' : negBasis 2 ∈ closedCone (P.triangles i1) := by simpa [h] using hj
    rw [mem_closedCone_iff (P.equilateral i1)] at hj'
    obtain ⟨k, hk⟩ := h1.2.1
    have : 0 ≤ dot (basisVec 2) (negBasis 2) := by simpa [hk] using hj' k
    have hdot : dot (basisVec 2) (negBasis 2) = -1 := by simp [basisVec, negBasis, dot]
    linarith
  · intro h
    have hj' : negBasis 2 ∈ closedCone (P.triangles i2) := by simpa [h] using hj
    rw [mem_closedCone_iff (P.equilateral i2)] at hj'
    obtain ⟨k, hk⟩ := h2.2.1
    have : 0 ≤ dot (basisVec 2) (negBasis 2) := by simpa [hk] using hj' k
    have hdot : dot (basisVec 2) (negBasis 2) = -1 := by simp [basisVec, negBasis, dot]
    linarith
  · intro h
    have hj' : negBasis 2 ∈ closedCone (P.triangles i3) := by simpa [h] using hj
    rw [mem_closedCone_iff (P.equilateral i3)] at hj'
    obtain ⟨k, hk⟩ := h3.2.1
    have : 0 ≤ dot (basisVec 2) (negBasis 2) := by simpa [hk] using hj' k
    have hdot : dot (basisVec 2) (negBasis 2) = -1 := by simp [basisVec, negBasis, dot]
    linarith

lemma negE2_lower (P : EightTrianglePacking 0) (i0 i1 i2 i3 : Fin 8)
    (h0 : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (h1 : HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0))
    (h2 : HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1))
    (h3 : HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0)) :
    ∃ j, j ≠ i0 ∧ j ≠ i1 ∧ j ≠ i2 ∧ j ≠ i3 ∧
      negBasis 2 ∈ closedCone (P.triangles j) := by
  obtain ⟨j, hj⟩ := closedCone_cover P (negBasis 2)
  obtain ⟨h0', h1', h2', h3'⟩ := negE2_not_upper P i0 i1 i2 i3 h0 h1 h2 h3 hj
  exact ⟨j, h0', h1', h2', h3', hj⟩

lemma coord_of_orth_negE2 {v : Vec3} (h : dot v (negBasis 2) = 0) : v 2 = 0 := by
  have hd : dot (negBasis 2) v = -v 2 := dot_negBasis 2 v
  rw [dot_comm] at h
  linarith

lemma legs_equatorial {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    {k : Fin 3} (hk : T.v k = negBasis 2) :
    (T.v (k + 1)) 2 = 0 ∧ (T.v (k + 2)) 2 = 0 := by
  have h1 : dot (T.v (k + 1)) (T.v k) = 0 := orth_off hT (fin3_succ_ne k)
  have h2 : dot (T.v (k + 2)) (T.v k) = 0 := by
    have hne : k + 2 ≠ k := by
      fin_cases k <;> decide
    exact orth_off hT hne
  rw [hk] at h1 h2
  exact ⟨coord_of_orth_negE2 h1, coord_of_orth_negE2 h2⟩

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

lemma dot_sum3 (v x y z : Vec3) :
    dot v (fun t => x t + y t + z t) = dot v x + dot v y + dot v z := by
  simp only [dot]
  ring

lemma dot_scale (v w : Vec3) (a : ℝ) : dot v (fun t => a * w t) = a * dot v w := by
  simp only [dot]
  ring

/-- An open cone other than the four upper octants lies in the half-space `z ≤ 0`. -/
lemma other_open_z_nonpos (P : EightTrianglePacking 0) (i0 i1 i2 i3 i : Fin 8)
    (h0 : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (h1 : HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0))
    (h2 : HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1))
    (h3 : HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0))
    (hne0 : i ≠ i0) (hne1 : i ≠ i1) (hne2 : i ≠ i2) (hne3 : i ≠ i3)
    {x : Vec3} (hx : x ∈ openCone (P.triangles i)) : x 2 ≤ 0 := by
  by_contra hz
  push_neg at hz
  rw [mem_openCone_iff (P.equilateral i)] at hx
  set T := P.triangles i
  let slack : ℝ := min (dot (T.v 0) x) (min (dot (T.v 1) x) (dot (T.v 2) x))
  have hslack : 0 < slack := lt_min (hx 0) (lt_min (hx 1) (hx 2))
  let δ : ℝ := slack / 4
  have hδ : 0 < δ := by
    have : 0 < (4 : ℝ) := by norm_num
    exact div_pos hslack this
  let a : ℝ := if x 0 = 0 then δ else 0
  let b : ℝ := if x 1 = 0 then δ else 0
  let x' : Vec3 := fun t => x t + a * (basisVec 0) t + b * (basisVec 1) t
  have ha_abs : |a| ≤ δ := by
    by_cases h : x 0 = 0
    · have : a = δ := by simp [a, h]
      rw [this, abs_of_pos hδ]
    · have : a = 0 := by simp [a, h]
      simp [this, abs_zero, le_of_lt hδ]
  have hb_abs : |b| ≤ δ := by
    by_cases h : x 1 = 0
    · have : b = δ := by simp [b, h]
      rw [this, abs_of_pos hδ]
    · have : b = 0 := by simp [b, h]
      simp [this, abs_zero, le_of_lt hδ]
  have hx'0 : x' 0 ≠ 0 := by
    have hcoord : x' 0 = x 0 + a := by simp [x', basisVec]
    by_cases h : x 0 = 0
    · have : a = δ := by simp [a, h]
      rw [hcoord, h, this, zero_add]; exact ne_of_gt hδ
    · have : a = 0 := by simp [a, h]
      rw [hcoord, this, add_zero]; exact h
  have hx'1 : x' 1 ≠ 0 := by
    have hcoord : x' 1 = x 1 + b := by simp [x', basisVec]
    by_cases h : x 1 = 0
    · have : b = δ := by simp [b, h]
      rw [hcoord, h, this, zero_add]; exact ne_of_gt hδ
    · have : b = 0 := by simp [b, h]
      rw [hcoord, this, add_zero]; exact h
  have hx'2 : 0 < x' 2 := by
    have : x' 2 = x 2 := by simp [x', basisVec]
    simpa [this] using hz
  have hmem : x' ∈ openCone T := by
    rw [mem_openCone_iff (P.equilateral i)]
    intro k
    have hdot : dot (T.v k) x' = dot (T.v k) x + a * (T.v k) 0 + b * (T.v k) 1 := by
      have hxfun : x' = fun t => x t + (fun s => a * (basisVec 0) s) t +
          (fun s => b * (basisVec 1) s) t := rfl
      have hsum := dot_sum3 (T.v k) x (fun s => a * (basisVec 0) s) (fun s => b * (basisVec 1) s)
      rw [hxfun, hsum, dot_scale, dot_scale]
      have c0 : dot (T.v k) (basisVec 0) = (T.v k) 0 := by
        rw [dot_comm]; exact basis_coord 0 (T.v k)
      have c1 : dot (T.v k) (basisVec 1) = (T.v k) 1 := by
        rw [dot_comm]; exact basis_coord 1 (T.v k)
      rw [c0, c1]
    rw [hdot]
    have hslack_k : slack ≤ dot (T.v k) x := by
      rcases k with ⟨n, hn⟩
      interval_cases n
      · have e : (⟨0, hn⟩ : Fin 3) = 0 := Fin.ext (by simp)
        rw [e]; exact min_le_left _ _
      · have e : (⟨1, hn⟩ : Fin 3) = 1 := Fin.ext (by simp)
        rw [e]; exact le_trans (min_le_right _ _) (min_le_left _ _)
      · have e : (⟨2, hn⟩ : Fin 3) = 2 := Fin.ext (by simp)
        rw [e]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hpert : a * (T.v k) 0 + b * (T.v k) 1 ≥ -(2 * δ) := by
      have h0 : |a * (T.v k) 0| ≤ δ := by
        have habs : |(T.v k) 0| ≤ 1 := coord_abs_le_one (T.unit_vertices k) 0
        have : |a * (T.v k) 0| = |a| * |(T.v k) 0| := abs_mul _ _
        nlinarith [ha_abs, habs, abs_nonneg a]
      have h1 : |b * (T.v k) 1| ≤ δ := by
        have habs : |(T.v k) 1| ≤ 1 := coord_abs_le_one (T.unit_vertices k) 1
        have : |b * (T.v k) 1| = |b| * |(T.v k) 1| := abs_mul _ _
        nlinarith [hb_abs, habs, abs_nonneg b]
      have hlow0 : a * (T.v k) 0 ≥ -|a * (T.v k) 0| := neg_abs_le _
      have hlow1 : b * (T.v k) 1 ≥ -|b * (T.v k) 1| := neg_abs_le _
      linarith
    have hδ2 : 2 * δ = slack / 2 := by
      unfold δ; ring
    linarith [hslack_k, hpert, hδ2]
  have hupper := upper_open_of_signs P i0 i1 i2 i3 h0 h1 h2 h3 hx'0 hx'1 hx'2
  rcases hupper with hU | hU | hU | hU
  · exact Set.disjoint_left.mp (openCone_of_packing_disjoint P hne0) hmem hU
  · exact Set.disjoint_left.mp (openCone_of_packing_disjoint P hne1) hmem hU
  · exact Set.disjoint_left.mp (openCone_of_packing_disjoint P hne2) hmem hU
  · exact Set.disjoint_left.mp (openCone_of_packing_disjoint P hne3) hmem hU

end N8

end

end SphereTriangles
