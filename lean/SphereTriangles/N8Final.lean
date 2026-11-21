/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
From the probe dichotomy, walk around a pole and read the opposite hemisphere.
-/
module

public import SphereTriangles.N8Classify
public meta import SphereTriangles.N8Classify


@[expose] public section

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
      rw [preimage_negBasis0]
      funext t
      simp [frameWest, negBasis, basisVec]
    rw [h2, h1, h0] at hback
    exact hback
  · right
    obtain ⟨hedge, k, hk⟩ := hedge
    have h2 : preimage frameWest (basisVec 2) = basisVec 2 := by
      simpa [frameWest] using (preimage_basis frameWest).2.2
    have h0 : preimage frameWest (negBasis 0) = negBasis 1 := by
      rw [preimage_negBasis0]
      funext t
      simp [frameWest, negBasis, basisVec]
    refine ⟨?_, k, ?_⟩
    · simpa [h2] using onOpenEdge_of_pull frameWest hedge
    · have : (P.triangles i).v k = preimage frameWest (negBasis 0) := by
        rw [← preimage_pull frameWest ((P.triangles i).v k)]
        apply congrArg (preimage frameWest)
        simpa [pullPack, pullTri] using hk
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
      rw [preimage_negBasis0]
      funext t
      simp [frameSW, negBasis, basisVec]
    rw [h2, h1, h0] at hback
    exact hback
  · right
    obtain ⟨hedge, k, hk⟩ := hedge
    have h2 : preimage frameSW (basisVec 2) = basisVec 2 := by
      simpa [frameSW] using (preimage_basis frameSW).2.2
    have h0 : preimage frameSW (negBasis 0) = basisVec 0 := by
      rw [preimage_negBasis0]
      funext t
      simp [frameSW, negBasis, basisVec]
    refine ⟨?_, k, ?_⟩
    · simpa [h2] using onOpenEdge_of_pull frameSW hedge
    · have : (P.triangles i).v k = preimage frameSW (negBasis 0) := by
        rw [← preimage_pull frameSW ((P.triangles i).v k)]
        apply congrArg (preimage frameSW)
        simpa [pullPack, pullTri] using hk
      rw [h0] at this
      exact this

lemma coord_abs_le_one {v : Vec3} (hv : dot v v = 1) (j : Fin 3) : |v j| ≤ 1 := by
  have hsum : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by simpa [dot] using hv
  rcases j with ⟨n, hn⟩
  interval_cases n
  · have e : (⟨0, hn⟩ : Fin 3) = 0 := Fin.ext (by simp)
    rw [e]
    have hsq : v 0 * v 0 ≤ 1 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have habs : |v 0| * |v 0| ≤ 1 := by simpa [abs_mul_abs_self] using hsq
    nlinarith [abs_nonneg (v 0)]
  · have e : (⟨1, hn⟩ : Fin 3) = 1 := Fin.ext (by simp)
    rw [e]
    have hsq : v 1 * v 1 ≤ 1 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
    have habs : |v 1| * |v 1| ≤ 1 := by simpa [abs_mul_abs_self] using hsq
    nlinarith [abs_nonneg (v 1)]
  · have e : (⟨2, hn⟩ : Fin 3) = 2 := Fin.ext (by simp)
    rw [e]
    have hsq : v 2 * v 2 ≤ 1 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have habs : |v 2| * |v 2| ≤ 1 := by simpa [abs_mul_abs_self] using hsq
    nlinarith [abs_nonneg (v 2)]

lemma basis_dot_02 : dot (basisVec 0) (basisVec 2) = 0 := by
  simp [basisVec, dot]

lemma basis_dot_01 : dot (basisVec 0) (basisVec 1) = 0 := by
  simp [basisVec, dot]

/-- An edge through `e₂` whose opposite vertex is `e₀` meets the standard open octant. -/
lemma edge_apex_e0_meets (P : EightTrianglePacking 0) (i0 i : Fin 8)
    (hstd : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (hine : i ≠ i0) (hedge : OnOpenEdge (P.triangles i) (basisVec 2))
    (hk : ∃ k, (P.triangles i).v k = basisVec 0) : False := by
  obtain ⟨a, b, hab, α, β, hα, hβ, _, hcomb⟩ := hedge
  obtain ⟨k, hk⟩ := hk
  set T := P.triangles i
  have hrepr : basisVec 2 = fun t => α * (T.v a) t + β * (T.v b) t := funext hcomb
  have horth_ab : dot (T.v a) (T.v b) = 0 := orth_off (P.equilateral i) hab
  have hka : k ≠ a := by
    intro hka
    have hva : T.v a = basisVec 0 := by simpa [hka] using hk
    have hdot : dot (basisVec 0) (basisVec 2) = α := by
      have hc := dot_comb2 (basisVec 0) (T.v a) (T.v b) α β
      rw [← hrepr] at hc
      rw [hva] at hc
      have h00 : dot (basisVec 0) (basisVec 0) = 1 := by simp [basisVec, dot]
      have h0 : dot (basisVec 0) (T.v b) = 0 := by rw [← hva]; exact horth_ab
      rw [h00, h0] at hc
      simpa using hc
    linarith [basis_dot_02, hdot, hα]
  have hkb : k ≠ b := by
    intro hkb
    have hvb : T.v b = basisVec 0 := by simpa [hkb] using hk
    have hdot : dot (basisVec 0) (basisVec 2) = β := by
      have hc := dot_comb2 (basisVec 0) (T.v a) (T.v b) α β
      rw [← hrepr] at hc
      rw [hvb] at hc
      have h00 : dot (basisVec 0) (basisVec 0) = 1 := by simp [basisVec, dot]
      have h0 : dot (basisVec 0) (T.v a) = 0 := by
        rw [← hvb, dot_comm]; exact horth_ab
      rw [h00, h0] at hc
      simpa using hc
    linarith [basis_dot_02, hdot, hβ]
  let ε : ℝ := min (α / 2) (β / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  let y : Vec3 := fun t => (basisVec 0) t + (basisVec 1) t
  let x : Vec3 := fun t => (basisVec 2) t + ε * y t
  have hx0 : x 0 = ε := by simp [x, y, basisVec]
  have hx1 : x 1 = ε := by simp [x, y, basisVec]
  have hx2 : x 2 = 1 := by simp [x, y, basisVec]
  have hxstd : x ∈ openCone (P.triangles i0) := by
    rw [mem_openCone_iff (P.equilateral i0)]
    intro m
    rcases hstd.1 m with hm | hm | hm
    · rw [hm, basis_coord, hx0]; exact hε
    · rw [hm, basis_coord, hx1]; exact hε
    · rw [hm, basis_coord, hx2]; norm_num
  have horth_a0 : dot (T.v a) (basisVec 0) = 0 := by
    rw [← hk, dot_comm]; exact orth_off (P.equilateral i) hka
  have horth_b0 : dot (T.v b) (basisVec 0) = 0 := by
    rw [← hk, dot_comm]; exact orth_off (P.equilateral i) hkb
  have hde_a : dot (T.v a) (basisVec 2) = α := by
    have hc := dot_comb2 (T.v a) (T.v a) (T.v b) α β
    rw [← hrepr] at hc
    rw [T.unit_vertices a, horth_ab] at hc
    simpa using hc
  have hde_b : dot (T.v b) (basisVec 2) = β := by
    have hc := dot_comb2 (T.v b) (T.v a) (T.v b) α β
    rw [← hrepr] at hc
    have hba : dot (T.v b) (T.v a) = 0 := by rw [dot_comm]; exact horth_ab
    rw [hba, T.unit_vertices b] at hc
    simpa using hc
  have hy_a : dot (T.v a) y = (T.v a) 1 := by
    have hyfun : y = fun t => 1 * (basisVec 0) t + 1 * (basisVec 1) t := by
      funext t; simp [y]
    have hc := dot_comb2 (T.v a) (basisVec 0) (basisVec 1) 1 1
    rw [← hyfun] at hc
    have h1 : dot (T.v a) (basisVec 1) = (T.v a) 1 := by rw [dot_comm, basis_coord]
    rw [horth_a0, h1] at hc
    simpa using hc
  have hy_b : dot (T.v b) y = (T.v b) 1 := by
    have hyfun : y = fun t => 1 * (basisVec 0) t + 1 * (basisVec 1) t := by
      funext t; simp [y]
    have hc := dot_comb2 (T.v b) (basisVec 0) (basisVec 1) 1 1
    rw [← hyfun] at hc
    have h1 : dot (T.v b) (basisVec 1) = (T.v b) 1 := by rw [dot_comm, basis_coord]
    rw [horth_b0, h1] at hc
    simpa using hc
  have habs_a : |(T.v a) 1| ≤ 1 := coord_abs_le_one (T.unit_vertices a) 1
  have habs_b : |(T.v b) 1| ≤ 1 := coord_abs_le_one (T.unit_vertices b) 1
  have hda : 0 < dot (T.v a) x := by
    have hid := dot_lin (T.v a) (basisVec 2) y ε
    have hxeq : x = fun t => (basisVec 2) t + ε * y t := rfl
    rw [hxeq, hid, hde_a, hy_a]
    have hneg : ε * (T.v a) 1 ≥ -ε := by
      have hmul : ε * (T.v a) 1 ≥ ε * (-|(T.v a) 1|) :=
        mul_le_mul_of_nonneg_left (neg_abs_le _) (le_of_lt hε)
      nlinarith [habs_a]
    have hεα : ε ≤ α / 2 := min_le_left _ _
    linarith
  have hdb : 0 < dot (T.v b) x := by
    have hid := dot_lin (T.v b) (basisVec 2) y ε
    have hxeq : x = fun t => (basisVec 2) t + ε * y t := rfl
    rw [hxeq, hid, hde_b, hy_b]
    have hneg : ε * (T.v b) 1 ≥ -ε := by
      have hmul : ε * (T.v b) 1 ≥ ε * (-|(T.v b) 1|) :=
        mul_le_mul_of_nonneg_left (neg_abs_le _) (le_of_lt hε)
      nlinarith [habs_b]
    have hεβ : ε ≤ β / 2 := min_le_right _ _
    linarith
  have hdapex : 0 < dot (T.v k) x := by rw [hk, basis_coord, hx0]; exact hε
  obtain ⟨k', hka', hkb', hcover⟩ := third_of_ne a b hab
  have hk' : k' = k := by
    rcases hcover k with h | h | h
    · exact absurd h hka
    · exact absurd h hkb
    · exact h.symm
  have hxT : x ∈ openCone T := by
    rw [mem_openCone_iff (P.equilateral i)]
    intro m
    rcases hcover m with hm | hm | hm
    · rw [hm]; exact hda
    · rw [hm]; exact hdb
    · rw [hm, hk']; exact hdapex
  exact Set.disjoint_left.mp (openCone_of_packing_disjoint P hine) hxT hxstd

lemma not_openEdge_of_vertex {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (k : Fin 3) : ¬ OnOpenEdge T (T.v k) := by
  intro h
  obtain ⟨i, j, hij, α, β, hα, hβ, hsq, hcomb⟩ := h
  have hrepr : T.v k = fun t => α * (T.v i) t + β * (T.v j) t := funext hcomb
  have hdot : dot (T.v k) (T.v k) =
      α * dot (T.v k) (T.v i) + β * dot (T.v k) (T.v j) := by
    have hc := dot_comb2 (T.v k) (T.v i) (T.v j) α β
    rw [← hrepr] at hc
    exact hc
  by_cases hi : k = i
  · have hdi : dot (T.v k) (T.v i) = 1 := by
      rw [← hi]; exact T.unit_vertices k
    have hdj : dot (T.v k) (T.v j) = 0 := by
      have hkj : k ≠ j := by rw [← hi] at hij; exact hij
      exact orth_off hT hkj
    have hα1 : α = 1 := by
      have h := hdot
      rw [hdi, hdj, T.unit_vertices k] at h
      linarith
    nlinarith [hβ, hsq, hα1]
  · by_cases hj : k = j
    · have hdj : dot (T.v k) (T.v j) = 1 := by
        rw [← hj]; exact T.unit_vertices k
      have hdi : dot (T.v k) (T.v i) = 0 := by
        have hki : k ≠ i := hi
        exact orth_off hT hki
      have hβ1 : β = 1 := by
        have h := hdot
        rw [hdi, hdj, T.unit_vertices k] at h
        linarith
      nlinarith [hα, hsq, hβ1]
    · have hdi : dot (T.v k) (T.v i) = 0 := orth_off hT hi
      have hdj : dot (T.v k) (T.v j) = 0 := orth_off hT hj
      have h := hdot
      rw [hdi, hdj, T.unit_vertices k] at h
      linarith

/-- Four upper octants around `e₂`, or a single edge through `e₂` with apex `-e₀` or `-e₁`. -/
theorem upper_or_edge (P : EightTrianglePacking 0) (i0 : Fin 8)
    (hstd : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2)) :
    (∃ i1 i2 i3,
      HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0) ∧
      HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1) ∧
      HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0)) ∨
    (∃ i, OnOpenEdge (P.triangles i) (basisVec 2) ∧
      ∃ k, (P.triangles i).v k = negBasis 0) ∨
    (∃ i, OnOpenEdge (P.triangles i) (basisVec 2) ∧
      ∃ k, (P.triangles i).v k = negBasis 1) := by
  obtain ⟨i, _, howner⟩ := past_e1_owner P i0 hstd
  rcases howner with hwest | hedge0
  · obtain ⟨j, _, hj⟩ := past_owner_after_west P i hwest
    rcases hj with hsw | hedge1
    · obtain ⟨k, hkne, hk⟩ := past_owner_after_sw P j hsw
      rcases hk with hse | hedge2
      · exact Or.inl ⟨i, j, k, hwest, hsw, hse⟩
      · obtain ⟨hedge, m, hm⟩ := hedge2
        have hk0 : k ≠ i0 := by
          intro hk0
          rw [hk0] at hedge
          obtain ⟨t, ht⟩ := hstd.2.2.2
          have hedge' : OnOpenEdge (P.triangles i0) ((P.triangles i0).v t) := by
            simpa [ht] using hedge
          exact not_openEdge_of_vertex (P.equilateral i0) t hedge'
        exact False.elim (edge_apex_e0_meets P i0 k hstd hk0 hedge ⟨m, hm⟩)
    · exact Or.inr (Or.inr ⟨j, hedge1⟩)
  · exact Or.inr (Or.inl ⟨i, hedge0⟩)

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
      rw [preimage_negBasis0]
      funext t
      simp [frame120, negBasis, basisVec]
    rw [h2, h1, h0] at hback
    exact hback
  · right
    obtain ⟨hedge, k, hk⟩ := hedge
    have h2 : preimage frame120 (basisVec 2) = basisVec 0 := by
      simpa [frame120] using (preimage_basis frame120).2.2
    have h0 : preimage frame120 (negBasis 0) = negBasis 1 := by
      rw [preimage_negBasis0]
      funext t
      simp [frame120, negBasis, basisVec]
    refine ⟨?_, k, ?_⟩
    · simpa [h2] using onOpenEdge_of_pull frame120 hedge
    · have : (P.triangles i).v k = preimage frame120 (negBasis 0) := by
        rw [← preimage_pull frame120 ((P.triangles i).v k)]
        apply congrArg (preimage frame120)
        simpa [pullPack, pullTri] using hk
      rw [h0] at this
      exact this

end N8

end

end SphereTriangles
