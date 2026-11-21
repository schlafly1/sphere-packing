/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The edge branches of the upper link are T-junctions. Their second corner is forced,
and the two edges through one vertex cannot carry opposite apices.
-/
module

public import SphereTriangles.N8Final
public meta import SphereTriangles.N8Final


@[expose] public section

namespace SphereTriangles

open SphericalTriangle

noncomputable section

namespace N8

lemma cross_e2_neg1 : cross (basisVec 2) (negBasis 1) = basisVec 0 := by
  ext i
  fin_cases i <;> simp [cross, basisVec, negBasis, Matrix.vecHead, Matrix.vecTail]

/-- Two edges through `e₂`, with apices `-e₀` and `-e₁`, have intersecting open cones. -/
lemma edges_through_e2_meet (P : EightTrianglePacking 0) (i j : Fin 8)
    (hij : i ≠ j)
    (hi : OnOpenEdge (P.triangles i) (basisVec 2))
    (hvi : ∃ k, (P.triangles i).v k = negBasis 0)
    (hj : OnOpenEdge (P.triangles j) (basisVec 2))
    (hvj : ∃ k, (P.triangles j).v k = negBasis 1) : False := by
  obtain ⟨a, b, hab, α, β, hα, hβ, _, hcombi⟩ := hi
  obtain ⟨c, d, hcd, γ, δ, hγ, hδ, _, hcombj⟩ := hj
  obtain ⟨ki, hki⟩ := hvi
  obtain ⟨kj, hkj⟩ := hvj
  set Ti := P.triangles i
  set Tj := P.triangles j
  have hrepri : basisVec 2 = fun t => α * (Ti.v a) t + β * (Ti.v b) t := funext hcombi
  have hreprj : basisVec 2 = fun t => γ * (Tj.v c) t + δ * (Tj.v d) t := funext hcombj
  have hai : ki ≠ a := by
    intro h
    have : dot (negBasis 0) (basisVec 2) = α := by
      have hc := dot_comb2 (negBasis 0) (Ti.v a) (Ti.v b) α β
      rw [← hrepri] at hc
      have hva : Ti.v a = negBasis 0 := by simpa [h] using hki
      rw [hva] at hc
      have h00 : dot (negBasis 0) (negBasis 0) = 1 := by simp [negBasis, basisVec, dot]
      have h0 : dot (negBasis 0) (Ti.v b) = 0 := by
        rw [← hva]; exact orth_off (P.equilateral i) hab
      rw [h00, h0] at hc
      simpa using hc
    simp [negBasis, basisVec, dot] at this
    linarith
  have hbi : ki ≠ b := by
    intro h
    have : dot (negBasis 0) (basisVec 2) = β := by
      have hc := dot_comb2 (negBasis 0) (Ti.v a) (Ti.v b) α β
      rw [← hrepri] at hc
      have hvb : Ti.v b = negBasis 0 := by simpa [h] using hki
      rw [hvb] at hc
      have h00 : dot (negBasis 0) (negBasis 0) = 1 := by simp [negBasis, basisVec, dot]
      have h0 : dot (negBasis 0) (Ti.v a) = 0 := by
        rw [← hvb, dot_comm]; exact orth_off (P.equilateral i) hab
      rw [h00, h0] at hc
      simpa using hc
    simp [negBasis, basisVec, dot] at this
    linarith
  have hcj : kj ≠ c := by
    intro h
    have : dot (negBasis 1) (basisVec 2) = γ := by
      have hc := dot_comb2 (negBasis 1) (Tj.v c) (Tj.v d) γ δ
      rw [← hreprj] at hc
      have hvc : Tj.v c = negBasis 1 := by simpa [h] using hkj
      rw [hvc] at hc
      have h00 : dot (negBasis 1) (negBasis 1) = 1 := by simp [negBasis, basisVec, dot]
      have h0 : dot (negBasis 1) (Tj.v d) = 0 := by
        rw [← hvc]; exact orth_off (P.equilateral j) hcd
      rw [h00, h0] at hc
      simpa using hc
    simp [negBasis, basisVec, dot] at this
    linarith
  have hdj : kj ≠ d := by
    intro h
    have : dot (negBasis 1) (basisVec 2) = δ := by
      have hc := dot_comb2 (negBasis 1) (Tj.v c) (Tj.v d) γ δ
      rw [← hreprj] at hc
      have hvd : Tj.v d = negBasis 1 := by simpa [h] using hkj
      rw [hvd] at hc
      have h00 : dot (negBasis 1) (negBasis 1) = 1 := by simp [negBasis, basisVec, dot]
      have h0 : dot (negBasis 1) (Tj.v c) = 0 := by
        rw [← hvd, dot_comm]; exact orth_off (P.equilateral j) hcd
      rw [h00, h0] at hc
      simpa using hc
    simp [negBasis, basisVec, dot] at this
    linarith
  have horth_a : dot (Ti.v a) (negBasis 0) = 0 := by
    rw [← hki, dot_comm]; exact orth_off (P.equilateral i) hai
  have horth_b : dot (Ti.v b) (negBasis 0) = 0 := by
    rw [← hki, dot_comm]; exact orth_off (P.equilateral i) hbi
  have horth_c : dot (Tj.v c) (negBasis 1) = 0 := by
    rw [← hkj, dot_comm]; exact orth_off (P.equilateral j) hcj
  have horth_d : dot (Tj.v d) (negBasis 1) = 0 := by
    rw [← hkj, dot_comm]; exact orth_off (P.equilateral j) hdj
  have hde_a : dot (Ti.v a) (basisVec 2) = α := by
    have hc := dot_comb2 (Ti.v a) (Ti.v a) (Ti.v b) α β
    rw [← hrepri] at hc
    rw [Ti.unit_vertices a, orth_off (P.equilateral i) hab] at hc
    simpa using hc
  have hde_b : dot (Ti.v b) (basisVec 2) = β := by
    have hc := dot_comb2 (Ti.v b) (Ti.v a) (Ti.v b) α β
    rw [← hrepri] at hc
    have hba : dot (Ti.v b) (Ti.v a) = 0 := by rw [dot_comm]; exact orth_off (P.equilateral i) hab
    rw [hba, Ti.unit_vertices b] at hc
    simpa using hc
  have hde_c : dot (Tj.v c) (basisVec 2) = γ := by
    have hc := dot_comb2 (Tj.v c) (Tj.v c) (Tj.v d) γ δ
    rw [← hreprj] at hc
    rw [Tj.unit_vertices c, orth_off (P.equilateral j) hcd] at hc
    simpa using hc
  have hde_d : dot (Tj.v d) (basisVec 2) = δ := by
    have hc := dot_comb2 (Tj.v d) (Tj.v c) (Tj.v d) γ δ
    rw [← hreprj] at hc
    have hdc : dot (Tj.v d) (Tj.v c) = 0 := by rw [dot_comm]; exact orth_off (P.equilateral j) hcd
    rw [hdc, Tj.unit_vertices d] at hc
    simpa using hc
  let ε : ℝ := min (α / 2) (min (β / 2) (min (γ / 2) (δ / 2)))
  have hε : 0 < ε := by
    have h1 : 0 < α / 2 := by linarith
    have h2 : 0 < β / 2 := by linarith
    have h3 : 0 < γ / 2 := by linarith
    have h4 : 0 < δ / 2 := by linarith
    exact lt_min h1 (lt_min h2 (lt_min h3 h4))
  let y : Vec3 := fun t => (negBasis 0) t + (negBasis 1) t
  let x : Vec3 := fun t => (basisVec 2) t + ε * y t
  have bump (v : Vec3) (hapex : dot v (negBasis 0) = 0 ∨ dot v (negBasis 1) = 0)
      (hbase : 0 < dot v (basisVec 2)) (hcoord : |v 0| ≤ 1) (hcoord1 : |v 1| ≤ 1)
      (hεle : ε ≤ dot v (basisVec 2) / 2) : 0 < dot v x := by
    have hid := dot_lin v (basisVec 2) y ε
    have hxeq : x = fun t => (basisVec 2) t + ε * y t := rfl
    have hy : dot v y = dot v (negBasis 0) + dot v (negBasis 1) := by
      have hyfun : y = fun t => 1 * (negBasis 0) t + 1 * (negBasis 1) t := by
        funext t; simp [y]
      have hc := dot_comb2 v (negBasis 0) (negBasis 1) 1 1
      rw [← hyfun] at hc
      simpa using hc
    rw [hxeq, hid, hy]
    rcases hapex with h0 | h1
    · have hother : dot v (negBasis 1) = -v 1 := by simp [negBasis, basisVec, dot]
      rw [h0, hother]
      have hv : v 1 ≤ 1 := le_trans (le_abs_self _) hcoord1
      have hneg : ε * (-v 1) ≥ -ε := by nlinarith
      linarith
    · have hother : dot v (negBasis 0) = -v 0 := by simp [negBasis, basisVec, dot]
      rw [h1, hother]
      have hv : v 0 ≤ 1 := le_trans (le_abs_self _) hcoord
      have hneg : ε * (-v 0) ≥ -ε := by nlinarith
      linarith
  have hda : 0 < dot (Ti.v a) x :=
    bump (Ti.v a) (Or.inl horth_a) (by linarith [hde_a])
      (coord_abs_le_one (Ti.unit_vertices a) 0)
      (coord_abs_le_one (Ti.unit_vertices a) 1) (by rw [hde_a]; exact min_le_left _ _)
  have hdb : 0 < dot (Ti.v b) x :=
    bump (Ti.v b) (Or.inl horth_b) (by linarith [hde_b])
      (coord_abs_le_one (Ti.unit_vertices b) 0)
      (coord_abs_le_one (Ti.unit_vertices b) 1)
      (by rw [hde_b]; exact le_trans (min_le_right _ _) (min_le_left _ _))
  have hdc : 0 < dot (Tj.v c) x :=
    bump (Tj.v c) (Or.inr horth_c) (by linarith [hde_c])
      (coord_abs_le_one (Tj.unit_vertices c) 0)
      (coord_abs_le_one (Tj.unit_vertices c) 1)
      (by rw [hde_c]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hdd : 0 < dot (Tj.v d) x :=
    bump (Tj.v d) (Or.inr horth_d) (by linarith [hde_d])
      (coord_abs_le_one (Tj.unit_vertices d) 0)
      (coord_abs_le_one (Tj.unit_vertices d) 1)
      (by rw [hde_d]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hdapi : 0 < dot (Ti.v ki) x := by
    rw [hki]
    have : dot (negBasis 0) x = ε := by simp [x, y, negBasis, basisVec, dot]
    linarith
  have hdapj : 0 < dot (Tj.v kj) x := by
    rw [hkj]
    have : dot (negBasis 1) x = ε := by simp [x, y, negBasis, basisVec, dot]
    linarith
  obtain ⟨ka, _, _, hcoveri⟩ := third_of_ne a b hab
  have hkaeq : ka = ki := by
    rcases hcoveri ki with h | h | h
    · exact absurd h hai
    · exact absurd h hbi
    · exact h.symm
  obtain ⟨kc, _, _, hcoverj⟩ := third_of_ne c d hcd
  have hkceq : kc = kj := by
    rcases hcoverj kj with h | h | h
    · exact absurd h hcj
    · exact absurd h hdj
    · exact h.symm
  have hxi : x ∈ openCone Ti := by
    rw [mem_openCone_iff (P.equilateral i)]
    intro m
    rcases hcoveri m with hm | hm | hm
    · rw [hm]; exact hda
    · rw [hm]; exact hdb
    · rw [hm, hkaeq]; exact hdapi
  have hxj : x ∈ openCone Tj := by
    rw [mem_openCone_iff (P.equilateral j)]
    intro m
    rcases hcoverj m with hm | hm | hm
    · rw [hm]; exact hdc
    · rw [hm]; exact hdd
    · rw [hm, hkceq]; exact hdapj
  exact Set.disjoint_left.mp (openCone_of_packing_disjoint P hij) hxi hxj

end N8

end

end SphereTriangles
