/-
Lower equatorial quarters, once the four upper octants are present.
-/
import SphereTriangles.N8ClassThm

namespace SphereTriangles

open SphericalTriangle

noncomputable section

namespace N8

lemma closed_e2_z {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (he : ∃ k, T.v k = basisVec 2) {x : Vec3} (hx : x ∈ closedCone T) : 0 ≤ x 2 := by
  obtain ⟨k, hk⟩ := he
  rw [mem_closedCone_iff hT] at hx
  have h := hx k
  rw [hk] at h
  simpa [basis_coord] using h

lemma lower_vertex_z (P : EightTrianglePacking 0) (i0 i1 i2 i3 i : Fin 8)
    (h0 : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (h1 : HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0))
    (h2 : HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1))
    (h3 : HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0))
    (hne0 : i ≠ i0) (hne1 : i ≠ i1) (hne2 : i ≠ i2) (hne3 : i ≠ i3) (k : Fin 3) :
    ((P.triangles i).v k) 2 ≤ 0 := by
  let T := P.triangles i
  let s : Vec3 := T.v 0 + T.v 1 + T.v 2
  have hstep : ∀ ε : ℝ, 0 < ε → (T.v k + ε • s) 2 ≤ 0 := by
    intro ε hε
    exact other_open_z_nonpos P i0 i1 i2 i3 i h0 h1 h2 h3 hne0 hne1 hne2 hne3
      (vertex_add_smul_mem_openCone T k hε)
  have hlin : ∀ ε : ℝ, 0 < ε → (T.v k) 2 + ε * s 2 ≤ 0 := by
    intro ε hε
    have h := hstep ε hε
    have hs : (T.v k + ε • s) 2 = (T.v k) 2 + ε * s 2 := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  exact le_zero_of_forall_eps hlin

/-- Five distinct unit vectors in the equator. -/
def eqCand (i : Fin 5) : Vec3 :=
  match i with
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![(3 : ℝ) / 5, 4 / 5, 0]
  | 3 => ![(4 : ℝ) / 5, 3 / 5, 0]
  | 4 => ![(5 : ℝ) / 13, 12 / 13, 0]

lemma eqCand_unit (i : Fin 5) : dot (eqCand i) (eqCand i) = 1 := by
  fin_cases i <;> simp [eqCand, dot, Matrix.vecHead, Matrix.vecTail] <;> norm_num

lemma eqCand_z (i : Fin 5) : (eqCand i) 2 = 0 := by
  fin_cases i <;> simp [eqCand]

lemma eqCand_ne : ∀ i j : Fin 5, i ≠ j → eqCand i ≠ eqCand j := by
  intro i j hij h
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h1
  · exact hij rfl
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · exact hij rfl
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · exact hij rfl
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · exact hij rfl

lemma card_compl4 {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Finset.univ.filter (fun i : Fin 8 => i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d)).card = 4 := by
  have hS : ({a, b, c, d} : Finset (Fin 8)).card = 4 := by
    have ha : a ∉ ({b, c, d} : Finset _) := by
      simp [Finset.mem_insert, Finset.mem_singleton, hab, hac, had]
    have hb : b ∉ ({c, d} : Finset _) := by
      simp [Finset.mem_insert, Finset.mem_singleton, hbc, hbd]
    have hc : c ∉ ({d} : Finset _) := by
      simp [Finset.mem_singleton, hcd]
    rw [Finset.card_insert_of_not_mem ha, Finset.card_insert_of_not_mem hb,
      Finset.card_insert_of_not_mem hc, Finset.card_singleton]
  have hdiff : (Finset.univ \ ({a, b, c, d} : Finset (Fin 8))).card =
      Finset.univ.card - ({a, b, c, d} : Finset (Fin 8)).card :=
    Finset.card_sdiff (Finset.subset_univ _)
  have hfil : Finset.univ.filter (fun i : Fin 8 => i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d) =
      Finset.univ \ ({a, b, c, d} : Finset (Fin 8)) := by
    ext i
    simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  rw [hfil, hdiff, hS]
  simp

lemma upper_idx_ne_01 (P : EightTrianglePacking 0) {i0 i1 : Fin 8}
    (h0 : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (h1 : HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0)) : i0 ≠ i1 := by
  intro h
  subst h
  obtain ⟨k, hk⟩ := h0.2.1
  rcases h1.1 k with hv | hv | hv
  · have := congr_fun (hk.symm.trans hv) 0; simp [basisVec] at this
  · have := congr_fun (hk.symm.trans hv) 0; simp [basisVec] at this
  · have := congr_fun (hk.symm.trans hv) 0; simp [basisVec, negBasis] at this
    norm_num at this

lemma upper_idx_ne_02 (P : EightTrianglePacking 0) {i0 i2 : Fin 8}
    (h0 : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (h2 : HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1)) : i0 ≠ i2 := by
  intro h
  subst h
  obtain ⟨k, hk⟩ := h0.2.1
  rcases h2.1 k with hv | hv | hv
  · have := congr_fun (hk.symm.trans hv) 0; simp [basisVec] at this
  · have := congr_fun (hk.symm.trans hv) 0; simp [basisVec, negBasis] at this
    norm_num at this
  · have := congr_fun (hk.symm.trans hv) 0; simp [basisVec, negBasis] at this

lemma upper_idx_ne_03 (P : EightTrianglePacking 0) {i0 i3 : Fin 8}
    (h0 : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (h3 : HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0)) : i0 ≠ i3 := by
  intro h
  subst h
  obtain ⟨k, hk⟩ := h0.2.2.1
  rcases h3.1 k with hv | hv | hv
  · have := congr_fun (hk.symm.trans hv) 1; simp [basisVec] at this
  · have := congr_fun (hk.symm.trans hv) 1; simp [basisVec, negBasis] at this
    norm_num at this
  · have := congr_fun (hk.symm.trans hv) 1; simp [basisVec] at this

lemma upper_idx_ne_12 (P : EightTrianglePacking 0) {i1 i2 : Fin 8}
    (h1 : HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0))
    (h2 : HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1)) : i1 ≠ i2 := by
  intro h
  subst h
  obtain ⟨k, hk⟩ := h1.2.2.1
  rcases h2.1 k with hv | hv | hv
  · have := congr_fun (hk.symm.trans hv) 1; simp [basisVec] at this
  · have := congr_fun (hk.symm.trans hv) 1; simp [basisVec, negBasis] at this
  · have := congr_fun (hk.symm.trans hv) 1; simp [basisVec, negBasis] at this
    norm_num at this

lemma upper_idx_ne_13 (P : EightTrianglePacking 0) {i1 i3 : Fin 8}
    (h1 : HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0))
    (h3 : HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0)) : i1 ≠ i3 := by
  intro h
  subst h
  obtain ⟨k, hk⟩ := h1.2.2.1
  rcases h3.1 k with hv | hv | hv
  · have := congr_fun (hk.symm.trans hv) 1; simp [basisVec] at this
  · have := congr_fun (hk.symm.trans hv) 1; simp [basisVec, negBasis] at this
    norm_num at this
  · have := congr_fun (hk.symm.trans hv) 1; simp [basisVec] at this

lemma upper_idx_ne_23 (P : EightTrianglePacking 0) {i2 i3 : Fin 8}
    (h2 : HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1))
    (h3 : HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0)) : i2 ≠ i3 := by
  intro h
  subst h
  obtain ⟨k, hk⟩ := h2.2.2.1
  rcases h3.1 k with hv | hv | hv
  · have := congr_fun (hk.symm.trans hv) 0; simp [basisVec, negBasis] at this
  · have := congr_fun (hk.symm.trans hv) 0; simp [basisVec, negBasis] at this
  · have := congr_fun (hk.symm.trans hv) 0; simp [basisVec, negBasis] at this
    norm_num at this

end N8

end

end SphereTriangles
