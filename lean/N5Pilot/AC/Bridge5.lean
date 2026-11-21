/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.Bridge4
import N5Pilot.SP.Labeling
/-! Far -> Euler bridge, part 5: the rotation gauge. Rotating a packing gives a packing, and every equilateral
triangle with edge cosine -1/8 can be rotated onto the model N triangle `vtx 0` (up to a cyclic relabeling). -/
namespace N5Pilot.AC
open N5Pilot N5Pilot.Geom SphereTriangles
noncomputable section

lemma ofVec_toVec (v : V3 ℝ) : ofVec (toVec v) = v := by rcases v; rfl
lemma ofVec_cross (a b : Vec3) : ofVec (SphereTriangles.cross a b) = Geom.cross (ofVec a) (ofVec b) := by
  simp [ofVec, SphereTriangles.cross, Geom.cross]

/-- image of a triangle under a rotation -/
def triMap (M : RotV) (T : SphericalTriangle) : SphericalTriangle where
  v p := toVec (M.app (ofVec (T.v p)))
  unit_vertices p := by rw [dot_toVec, M.dot', dot_ofVec, T.unit_vertices]
  pos_oriented := by
    show SphereTriangles.dot (SphereTriangles.cross _ _) _ > 0
    rw [cross_toVec, dot_toVec, M.cross', M.dot', det_ofVec]; exact T.pos_oriented

lemma triMap_edgeNormal (M : RotV) (T : SphericalTriangle) (k : Fin 3) :
    (triMap M T).edgeNormal k = toVec (M.app (ofVec (T.edgeNormal k))) := by
  fin_cases k <;>
    simp only [SphericalTriangle.edgeNormal, triMap, cross_toVec, M.cross', ofVec_cross] <;> rfl

lemma dot_toVec_inv (M Minv : RotV) (hinv : ∀ v, M.app (Minv.app v) = v) (n y : Vec3) :
    SphereTriangles.dot (toVec (M.app (ofVec n))) y = SphereTriangles.dot n (toVec (Minv.app (ofVec y))) := by
  conv_lhs => rw [← toVec_ofVec y, ← hinv (ofVec y)]
  rw [dot_toVec, M.dot', ← dot_toVec, toVec_ofVec]

lemma triMap_equilateral (M : RotV) {T : SphericalTriangle} {c : ℝ} (h : T.IsEquilateralWithEdgeCos c) :
    (triMap M T).IsEquilateralWithEdgeCos c := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp only [triMap, dot_toVec, M.dot', dot_ofVec] <;> assumption

lemma mem_openInterior_triMap (M Minv : RotV) (hinv : ∀ v, M.app (Minv.app v) = v) (T : SphericalTriangle)
    {y : Vec3} (hy : y ∈ (triMap M T).openInterior) : toVec (Minv.app (ofVec y)) ∈ T.openInterior := by
  obtain ⟨hu, he⟩ := hy
  refine ⟨?_, fun k => ?_⟩
  · show SphereTriangles.dot _ _ = 1
    rw [dot_toVec, Minv.dot', dot_ofVec]; exact hu
  · have := he k
    rwa [triMap_edgeNormal, dot_toVec_inv M Minv hinv] at this

/-- a rotated packing -/
def packMap {c : ℝ} (M Minv : RotV) (hinv : ∀ v, M.app (Minv.app v) = v) (P : FiveTrianglePacking c) :
    FiveTrianglePacking c where
  triangles i := triMap M (P.triangles i)
  equilateral i := triMap_equilateral M (P.equilateral i)
  pairwise_disjoint i j hij := by
    rw [DisjointInteriors, Set.disjoint_left]
    intro y h1 h2
    exact Set.disjoint_left.1 (P.pairwise_disjoint i j hij) (mem_openInterior_triMap M Minv hinv _ h1)
      (mem_openInterior_triMap M Minv hinv _ h2)

lemma Ry_pi_vtx0 (q : Fin 3) : Ry Real.pi (vtx 0 q) = vtx 1 ((q + 2 : Fin 3) : ℕ) := by
  fin_cases q <;> simp [Ry, vtx, Real.cos_pi, Real.sin_pi] <;> norm_num

def ez' : V3 ℝ := ⟨0, 0, 1⟩
lemma farC_N (t φ : ℝ) : farC t φ = Rz φ (Ry t ez') := by
  simp only [farC, Rz, Ry, ez', V3.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

lemma vsum_sq {u : Fin 3 → V3 ℝ} (h : Tri3 u) : Geom.dot (vsum u) (vsum u) = 9 / 4 := by
  have e0 := h.unit 0; have e1 := h.unit 1; have e2 := h.unit 2
  have a := h.e01; have b := h.e12; have c := h.e20
  simp only [Geom.dot, vsum, Geom.vadd] at *
  linear_combination e0 + e1 + e2 + 2 * a + 2 * b + 2 * c

/-- spherical coordinates of a unit model vector -/
lemma farC_exists (w : V3 ℝ) (hw : Geom.dot w w = 1) : ∃ t φ, w = farC t φ := by
  obtain ⟨t, φ, -, -, e⟩ := Far.cen_exists (toVec w) (by rw [dot_toVec]; exact hw)
  refine ⟨t, φ, ?_⟩
  have := congrArg ofVec e
  rw [ofVec_toVec] at this; rw [this]; rfl

/-- **gauge**: a rotation (with a right inverse) taking `T` onto the N triangle, up to a cyclic relabeling -/
theorem gauge_exists (T : SphericalTriangle) (hT : T.IsEquilateralWithEdgeCos (-1 / 8)) :
    ∃ M Minv : RotV, (∀ v, M.app (Minv.app v) = v) ∧ ∀ p : Fin 3, (triMap M T).v (p + 2) = toVec (vtx 0 p) := by
  set u : Fin 3 → V3 ℝ := fun p => ofVec (T.v p)
  have hu : Tri3 u := tri3_of T hT
  have hc : Geom.dot (smul (2 / 3) (vsum u)) (smul (2 / 3) (vsum u)) = 1 := by
    have := vsum_sq hu; simp only [Geom.dot, smul] at this ⊢; linear_combination (4 / 9 : ℝ) * this
  obtain ⟨t, φ, hcf⟩ := farC_exists _ hc
  have hs : vsum u = smul (3 / 2) (farC t φ) := by
    have e : ∀ w : V3 ℝ, w = smul (3 / 2) (smul (2 / 3) w) := by
      intro w; rcases w with ⟨a, b, c⟩; simp only [smul, V3.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
    rw [← hcf]; exact e _
  let G : RotV := (RotV.ry Real.pi).comp ((RotV.ry (-t)).comp (RotV.rz (-φ)))
  have hG : ∀ v, G.app v = Ry Real.pi (Ry (-t) (Rz (-φ) v)) := fun v => rfl
  have hsw : vsum (fun p => G.app (u p)) = smul (3 / 2) mez := by
    rw [vsum_map, hs, G.smul', farC_N, hG, Rz_inv, Ry_inv]
    simp only [Ry, ez', mez, Real.cos_pi, Real.sin_pi]; simp
  obtain ⟨θ, hw⟩ := planarS' (hu.map G) hsw
  let M : RotV := (RotV.ry (-Real.pi)).comp ((RotV.rz (-θ)).comp G)
  let Minv : RotV := (RotV.rz φ).comp ((RotV.ry t).comp ((RotV.ry (-Real.pi)).comp
    ((RotV.rz θ).comp (RotV.ry Real.pi))))
  refine ⟨M, Minv, fun v => ?_, fun p => ?_⟩
  · show Ry (-Real.pi) (Rz (-θ) (Ry Real.pi (Ry (-t) (Rz (-φ) (Rz φ (Ry t (Ry (-Real.pi) (Rz θ (Ry Real.pi v)))))))))
      = v
    rw [Rz_inv, Ry_inv, Ry_inv', Rz_inv, Ry_inv]
  · show toVec (Ry (-Real.pi) (Rz (-θ) (G.app (u (p + 2))))) = _
    rw [hw (p + 2), Rz_inv]
    congr 1
    have e := Ry_pi_vtx0 p
    rw [← e, Ry_inv]

#print axioms packMap
#print axioms gauge_exists
end
end N5Pilot.AC
