/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.Bridge5
/-! Far -> Euler bridge, part 6: triangle centres, the far/model frame map `Q` (an involution preserving dot
products), and how centres move under rotations. Used by `AC/Bridge7.lean` (D₃ reduction and the end-to-end
statement `chainInput_of_claim_dom`). -/
namespace N5Pilot.AC
open N5Pilot N5Pilot.Geom SphereTriangles
noncomputable section

/-- centre of a triangle with edge cosine -1/8 -/
def cenT (T : SphericalTriangle) : Vec3 := (2 / 3 : ℝ) • vsumT T

lemma vsumT_eq (T : SphericalTriangle) : vsumT T = (3 / 2 : ℝ) • cenT T := by
  funext i; simp only [cenT, Pi.smul_apply, smul_eq_mul]; ring

lemma ofVec_cenT (T : SphericalTriangle) : ofVec (cenT T) = smul (2 / 3) (vsum (fun p => ofVec (T.v p))) := by
  simp [ofVec, cenT, vsumT, vsum, Geom.vadd, smul]

lemma cenT_unit (T : SphericalTriangle) (hT : T.IsEquilateralWithEdgeCos (-1 / 8)) :
    SphereTriangles.dot (cenT T) (cenT T) = 1 := by
  rw [← dot_ofVec, ofVec_cenT]
  have := vsum_sq (tri3_of T hT)
  simp only [Geom.dot, smul] at this ⊢; linear_combination (4 / 9 : ℝ) * this

lemma ofVec_cenT_triMap (M : RotV) (T : SphericalTriangle) :
    ofVec (cenT (triMap M T)) = M.app (ofVec (cenT T)) := by
  rw [ofVec_cenT, ofVec_cenT, M.smul', ← vsum_map]
  simp only [triMap, ofVec_toVec]

lemma Qmap_Qmap (w : Vec3) : Qmap (Qmap w) = w := by
  have h := s3sq
  funext i; fin_cases i
  · simp [Qmap]; linear_combination (w 0 / 4) * h
  · simp [Qmap]; linear_combination (w 1 / 4) * h
  · simp [Qmap]

lemma dot_Qmap (a b : Vec3) : SphereTriangles.dot (Qmap a) (Qmap b) = SphereTriangles.dot a b := by
  have h := s3sq
  simp only [SphereTriangles.dot, Qmap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (a 0 * b 0 / 4 + a 1 * b 1 / 4) * h

lemma Qmap_N : Qmap Far.N = Far.N := by
  funext i; fin_cases i <;> simp [Qmap, Far.N]

lemma sdist_Qmap (a b : Vec3) : Far.sdist (Qmap a) (Qmap b) = Far.sdist a b := by
  unfold Far.sdist; rw [dot_Qmap]

lemma dot_cenT_triMap (M : RotV) (S T : SphericalTriangle) :
    SphereTriangles.dot (cenT (triMap M S)) (cenT (triMap M T)) = SphereTriangles.dot (cenT S) (cenT T) := by
  rw [← dot_ofVec, ofVec_cenT_triMap, ofVec_cenT_triMap, M.dot', dot_ofVec]

/-- the gauge triangle is centred at N -/
lemma cenT_gauge (T : SphericalTriangle) (h : ∀ p : Fin 3, T.v (p + 2) = toVec (vtx 0 p)) : cenT T = Far.N := by
  have h0 := h 1; have h1 := h 2; have h2 := h 0
  simp only [show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    show (0 : Fin 3) + 2 = 2 from rfl] at h0 h1 h2
  funext i
  simp only [cenT, vsumT, Pi.smul_apply, smul_eq_mul, h0, h1, h2]
  fin_cases i <;> simp [toVec, vtx, Far.N] <;> ring

end
end N5Pilot.AC
