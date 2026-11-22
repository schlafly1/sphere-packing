/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.Bridge3
import N5Pilot.SP.Relabel
import N5Pilot.SP.FarCoords
/-! Far -> Euler bridge, part 4: from a packing at θ* (edge cosine -1/8) together with the far search's collar
output, stated in the far search's own coordinates `xf = (t₁, ψ₁, …, t₄, ψ₄)`, to the inputs of `n5_chain`
(after a cyclic relabeling of the vertices of each triangle).

Frames. The far search places T₀ at N with the spin fixed, and Tᵢ at `Far.cen tᵢ ψᵢ`. The Euler model's frame is
the image under `Q = Rz(30°)·diag(1, -1, 1)` (`Qmap`): `Q (Far.cen t ψ) = cen(t, 30° - ψ)`, and `Q` sends the far
reference triangle T₀ (vertex azimuths 0°, 120°, 240°) to the model N triangle `vtx 0` (azimuths 30°, 150°, 270°).
`Q` reverses orientation, so the packing `P` below is the image under `Q` of the packing in the far frame, with
vertex order reversed (a mirror image of a packing is a packing; the far search's claims cover every packing).
Far labels → model labels: T₀ → N (0), T₁ → E₀ (2), T₂ → E₂ (4), T₃ → E₁ (3), T₄ → S (1). -/
namespace N5Pilot.AC
open N5Pilot N5Pilot.Geom SphereTriangles
noncomputable section

def ofVec (w : Vec3) : V3 ℝ := ⟨w 0, w 1, w 2⟩
lemma toVec_ofVec (w : Vec3) : toVec (ofVec w) = w := by funext i; fin_cases i <;> rfl
lemma dot_ofVec (a b : Vec3) : Geom.dot (ofVec a) (ofVec b) = SphereTriangles.dot a b := by
  simp [Geom.dot, ofVec, SphereTriangles.dot]
lemma det_ofVec (a b c : Vec3) :
    Geom.dot (Geom.cross (ofVec a) (ofVec b)) (ofVec c) = SphereTriangles.det3 a b c := by
  simp [Geom.dot, Geom.cross, ofVec, SphereTriangles.det3, SphereTriangles.dot, SphereTriangles.cross]

lemma tri3_of (T : SphericalTriangle) (h : T.IsEquilateralWithEdgeCos (-1 / 8)) :
    Tri3 (fun p => ofVec (T.v p)) :=
  ⟨fun p => by simp only [dot_ofVec, T.unit_vertices], by simp only [dot_ofVec]; exact h.1,
   by simp only [dot_ofVec]; exact h.2.1, by simp only [dot_ofVec]; exact h.2.2,
   by simp only [det_ofVec]; exact T.pos_oriented⟩

/-- vertex sum (= (3/2) · centre for edge cosine -1/8) -/
def vsumT (T : SphericalTriangle) : Vec3 := fun i => T.v 0 i + T.v 1 i + T.v 2 i
/-- `Q = Rz(30°) · diag(1, -1, 1)`: far frame → Euler-model frame -/
def Qmap (w : Vec3) : Vec3 := ![Real.sqrt 3 / 2 * w 0 + 1 / 2 * w 1, 1 / 2 * w 0 - Real.sqrt 3 / 2 * w 1, w 2]
/-- the far search's collar centre `C_SYM = (90, 30, 90, 150, 90, 270, 180, 0)°` -/
def cSym : Fin 8 → ℝ := ![degA 90, degA 30, degA 90, degA 150, degA 90, degA 270, degA 180, 0]

lemma Qmap_cen (t ψ : ℝ) : ofVec (Qmap (Far.cen t ψ)) = farC t (Real.pi / 6 - ψ) := by
  simp only [ofVec, Qmap, Far.cen, farC, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_six, Real.sin_pi_div_six,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, V3.mk.injEq]
  refine ⟨by ring, by ring, trivial⟩

lemma vsum_of (T : SphericalTriangle) (w : Vec3) (h : vsumT T = (3 / 2 : ℝ) • w) :
    vsum (fun p => ofVec (T.v p)) = smul (3 / 2) (ofVec w) := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp only [vsumT, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  simp only [vsum, Geom.vadd, smul, ofVec, V3.mk.injEq]; exact ⟨h0, h1, h2⟩

lemma axis1 (v : V3 ℝ) : axis 1 v = v := by rcases v; simp [axis]
lemma axisT1 (v : V3 ℝ) : axisT 1 v = v := by rcases v; simp [axisT, axis]
lemma axis2 (v : V3 ℝ) : axis 2 v = Rz 0 v := by rcases v; simp [axis, Rz]
lemma axis3 (v : V3 ℝ) : axis 3 v = Rz (2 * Real.pi / 3) v := by
  rcases v; simp only [axis, Rz, cos_2pi3, sin_2pi3, V3.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
lemma axis4 (v : V3 ℝ) : axis 4 v = Rz (-(2 * Real.pi / 3)) v := by
  rcases v; simp only [axis, Rz, Real.cos_neg, Real.sin_neg, cos_2pi3, sin_2pi3, V3.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

lemma axisT_vtx (n : ℕ) (hn : n = 2 ∨ n = 3 ∨ n = 4) (p : Fin 3) : axisT n (vtx n p) = vtx 2 p := by
  have h := s3sq
  rcases hn with rfl | rfl | rfl <;> fin_cases p <;>
    simp only [axisT, axis, vtx, V3.mk.injEq, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    refine ⟨?_, ?_, ?_⟩ <;> linarith [h]

lemma poseMatchN (T : SphericalTriangle) (k : Fin 3) (x : ℕ → ℝ)
    (hT : ∀ p : Fin 3, T.v (p + k) = toVec (vtx 0 p)) : PoseMatches (T.rot k) x 0 := by
  intro p; rw [SphericalTriangle.rot_v, hT, poseR, if_pos rfl]

lemma poseMatchS (T : SphericalTriangle) (k : Fin 3) (x : ℕ → ℝ)
    (hT : ∀ p : Fin 3, ofVec (T.v (p + k)) = Rz (x 0) (Ry (x 1) (Rx (x 2) (vtx 1 p)))) :
    PoseMatches (T.rot k) x 1 := by
  intro p
  have ho : offTab.getD 1 0 = 0 := rfl
  rw [SphericalTriangle.rot_v, poseR, if_neg one_ne_zero, ho, axis1, axisT1, ← hT, toVec_ofVec]

lemma poseMatchE (T : SphericalTriangle) (k : Fin 3) (x : ℕ → ℝ) (n : ℕ) (hn : n = 2 ∨ n = 3 ∨ n = 4) (Ψ : ℝ)
    (hax : ∀ v, axis n v = Rz Ψ v)
    (hT : ∀ p : Fin 3, ofVec (T.v (p + k)) = Rz Ψ (Rz (x (offTab.getD n 0)) (Ry (x (offTab.getD n 0 + 1))
      (Rx (x (offTab.getD n 0 + 2)) (vtx 2 p))))) :
    PoseMatches (T.rot k) x n := by
  intro p
  have hn0 : n ≠ 0 := by omega
  rw [SphericalTriangle.rot_v, poseR, if_neg hn0, hax, axisT_vtx n hn p, ← hT, toVec_ofVec]

/-- **What the far search delivers, in its own coordinates** (for a packing `P` already in the model frame, i.e. the
`Q`-image of the far-frame packing): a labeling `σ` (far label i ↦ triangle of `P`), and `xf : Fin 8 → ℝ` with
* gauge: T₀ is the model N triangle up to a cyclic relabeling of its vertices (centre N, spin fixed);
* centres: the vertex sum of Tᵢ is (3/2) · Q (Far.centre xf i), i.e. Tᵢ is centred at `Q (Far.cen tᵢ ψᵢ)`;
* collar: |xf j - C_SYM j| ≤ 6° for the first seven coordinates (ψ₄ is free).
The canonical labeling `Far.Normalized xf` is what the far search uses to reach the collar; it is not needed here. -/
def FarCollarFar {c : ℝ} (P : FiveTrianglePacking c) : Prop :=
  ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧ ∃ xf : Fin 8 → ℝ,
    (∃ k : Fin 3, ∀ p : Fin 3, (P.triangles (σ 0)).v (p + k) = toVec (vtx 0 p)) ∧
    (∀ i : Fin 5, vsumT (P.triangles (σ i)) = (3 / 2 : ℝ) • Qmap (Far.centre xf i)) ∧
    ∀ j : Fin 8, (j : ℕ) < 7 → |xf j - cSym j| ≤ degA 6

/-- the inputs of `n5_chain` (identical to `FarCollarOutput` in `AC/Chain.lean`) -/
def ChainInput {c : ℝ} (P : FiveTrianglePacking c) : Prop :=
  ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧ ∃ x : ℕ → ℝ, (∀ n : Fin 5, PoseMatches (P.triangles (σ n)) x n) ∧
    |x 0| ≤ Real.pi / 2 ∧ (∀ i ∈ [1, 2, 3, 4, 6, 7, 9, 10], |x i| ≤ degA 6) ∧ ∀ i ∈ [5, 8, 11], |x i| ≤ Real.pi / 3

lemma collar_abs {u q d : ℝ} (h : |u - degA q| ≤ d) (v : ℝ) (hv : v = degA q - u ∨ v = u - degA q) : |v| ≤ d := by
  rcases hv with rfl | rfl
  · rw [abs_sub_comm]; exact h
  · exact h

/-- **Far → Euler bridge.** -/
theorem chainInput_of_far (P : FiveTrianglePacking (-1 / 8)) (h : FarCollarFar P) :
    ∃ ks : Fin 5 → Fin 3, ChainInput (P.relabel ks) := by
  obtain ⟨σ, hσ, xf, ⟨k0, hN⟩, hc, hcol⟩ := h
  have hT : ∀ i, Tri3 (fun p => ofVec ((P.triangles (σ i)).v p)) := fun i => tri3_of _ (P.equilateral _)
  have hs : ∀ i : Fin 5, vsum (fun p => ofVec ((P.triangles (σ i)).v p)) =
      smul (3 / 2) (ofVec (Qmap (Far.centre xf i))) := fun i => vsum_of _ _ (hc i)
  have hs1 := hs 1
  rw [show Far.centre xf 1 = Far.cen (xf 0) (xf 1) from rfl, Qmap_cen] at hs1
  obtain ⟨k1, c1, hc1, e1⟩ := poseE (hT 1) 0 _ _ hs1
  have hs2 := hs 2
  rw [show Far.centre xf 2 = Far.cen (xf 2) (xf 3) from rfl, Qmap_cen] at hs2
  obtain ⟨k2, c2, hc2, e2⟩ := poseE (hT 2) (-(2 * Real.pi / 3)) _ _ hs2
  have hs3 := hs 3
  rw [show Far.centre xf 3 = Far.cen (xf 4) (xf 5) from rfl, Qmap_cen, ← farC_periodic] at hs3
  obtain ⟨k3, c3, hc3, e3⟩ := poseE (hT 3) (2 * Real.pi / 3) _ _ hs3
  have hs4 := hs 4
  rw [show Far.centre xf 4 = Far.cen (xf 6) (xf 7) from rfl, Qmap_cen] at hs4
  have hb4 : |xf 6 - Real.pi| ≤ degA 6 := by
    have := hcol 6 (by decide)
    rwa [show cSym 6 = Real.pi by show degA 180 = Real.pi; unfold degA; ring] at this
  obtain ⟨k4, aS, bS, cS, haS, hbS, hcS, e4⟩ := poseS (hT 4) _ _ hs4 hb4
  let x : ℕ → ℝ := fun i => [aS, bS, cS, Real.pi / 6 - xf 1 - 0, xf 0 - Real.pi / 2, c1,
    Real.pi / 6 - xf 5 + 2 * Real.pi - 2 * Real.pi / 3, xf 4 - Real.pi / 2, c3,
    Real.pi / 6 - xf 3 - -(2 * Real.pi / 3), xf 2 - Real.pi / 2, c2].getD i 0
  let kf : Fin 5 → Fin 3 := ![k0, k1, k2, k3, k4]
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
  let ks : Fin 5 → Fin 3 := fun j => kf (e.symm j)
  have hks : ∀ i, ks (σ i) = kf i := fun i => by
    simp only [ks]; congr 1; exact e.symm_apply_apply i
  let fi : Fin 5 → Fin 5 := ![0, 4, 1, 3, 2]
  have hfi : Function.Injective fi := by decide
  refine ⟨ks, fun n => σ (fi n), hσ.comp hfi, x, ?_, ?_, ?_, ?_⟩
  · intro n
    fin_cases n
    · show PoseMatches ((P.triangles (σ 0)).rot (ks (σ 0))) x 0
      rw [hks]; exact poseMatchN _ _ x hN
    · show PoseMatches ((P.triangles (σ 4)).rot (ks (σ 4))) x 1
      rw [hks]; exact poseMatchS _ _ x e4
    · show PoseMatches ((P.triangles (σ 1)).rot (ks (σ 1))) x 2
      rw [hks]; exact poseMatchE _ _ x 2 (by omega) 0 axis2 e1
    · show PoseMatches ((P.triangles (σ 3)).rot (ks (σ 3))) x 3
      rw [hks]; exact poseMatchE _ _ x 3 (by omega) _ axis3 e3
    · show PoseMatches ((P.triangles (σ 2)).rot (ks (σ 2))) x 4
      rw [hks]; exact poseMatchE _ _ x 4 (by omega) _ axis4 e2
  · exact haS
  · intro i hi
    have c1' : cSym 1 = degA 30 := rfl
    have c0' : cSym 0 = degA 90 := rfl
    have c2' : cSym 2 = degA 90 := rfl
    have c3' : cSym 3 = degA 150 := rfl
    have c4' : cSym 4 = degA 90 := rfl
    have c5' : cSym 5 = degA 270 := rfl
    have h0 := hcol 0 (by decide); have h1 := hcol 1 (by decide); have h2 := hcol 2 (by decide)
    have h3 := hcol 3 (by decide); have h4 := hcol 4 (by decide); have h5 := hcol 5 (by decide)
    rw [c0'] at h0; rw [c1'] at h1; rw [c2'] at h2; rw [c3'] at h3; rw [c4'] at h4; rw [c5'] at h5
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hbS
    · exact hcS
    · exact collar_abs h1 _ (Or.inl (by show Real.pi / 6 - xf 1 - 0 = _; unfold degA; ring))
    · exact collar_abs h0 _ (Or.inr (by show xf 0 - Real.pi / 2 = _; unfold degA; ring))
    · exact collar_abs h5 _ (Or.inl (by show Real.pi / 6 - xf 5 + 2 * Real.pi - 2 * Real.pi / 3 = _; unfold degA; ring))
    · exact collar_abs h4 _ (Or.inr (by show xf 4 - Real.pi / 2 = _; unfold degA; ring))
    · exact collar_abs h3 _ (Or.inl (by show Real.pi / 6 - xf 3 - -(2 * Real.pi / 3) = _; unfold degA; ring))
    · exact collar_abs h2 _ (Or.inr (by show xf 2 - Real.pi / 2 = _; unfold degA; ring))
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact hc1
    · exact hc3
    · exact hc2

#print axioms chainInput_of_far
end
end N5Pilot.AC
