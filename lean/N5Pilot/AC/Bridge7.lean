/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.Bridge6
import N5Pilot.SP.Labeling2
/-! Far -> Euler bridge, part 7: the D₃ reduction ψ₁ ∈ [0, π/3] (rotations by 120° about N and the mirror x ↦ -x,
which fix the N triangle as a set) and the end-to-end statement with the far search's root-box domain.

`Congr P P'`: P' is obtained from P by an isometry of ℝ³ (possibly improper) and a relabeling of the vertices of each
triangle (same triangle indices). -/
namespace N5Pilot.AC
open N5Pilot N5Pilot.Geom SphereTriangles
noncomputable section

def Congr {c : ℝ} (P P' : FiveTrianglePacking c) : Prop :=
  ∃ L : Vec3 → Vec3, (∀ a b, SphereTriangles.dot (L a) (L b) = SphereTriangles.dot a b) ∧
    ∀ i p, ∃ q, (P'.triangles i).v p = L ((P.triangles i).v q)

lemma Congr.refl {c : ℝ} (P : FiveTrianglePacking c) : Congr P P := ⟨id, fun _ _ => rfl, fun _ p => ⟨p, rfl⟩⟩
lemma Congr.trans {c : ℝ} {P Q R : FiveTrianglePacking c} (h1 : Congr P Q) (h2 : Congr Q R) : Congr P R := by
  obtain ⟨L1, d1, v1⟩ := h1; obtain ⟨L2, d2, v2⟩ := h2
  refine ⟨L2 ∘ L1, fun a b => by simp only [Function.comp, d2, d1], fun i p => ?_⟩
  obtain ⟨q, hq⟩ := v2 i p; obtain ⟨r, hr⟩ := v1 i q
  exact ⟨r, by rw [hq, hr]; rfl⟩
lemma Congr.packMap {c : ℝ} (M Minv : RotV) (hinv : ∀ v, M.app (Minv.app v) = v) (P : FiveTrianglePacking c) :
    Congr P (packMap M Minv hinv P) :=
  ⟨fun w => toVec (M.app (ofVec w)), fun a b => by rw [dot_toVec, M.dot', dot_ofVec], fun _ p => ⟨p, rfl⟩⟩
lemma Congr.relabel {c : ℝ} (P : FiveTrianglePacking c) (ks : Fin 5 → Fin 3) : Congr P (P.relabel ks) :=
  ⟨id, fun _ _ => rfl, fun i p => ⟨p + ks i, rfl⟩⟩

/-! ### the mirror x ↦ -x -/
def reflV (w : Vec3) : Vec3 := ![-w 0, w 1, w 2]
lemma dot_reflV (a b : Vec3) : SphereTriangles.dot (reflV a) (reflV b) = SphereTriangles.dot a b := by
  simp [SphereTriangles.dot, reflV]
lemma det3_reflV (a b c : Vec3) : det3 (reflV a) (reflV c) (reflV b) = det3 a b c := by
  simp [det3, SphereTriangles.dot, SphereTriangles.cross, reflV]; ring
lemma dot_comm' (u v : Vec3) : SphereTriangles.dot u v = SphereTriangles.dot v u := by
  unfold SphereTriangles.dot; ring

/-- mirror image of a triangle, vertex order reversed (0, 2, 1) to keep the orientation -/
def triRefl (T : SphericalTriangle) : SphericalTriangle where
  v p := reflV (T.v (-p))
  unit_vertices p := by rw [dot_reflV]; exact T.unit_vertices _
  pos_oriented := by
    show det3 (reflV (T.v 0)) (reflV (T.v 2)) (reflV (T.v 1)) > 0
    rw [det3_reflV]; exact T.pos_oriented

lemma triRefl_edge (T : SphericalTriangle) (k : Fin 3) (y : Vec3) :
    SphereTriangles.dot ((triRefl T).edgeNormal k) y = SphereTriangles.dot (T.edgeNormal (-k)) (reflV y) := by
  fin_cases k
  · show SphereTriangles.dot (SphereTriangles.cross (reflV (T.v 2)) (reflV (T.v 1))) y =
      SphereTriangles.dot (SphereTriangles.cross (T.v 1) (T.v 2)) (reflV y)
    simp [SphereTriangles.dot, SphereTriangles.cross, reflV]; ring
  · show SphereTriangles.dot (SphereTriangles.cross (reflV (T.v 1)) (reflV (T.v 0))) y =
      SphereTriangles.dot (SphereTriangles.cross (T.v 0) (T.v 1)) (reflV y)
    simp [SphereTriangles.dot, SphereTriangles.cross, reflV]; ring
  · show SphereTriangles.dot (SphereTriangles.cross (reflV (T.v 0)) (reflV (T.v 2))) y =
      SphereTriangles.dot (SphereTriangles.cross (T.v 2) (T.v 0)) (reflV y)
    simp [SphereTriangles.dot, SphereTriangles.cross, reflV]; ring

lemma mem_openInterior_triRefl (T : SphericalTriangle) {y : Vec3} (hy : y ∈ (triRefl T).openInterior) :
    reflV y ∈ T.openInterior := by
  obtain ⟨hu, he⟩ := hy
  refine ⟨?_, fun j => ?_⟩
  · show SphereTriangles.dot _ _ = 1; rw [dot_reflV]; exact hu
  · have := he (-j); rw [triRefl_edge, neg_neg] at this; exact this

lemma triRefl_equilateral {T : SphericalTriangle} {c : ℝ} (h : T.IsEquilateralWithEdgeCos c) :
    (triRefl T).IsEquilateralWithEdgeCos c := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · show SphereTriangles.dot (reflV (T.v 0)) (reflV (T.v 2)) = c; rw [dot_reflV, dot_comm']; exact h3
  · show SphereTriangles.dot (reflV (T.v 2)) (reflV (T.v 1)) = c; rw [dot_reflV, dot_comm']; exact h2
  · show SphereTriangles.dot (reflV (T.v 1)) (reflV (T.v 0)) = c; rw [dot_reflV, dot_comm']; exact h1

def packRefl {c : ℝ} (P : FiveTrianglePacking c) : FiveTrianglePacking c where
  triangles i := triRefl (P.triangles i)
  equilateral i := triRefl_equilateral (P.equilateral i)
  pairwise_disjoint i j hij := by
    rw [DisjointInteriors, Set.disjoint_left]
    intro y h1 h2
    exact Set.disjoint_left.1 (P.pairwise_disjoint i j hij) (mem_openInterior_triRefl _ h1)
      (mem_openInterior_triRefl _ h2)

lemma Congr.packRefl {c : ℝ} (P : FiveTrianglePacking c) : Congr P (packRefl P) :=
  ⟨reflV, dot_reflV, fun _ p => ⟨-p, rfl⟩⟩

lemma cenT_triRefl (T : SphericalTriangle) : cenT (triRefl T) = reflV (cenT T) := by
  funext i; fin_cases i <;>
    simp [cenT, vsumT, triRefl, reflV, show -(1 : Fin 3) = 2 from rfl, show -(2 : Fin 3) = 1 from rfl] <;> ring

/-! ### far-frame effect of the two symmetries -/
lemma rotQ (t ψ : ℝ) :
    Qmap (toVec (Rz (2 * Real.pi / 3) (ofVec (Qmap (Far.cen t ψ))))) = Far.cen t (ψ - 2 * Real.pi / 3) := by
  have h := s3sq
  funext i; fin_cases i <;>
    simp [Qmap, toVec, Rz, ofVec, Far.cen, Real.cos_sub, Real.sin_sub, cos_2pi3, sin_2pi3]
  · linear_combination (-(Real.sin t * Real.cos ψ) / 8 + Real.sqrt 3 * Real.sin t * Real.sin ψ / 8) * h
  · linear_combination (-(Real.sin t * Real.sin ψ) / 8 - Real.sqrt 3 * Real.sin t * Real.cos ψ / 8) * h

lemma reflQ (t ψ : ℝ) : Qmap (reflV (Qmap (Far.cen t ψ))) = Far.cen t (-ψ - 2 * Real.pi / 3) := by
  have h := s3sq
  funext i; fin_cases i <;>
    simp [Qmap, reflV, Far.cen, Real.cos_sub, Real.sin_sub, Real.cos_neg, Real.sin_neg, cos_2pi3, sin_2pi3]
  · linear_combination (-(Real.sin t * Real.cos ψ) / 4) * h
  · linear_combination (Real.sin t * Real.sin ψ / 4) * h

/-! ### the D₃ generators on the gauge triangle -/
lemma Rz120_vtx0 : Rz (2 * Real.pi / 3) (vtx 0 0) = vtx 0 1 ∧ Rz (2 * Real.pi / 3) (vtx 0 1) = vtx 0 2 ∧
    Rz (2 * Real.pi / 3) (vtx 0 2) = vtx 0 0 := by
  have h := s3sq
  simp only [Rz, vtx, cos_2pi3, sin_2pi3, V3.mk.injEq]
  refine ⟨⟨?_, ?_, trivial⟩, ⟨?_, ?_, trivial⟩, ⟨?_, ?_, trivial⟩⟩ <;> linarith [h]
lemma Rz_cyc0 (q : Fin 3) : Rz (2 * Real.pi / 3) (vtx 0 q) = vtx 0 ((q + 1 : Fin 3) : ℕ) := by
  obtain ⟨a, b, c⟩ := Rz120_vtx0
  fin_cases q
  · exact a
  · exact b
  · exact c
lemma reflV_vtx0 (q : Fin 3) : reflV (toVec (vtx 0 q)) = toVec (vtx 0 ((1 - q : Fin 3) : ℕ)) := by
  funext i; fin_cases q <;> fin_cases i <;> simp [reflV, toVec, vtx] <;> norm_num

def M3 : RotV := RotV.rz (2 * Real.pi / 3)
def M3inv : RotV := RotV.rz (-(2 * Real.pi / 3))
lemma M3_inv : ∀ v, M3.app (M3inv.app v) = v := fun v => Rz_inv' _ v
def packRot {c : ℝ} (P : FiveTrianglePacking c) : FiveTrianglePacking c := packMap M3 M3inv M3_inv P

def Gauge (T : SphericalTriangle) : Prop := ∃ k : Fin 3, ∀ p : Fin 3, T.v (p + k) = toVec (vtx 0 p)

lemma gauge_rot {T : SphericalTriangle} (h : Gauge T) : Gauge (triMap M3 T) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k - 1, fun p => ?_⟩
  have e := hk (p - 1)
  rw [show p - 1 + k = p + (k - 1) by abel] at e
  show toVec (Rz (2 * Real.pi / 3) (ofVec (T.v (p + (k - 1))))) = _
  rw [e, ofVec_toVec, Rz_cyc0, sub_add_cancel]

lemma gauge_refl {T : SphericalTriangle} (h : Gauge T) : Gauge (triRefl T) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨2 - k, fun p => ?_⟩
  have e := hk (-(p + (2 - k)) - k)
  rw [show -(p + (2 - k)) - k + k = -(p + (2 - k)) by abel] at e
  show reflV (T.v (-(p + (2 - k)))) = _
  rw [e, reflV_vtx0]
  have : ∀ p k : Fin 3, 1 - (-(p + (2 - k)) - k) = p := by decide
  rw [this]

lemma cenT_gauge' {T : SphericalTriangle} (h : Gauge T) : cenT T = Far.N := by
  obtain ⟨k, hk⟩ := h
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
  have hs : vsumT T = fun i => toVec (vtx 0 0) i + toVec (vtx 0 1) i + toVec (vtx 0 2) i := by
    funext i; simp only [vsumT]
    fin_cases k
    · simp only [Fin.zero_eta, add_zero] at h0 h1 h2; rw [h0, h1, h2]; simp
    · simp only [Fin.mk_one, show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl] at h0 h1 h2
      rw [h0, h1, h2]; simp; ring
    · simp only [Fin.reduceFinMk, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
        show (2 : Fin 3) + 2 = 1 from rfl] at h0 h1 h2
      rw [h0, h1, h2]; simp; ring
  funext i; simp only [cenT, hs, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [toVec, vtx, Far.N] <;> ring

/-- far-frame centres of a packing -/
def Cf {c : ℝ} (P : FiveTrianglePacking c) (i : Fin 5) : Vec3 := Qmap (cenT (P.triangles i))

/-- a packing in the gauge with a canonical order `σ`, and T_{σ 1} at far coordinates (t, ψ) -/
structure Good (P : FiveTrianglePacking (-1 / 8)) (σ : Fin 5 → Fin 5) (t ψ : ℝ) : Prop where
  gauge : Gauge (P.triangles (σ 0))
  canon : Far.CanonOrder (fun a b => Far.sdist (Cf P a) (Cf P b)) σ
  c1 : Cf P (σ 1) = Far.cen t ψ
  t0 : 0 ≤ t
  tpi : t ≤ Real.pi

lemma cenT_eq_of_Cf {c : ℝ} {P : FiveTrianglePacking c} {i : Fin 5} {w : Vec3} (h : Cf P i = w) :
    cenT (P.triangles i) = Qmap w := by rw [← h, Cf, Qmap_Qmap]

lemma good_rot {P : FiveTrianglePacking (-1 / 8)} {σ : Fin 5 → Fin 5} {t ψ : ℝ} (h : Good P σ t ψ) :
    Good (packRot P) σ t (ψ - 2 * Real.pi / 3) := by
  have hc : ∀ i, cenT ((packRot P).triangles i) = toVec (M3.app (ofVec (cenT (P.triangles i)))) := by
    intro i; rw [← ofVec_cenT_triMap, toVec_ofVec]; rfl
  refine ⟨gauge_rot h.gauge, ?_, ?_, h.t0, h.tpi⟩
  · have e : (fun a b => Far.sdist (Cf (packRot P) a) (Cf (packRot P) b)) =
        (fun a b => Far.sdist (Cf P a) (Cf P b)) := by
      funext a b; simp only [Cf, sdist_Qmap]; unfold Far.sdist
      rw [show (packRot P).triangles a = triMap M3 (P.triangles a) from rfl,
        show (packRot P).triangles b = triMap M3 (P.triangles b) from rfl, dot_cenT_triMap]
    rw [e]; exact h.canon
  · rw [Cf, hc, cenT_eq_of_Cf h.c1]; exact rotQ t ψ

lemma good_refl {P : FiveTrianglePacking (-1 / 8)} {σ : Fin 5 → Fin 5} {t ψ : ℝ} (h : Good P σ t ψ) :
    Good (packRefl P) σ t (-ψ - 2 * Real.pi / 3) := by
  refine ⟨gauge_refl h.gauge, ?_, ?_, h.t0, h.tpi⟩
  · have e : (fun a b => Far.sdist (Cf (packRefl P) a) (Cf (packRefl P) b)) =
        (fun a b => Far.sdist (Cf P a) (Cf P b)) := by
      funext a b; simp only [Cf, sdist_Qmap]; unfold Far.sdist
      rw [show (packRefl P).triangles a = triRefl (P.triangles a) from rfl,
        show (packRefl P).triangles b = triRefl (P.triangles b) from rfl, cenT_triRefl, cenT_triRefl, dot_reflV]
    rw [e]; exact h.canon
  · rw [Cf, show (packRefl P).triangles (σ 1) = triRefl (P.triangles (σ 1)) from rfl, cenT_triRefl,
      cenT_eq_of_Cf h.c1]
    exact reflQ t ψ

lemma good_shift {P : FiveTrianglePacking (-1 / 8)} {σ : Fin 5 → Fin 5} {t ψ : ℝ} (h : Good P σ t ψ) (n : ℤ) :
    Good P σ t (ψ - n * (2 * Real.pi)) :=
  ⟨h.gauge, h.canon, by rw [Far.cen_periodic]; exact h.c1, h.t0, h.tpi⟩

/-- **D₃ reduction**: some image of the packing under the symmetries of the gauge triangle has ψ₁ ∈ [0, π/3]. -/
theorem d3_reduce {P : FiveTrianglePacking (-1 / 8)} {σ : Fin 5 → Fin 5} {t ψ : ℝ} (h : Good P σ t ψ) :
    ∃ P' ψ', Congr P P' ∧ 0 ≤ ψ' ∧ ψ' ≤ Real.pi / 3 ∧ Good P' σ t ψ' := by
  have hp := Real.pi_pos
  -- step 1: ψ into [0, 2π/3) by rotations
  have step1 : ∃ P1 ψ1, Congr P P1 ∧ 0 ≤ ψ1 ∧ ψ1 < 2 * Real.pi / 3 ∧ Good P1 σ t ψ1 := by
    obtain ⟨n, h0, h1⟩ := Far.azimuth_reduce ψ
    have g := good_shift h n
    set ψ0 := ψ - n * (2 * Real.pi)
    rcases lt_or_ge ψ0 (2 * Real.pi / 3) with a | a
    · exact ⟨P, ψ0, Congr.refl P, h0, a, g⟩
    rcases lt_or_ge ψ0 (4 * Real.pi / 3) with b | b
    · exact ⟨packRot P, _, Congr.packMap _ _ _ P, by linarith, by linarith, good_rot g⟩
    · exact ⟨packRot (packRot P), _, (Congr.packMap _ _ _ P).trans (Congr.packMap _ _ _ _), by linarith,
        by linarith, good_rot (good_rot g)⟩
  obtain ⟨P1, ψ1, c1, a1, b1, g1⟩ := step1
  rcases le_or_gt ψ1 (Real.pi / 3) with a | a
  · exact ⟨P1, ψ1, c1, a1, a, g1⟩
  · -- mirror, shift by 2π, rotate once
    have g2 := good_shift (good_refl g1) (-1)
    have g3 := good_rot g2
    refine ⟨packRot (packRefl P1), _, c1.trans ((Congr.packRefl P1).trans (Congr.packMap _ _ _ _)), ?_, ?_, g3⟩
    · push_cast; linarith
    · push_cast; linarith

/-- **The far search's claim, with its root-box domain** (proved, from `FarSearchClaimRoot`, by the `native_decide` run
`N5Native.FullR1.far_root`). For a packing at
θ* in the model frame (= `Q`·far frame), with T_{σ 0} the N triangle (up to a cyclic relabeling) and far coordinates
`xf` of the centres: if `xf` is canonical (`Far.Normalized`) and in the search domain (colatitudes in [0, π],
ψ₁ ∈ [0, π/3], ψ₂, ψ₃, ψ₄ ∈ [0, 2π)), then `xf` lies in the 6° collar of `C_SYM`. The search's root box also
uses t ≥ 2r, t₁ ≤ π/2 and t₂, t₃ ≤ π − r, which hold for every packing (proved in `N5Pilot.AC.Root`, `root_facts`; t₁ ≤ π/2 is
`five_vectors_nonneg_dot`); they are not hypotheses here, so this claim is the search plus those root-box facts. -/
def FarSearchClaimDom : Prop :=
  ∀ (P : FiveTrianglePacking (-1 / 8)) (σ : Fin 5 → Fin 5) (xf : Fin 8 → ℝ), Function.Injective σ →
    (∃ k : Fin 3, ∀ p : Fin 3, (P.triangles (σ 0)).v (p + k) = toVec (vtx 0 p)) →
    (∀ i : Fin 5, vsumT (P.triangles (σ i)) = (3 / 2 : ℝ) • Qmap (Far.centre xf i)) →
    Far.Normalized xf → Far.FarDom xf → 0 ≤ xf 1 → xf 1 ≤ Real.pi / 3 →
    ∀ j : Fin 8, (j : ℕ) < 7 → |xf j - cSym j| ≤ degA 6

/-- **Every packing at θ\*, given the far search's claim, is congruent (rotation, possibly a mirror, and cyclic
vertex relabelings) to a packing satisfying the inputs of `n5_chain`.** -/
theorem chainInput_of_claim_dom (hF : FarSearchClaimDom) (P : FiveTrianglePacking (-1 / 8)) :
    ∃ P' : FiveTrianglePacking (-1 / 8), Congr P P' ∧ ChainInput P' := by
  -- canonical order
  let d : Fin 5 → Fin 5 → ℝ := fun a b => Far.sdist (cenT (P.triangles a)) (cenT (P.triangles b))
  have hu0 : ∀ i, SphereTriangles.dot (cenT (P.triangles i)) (cenT (P.triangles i)) = 1 :=
    fun i => cenT_unit _ (P.equilateral i)
  obtain ⟨hs, hd0⟩ := Far.sdist_hyps (fun i => cenT (P.triangles i)) hu0
  obtain ⟨σ, hσ⟩ := Far.exists_canonical_order d hs hd0
  -- rotation gauge
  obtain ⟨M, Minv, hinv, hg⟩ := gauge_exists (P.triangles (σ 0)) (P.equilateral _)
  set P1 := packMap M Minv hinv P
  have hCu : ∀ (Q : FiveTrianglePacking (-1 / 8)) i, SphereTriangles.dot (Cf Q i) (Cf Q i) = 1 := by
    intro Q i; simp only [Cf, dot_Qmap]; exact cenT_unit _ (Q.equilateral i)
  have hdC : (fun a b => Far.sdist (Cf P1 a) (Cf P1 b)) = d := by
    funext a b; simp only [Cf, d]; rw [sdist_Qmap]; unfold Far.sdist
    rw [show P1.triangles a = triMap M (P.triangles a) from rfl, show P1.triangles b = triMap M (P.triangles b) from rfl,
      dot_cenT_triMap]
  obtain ⟨t, ψ, ht0, htpi, -, -, hc1⟩ := Far.cen_exists2 _ (hCu P1 (σ 1))
  have g1 : Good P1 σ t ψ := ⟨⟨2, hg⟩, by rw [hdC]; exact hσ, hc1, ht0, htpi⟩
  -- D₃ reduction
  obtain ⟨P2, ψ', c12, hψ0, hψ1, g2⟩ := d3_reduce g1
  have hN : Cf P2 (σ 0) = Far.N := by rw [Cf, cenT_gauge' g2.gauge, Qmap_N]
  obtain ⟨τ, hτ, h0, -, -, xf, hxf, hcen, hx1, hdom⟩ :=
    Far.exists_normalized_dom (Cf P2) (hCu P2) σ g2.canon hN t ψ' g2.t0 g2.tpi g2.c1
  have hgauge : ∃ k : Fin 3, ∀ p : Fin 3, (P2.triangles (τ 0)).v (p + k) = toVec (vtx 0 p) := by
    rw [h0]; exact g2.gauge
  have hcs : ∀ i : Fin 5, vsumT (P2.triangles (τ i)) = (3 / 2 : ℝ) • Qmap (Far.centre xf i) := by
    intro i; rw [hcen, vsumT_eq]; simp only [Cf, Qmap_Qmap]
  have hcol := hF P2 τ xf hτ hgauge hcs hxf hdom (by rw [hx1]; exact hψ0) (by rw [hx1]; exact hψ1)
  obtain ⟨ks, hks⟩ := chainInput_of_far P2 ⟨τ, hτ, xf, hgauge, hcs, hcol⟩
  exact ⟨P2.relabel ks, ((Congr.packMap M Minv hinv P).trans c12).trans (Congr.relabel P2 ks), hks⟩

#print axioms d3_reduce
#print axioms chainInput_of_claim_dom
end
end N5Pilot.AC
