/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RP², N = 10: the icosahedral bound.

* `s2_ico_bound`: any 20 congruent equilateral spherical triangles with disjoint interiors have
  edge cosine `c ≥ 1/√5` (side `≤ arctan 2`, vertex angle `θ ≤ 72°`).  Volume argument as for
  N = 8: the open unit ball is covered, up to finitely many planes, by the 20 cones over the faces
  of the icosahedron (each point lies in the cone of the face whose center it is closest to,
  because each edge normal of a face is the difference of the two adjacent face centers), so
  `vol B ≤ 20 · vol (cone F₀ ∩ B)`; a triangle with `c < 1/√5` has a strictly larger cone
  (`cone_volume_gt_ref`).
* `rp2_n10_sharp_bound`: every RP² 10-packing has `c ≥ 1/√5`, attained by half of the
  icosahedron (`icoRP2`, one face from each antipodal pair).
-/
module

public import RP2.IcoData
public meta import RP2.IcoData

@[expose] public section

namespace SphereTriangles

open SphericalTriangle MeasureTheory N8

noncomputable section

namespace RP2

def rI : ℝ := Real.sqrt (gφ + 2)
lemma rI_pos : 0 < rI := Real.sqrt_pos.2 (by linarith [gφ_gt])
lemma rI_sq : rI ^ 2 = gφ + 2 := Real.sq_sqrt (by linarith [gφ_gt])

/-- Edge cosine of the icosahedron. -/
def cIco : ℝ := gφ / (gφ + 2)

lemma cIco_eq : cIco = 1 / Real.sqrt 5 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 5 := by positivity
  unfold cIco gφ Real.goldenRatio
  rw [div_eq_div_iff (by positivity) hp.ne']
  linear_combination (1 / 2 : ℝ) * h5

lemma cIco_lt : cIco < 1 := by
  unfold cIco; rw [div_lt_one (by linarith [gφ_gt])]; linarith

lemma dot_rI (x y : Vec3) : dot (rI⁻¹ • x) (rI⁻¹ • y) = dot x y / (gφ + 2) := by
  rw [dot_smul_left', dot_smul_right', ← rI_sq]
  have := rI_pos.ne'
  field_simp

/-- Face `f` of the icosahedron as a spherical triangle. -/
def icoTri (f : Fin 20) : SphericalTriangle where
  v k := rI⁻¹ • iv (ifc f k)
  unit_vertices k := by
    rw [dot_rI, iv_self]; exact div_self (by linarith [gφ_gt])
  pos_oriented := by
    rw [det3_smul, face_det]; have := rI_pos; have := gφ_gt; positivity

lemma icoTri_eq (f : Fin 20) : (icoTri f).IsEquilateralWithEdgeCos cIco := by
  obtain ⟨h1, h2, h3⟩ := face_adj f
  refine ⟨?_, ?_, ?_⟩
  · show dot (rI⁻¹ • _) (rI⁻¹ • _) = _; rw [dot_rI, h1]; rfl
  · show dot (rI⁻¹ • _) (rI⁻¹ • _) = _; rw [dot_rI, h2]; rfl
  · show dot (rI⁻¹ • _) (rI⁻¹ • _) = _; rw [dot_rI, h3]; rfl

lemma cross_smul (a b : ℝ) (x y : Vec3) : cross (a • x) (b • y) = (a * b) • cross x y := by
  funext i; fin_cases i <;> simp [cross] <;> ring

/-- Each edge normal is a positive multiple of the difference of adjacent face centers. -/
lemma ico_en (f : Fin 20) (m : Fin 3) (x : Vec3) :
    dot ((icoTri f).edgeNormal m) x =
      (dot (csum f) x - dot (csum (nb f m)) x) / (gφ + 2) := by
  have e : (icoTri f).edgeNormal m =
      (rI⁻¹ * rI⁻¹) • cross (iv (ifc f (m + 1))) (iv (ifc f (m + 2))) := by
    match m with
    | 0 => simp only [edgeNormal_zero]; exact cross_smul _ _ _ _
    | 1 => simp only [edgeNormal_one]; exact cross_smul _ _ _ _
    | 2 => simp only [edgeNormal_two]; exact cross_smul _ _ _ _
  rw [e, dot_smul_left', en_csum]
  have h : rI⁻¹ * rI⁻¹ = 1 / (gφ + 2) := by
    rw [← rI_sq]; have := rI_pos.ne'; field_simp
  rw [h]; unfold dot; ring

/-- Every point is in an open face cone or on a face-edge plane. -/
lemma ico_cover (x : Vec3) :
    (∃ f, x ∈ openCone (icoTri f)) ∨ ∃ f m, dot ((icoTri f).edgeNormal m) x = 0 := by
  obtain ⟨f, -, hf⟩ := Finset.exists_max_image Finset.univ (fun f => dot (csum f) x)
    Finset.univ_nonempty
  have hnn : ∀ m, 0 ≤ dot ((icoTri f).edgeNormal m) x := by
    intro m; rw [ico_en]
    apply div_nonneg _ (by linarith [gφ_gt])
    linarith [hf (nb f m) (Finset.mem_univ _)]
  by_cases h : ∀ m, 0 < dot ((icoTri f).edgeNormal m) x
  · exact Or.inl ⟨f, h⟩
  · push_neg at h
    obtain ⟨m, hm⟩ := h
    exact Or.inr ⟨f, m, le_antisymm hm (hnn m)⟩

lemma plane_null' (n v : Vec3) (hv : dot n v ≠ 0) : volume {x : Vec3 | dot n x = 0} = 0 := by
  let L : Vec3 →ₗ[ℝ] ℝ :=
    { toFun := fun x => dot n x
      map_add' := fun x y => dot_add_right' n x y
      map_smul' := fun t x => by simp [dot_smul_right'] }
  have : {x : Vec3 | dot n x = 0} = (LinearMap.ker L : Set Vec3) := by ext x; simp [L]
  rw [this]; apply Measure.addHaar_submodule
  intro h; have := (Submodule.eq_top_iff'.1 h) v; simp [L] at this; exact hv this

lemma ico_plane_null (f : Fin 20) (m : Fin 3) :
    volume {x : Vec3 | dot ((icoTri f).edgeNormal m) x = 0} = 0 := by
  apply plane_null' _ ((icoTri f).v m)
  rw [en_dot_v, if_pos rfl]; exact (icoTri f).pos_oriented.ne'

/-- `vol B ≤ 20 · vol (cone F₀ ∩ B)`. -/
lemma ball_le_twenty : volume Ball ≤ 20 * volume (openCone (icoTri 0) ∩ Ball) := by
  have hcov : Ball ⊆ (⋃ f, openCone (icoTri f) ∩ Ball) ∪
      ⋃ p : Fin 20 × Fin 3, {x : Vec3 | dot ((icoTri p.1).edgeNormal p.2) x = 0} := by
    intro x hx
    rcases ico_cover x with ⟨f, hf⟩ | ⟨f, m, hm⟩
    · exact Or.inl (Set.mem_iUnion.2 ⟨f, hf, hx⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨(f, m), hm⟩)
  calc volume Ball ≤ volume ((⋃ f, openCone (icoTri f) ∩ Ball) ∪
        ⋃ p : Fin 20 × Fin 3, {x : Vec3 | dot ((icoTri p.1).edgeNormal p.2) x = 0}) :=
        measure_mono hcov
    _ ≤ volume (⋃ f, openCone (icoTri f) ∩ Ball) +
        volume (⋃ p : Fin 20 × Fin 3, {x : Vec3 | dot ((icoTri p.1).edgeNormal p.2) x = 0}) :=
        measure_union_le _ _
    _ ≤ (∑ f, volume (openCone (icoTri f) ∩ Ball)) +
        ∑ p : Fin 20 × Fin 3, volume {x : Vec3 | dot ((icoTri p.1).edgeNormal p.2) x = 0} :=
        add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _)
    _ = ∑ f, volume (openCone (icoTri f) ∩ Ball) := by
        simp only [ico_plane_null, Finset.sum_const_zero, add_zero]
    _ ≤ ∑ _f : Fin 20, volume (openCone (icoTri 0) ∩ Ball) :=
        Finset.sum_le_sum fun f _ => coneMap_vol (icoTri_eq f) (icoTri_eq 0)
    _ = 20 * volume (openCone (icoTri 0) ∩ Ball) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- **S², 20 triangles**: edge cosine `c ≥ 1/√5`. -/
theorem s2_ico_bound {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = 20) {c : ℝ}
    (T : ι → SphericalTriangle) (heq : ∀ i, (T i).IsEquilateralWithEdgeCos c)
    (hdisj : ∀ i j, i ≠ j → DisjointInteriors (T i) (T j)) : cIco ≤ c := by
  by_contra hc
  push_neg at hc
  choose E hEo hEne hE using fun i => cone_volume_gt_ref (heq i) (icoTri_eq 0) hc cIco_lt
  set V := volume (openCone (icoTri 0) ∩ Ball)
  set C : ι → Set Vec3 := fun i => openCone (T i) ∩ Ball
  have hdisjC : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    exact ((openCone_disjoint (hdisj i j hij)).mono Set.inter_subset_left
      Set.inter_subset_left)
  have hmeas : ∀ i, MeasurableSet (C i) := fun i =>
    ((openCone_isOpen _).inter ball_isOpen).measurableSet
  have hsum : ∑ i, volume (C i) ≤ volume Ball := by
    rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion hdisjC hmeas]
    exact measure_mono (Set.iUnion_subset fun i => Set.inter_subset_right)
  have hlow : ∑ i : ι, (V + volume (E i)) ≤ ∑ i, volume (C i) :=
    Finset.sum_le_sum fun i _ => hE i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard,
    nsmul_eq_mul] at hlow
  have hV : 20 * V ≠ ⊤ := by
    apply ne_of_lt
    calc 20 * V ≤ 20 * volume Ball := by gcongr; exact measure_mono Set.inter_subset_right
      _ < ⊤ := ENNReal.mul_lt_top (by norm_num) ball_finite
  obtain ⟨i0⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by rw [hcard]; norm_num)
  have hpos : (∑ i, volume (E i)) ≠ 0 := by
    apply ne_of_gt
    calc (0 : ENNReal) < volume (E i0) := (hEo i0).measure_pos volume (hEne i0)
      _ ≤ ∑ i, volume (E i) :=
          Finset.single_le_sum (f := fun i => volume (E i)) (fun i _ => zero_le)
            (Finset.mem_univ i0)
  have h1 := ENNReal.lt_add_right hV hpos
  have h2 := ball_le_twenty
  push_cast at hlow
  exact absurd (lt_of_lt_of_le h1 (hlow.trans (hsum.trans h2))) (lt_irrefl _)

/-- **RP², N = 10 bound**: `c ≥ 1/√5`. -/
theorem rp2_n10_bound {c : ℝ} (P : RP2Packing 10 c) : cIco ≤ c :=
  s2_ico_bound (ι := Fin 10 × Bool) (by simp) P.lift P.lift_equilateral
    (fun _ _ h => P.lift_disjoint h)

/-! ### Attainment: half of the icosahedron -/

/-- A triangle whose vertices are (normalized) vertices of face `f`. -/
def FaceLike (T : SphericalTriangle) (f : Fin 20) : Prop :=
  ∀ k, ∃ a, memb f a = true ∧ T.v k = rI⁻¹ • iv a

lemma score_le (f : Fin 20) (a : Fin 12) : dot (csum f) (iv a) ≤ 3 * gφ + 2 := by
  cases h : memb f a
  · linarith [(score f a).2 h, gφ_gt]
  · rw [(score f a).1 h]

lemma csum_ne (f g : Fin 20) (h : f ≠ g) : dot (csum f - csum g) (csum f - csum g) ≠ 0 := by
  have e : dot (csum f - csum g) (csum f - csum g) =
      (dot (csum f) (iv (ifc f 0)) - dot (csum g) (iv (ifc f 0))) +
      (dot (csum f) (iv (ifc f 1)) - dot (csum g) (iv (ifc f 1))) +
      (dot (csum f) (iv (ifc f 2)) - dot (csum g) (iv (ifc f 2))) -
      ((dot (csum f) (iv (ifc g 0)) - dot (csum g) (iv (ifc g 0))) +
      (dot (csum f) (iv (ifc g 1)) - dot (csum g) (iv (ifc g 1))) +
      (dot (csum f) (iv (ifc g 2)) - dot (csum g) (iv (ifc g 2)))) := by
    simp only [csum, dot, Pi.sub_apply]; ring
  have a0 := (score f _).1 (memb_self f 0); have a1 := (score f _).1 (memb_self f 1)
  have a2 := (score f _).1 (memb_self f 2)
  have b0 := (score g _).1 (memb_self g 0); have b1 := (score g _).1 (memb_self g 1)
  have b2 := (score g _).1 (memb_self g 2)
  have c0 := score_le g (ifc f 0); have c1 := score_le g (ifc f 1)
  have c2 := score_le g (ifc f 2)
  have d0 := score_le f (ifc g 0); have d1 := score_le f (ifc g 1)
  have d2 := score_le f (ifc g 2)
  have hg := gφ_gt
  obtain ⟨k, hk⟩ := memb_ne f g h
  rw [e]
  match k, hk with
  | 0, hk => have := (score g _).2 hk; apply ne_of_gt; linarith
  | 1, hk => have := (score g _).2 hk; apply ne_of_gt; linarith
  | 2, hk => have := (score g _).2 hk; apply ne_of_gt; linarith

lemma dot_sub_left'' (x y z : Vec3) : dot (x - y) z = dot x z - dot y z := by
  unfold dot; simp only [Pi.sub_apply]; ring

lemma facelike_disjoint {T T' : SphericalTriangle} {f g : Fin 20} (hT : FaceLike T f)
    (hT' : FaceLike T' g) (h : f ≠ g) : DisjointInteriors T T' := by
  refine disjoint_of_weak_sep T T' (csum f - csum g) (csum_ne f g h) (fun k => ?_) (fun k => ?_)
  · obtain ⟨a, ha, hv⟩ := hT k
    rw [hv, dot_smul_right', dot_sub_left'', (score f a).1 ha]
    exact mul_nonneg (inv_nonneg.2 rI_pos.le) (by linarith [score_le g a])
  · obtain ⟨a, ha, hv⟩ := hT' k
    rw [hv, dot_smul_right', dot_sub_left'', (score g a).1 ha]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 rI_pos.le) (by linarith [score_le f a])

lemma facelike_self (f : Fin 20) : FaceLike (icoTri f) f :=
  fun k => ⟨ifc f k, memb_self f k, rfl⟩

lemma facelike_neg (f : Fin 20) : FaceLike (neg (icoTri f)) (af f) := by
  have key : ∀ k, -(icoTri f).v k = rI⁻¹ • iv (anti (ifc f k)) := by
    intro k; show -(rI⁻¹ • iv (ifc f k)) = _; rw [iv_anti, smul_neg]
  intro k
  match k with
  | 0 => exact ⟨_, anti_mem f 0, by rw [neg_v0, key]⟩
  | 1 => exact ⟨_, anti_mem f 2, by rw [neg_v1, key]⟩
  | 2 => exact ⟨_, anti_mem f 1, by rw [neg_v2, key]⟩

/-- **The icosahedron is an S² 20-packing.** -/
theorem s2_ico_packing (f g : Fin 20) (h : f ≠ g) : DisjointInteriors (icoTri f) (icoTri g) :=
  facelike_disjoint (facelike_self f) (facelike_self g) h

/-- Half of the icosahedron as an RP² 10-packing. -/
def icoRP2 : RP2Packing 10 cIco where
  triangles i := icoTri (sel i)
  equilateral i := icoTri_eq _
  disjoint i j hij := facelike_disjoint (facelike_self _) (facelike_self _)
    (fun h => hij (sel_inj h))
  disjoint_neg i j _ := facelike_disjoint (facelike_self _) (facelike_neg _) (sel_anti i j)

/-- **RP², N = 10 sharp bound**: edge cosine `≥ 1/√5` (vertex angle `≤ 72°`), attained by half of
    the icosahedron. -/
theorem rp2_n10_sharp_bound :
    (∀ c : ℝ, ∀ _ : RP2Packing 10 c, 1 / Real.sqrt 5 ≤ c) ∧
      Nonempty (RP2Packing 10 (1 / Real.sqrt 5)) :=
  ⟨fun _ P => cIco_eq ▸ rp2_n10_bound P, ⟨cIco_eq ▸ icoRP2⟩⟩

end RP2

end

end SphereTriangles
