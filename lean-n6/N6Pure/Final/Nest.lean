/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Copy for N6Pure (namespace N6.FinalP) of N6/Final/Nest.lean, unchanged except for imports and namespace (it imports
N6.Global.C6 instead of N6.Global.Campaign, which imports realfp's C full-global RealFPGridN6NDFull).
Not imported by N6. See N6Pure/README.md.
-/
/-
d1 (frame-preserving shrink): for c < c' < 1, the triangle F·tri(c') has its closed region inside the open
interior of F·tri(c), so shrinking every triangle of a packing in its own pose gives a packing with the
same frames (shrinkP).
-/
import N6.Global.C6

namespace N6.FinalP

open Real SphereTriangles Matrix N6.Global

noncomputable def sr (c : ℝ) : ℝ := Real.sqrt ((1 - c) * 2 / 3)
noncomputable def cr (c : ℝ) : ℝ := Real.sqrt (1 - sr c ^ 2)

theorem sr_pos {c : ℝ} (h : c < 1) : 0 < sr c := Real.sqrt_pos.2 (by linarith)
theorem sr_sq {c : ℝ} (h : c ≤ 1) : sr c ^ 2 = (1 - c) * 2 / 3 := Real.sq_sqrt (by linarith)
theorem cr_pos {c : ℝ} (h1 : -1 / 2 < c) (h2 : c ≤ 1) : 0 < cr c := by
  unfold cr; rw [sr_sq h2]; exact Real.sqrt_pos.2 (by linarith)

theorem sr_lt {c c' : ℝ} (h : c < c') (h1 : c' ≤ 1) : sr c' < sr c :=
  Real.sqrt_lt_sqrt (by linarith) (by linarith)

theorem cr_lt {c c' : ℝ} (h0 : -1 / 2 < c) (h : c < c') (h1 : c' ≤ 1) : cr c < cr c' := by
  unfold cr; rw [sr_sq (by linarith), sr_sq h1]
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-- tri(c') in terms of tri(c): v'_p = α v_p + κ (v_0 + v_1 + v_2). -/
theorem triC_rel {c c' : ℝ} (h0 : -1 / 2 < c) (h1 : c' ≤ 1) (h2 : c < 1) (p : Fin 3) :
    triC c' p = (sr c' / sr c) • triC c p +
      ((cr c' - sr c' / sr c * cr c) / (3 * cr c)) • (triC c 0 + triC c 1 + triC c 2) := by
  have hs := (sr_pos h2).ne'
  have hc := (cr_pos h0 h2.le).ne'
  have es : Real.sqrt ((1 - c) * 2 / 3) = sr c := rfl
  have es' : Real.sqrt ((1 - c') * 2 / 3) = sr c' := rfl
  have ec : Real.sqrt (1 - sr c ^ 2) = cr c := rfl
  have ec' : Real.sqrt (1 - sr c' ^ 2) = cr c' := rfl
  ext i
  fin_cases p <;> fin_cases i <;> simp only [triC, es, es', ec, ec'] <;> simp <;> field_simp <;> ring

theorem nonneg_of_mem_closed (T : SphericalTriangle) {x : Vec3} (hx : x ∈ T.closedRegion) :
    ∃ l : Fin 3 → ℝ, (∀ p, 0 ≤ l p) ∧ x = ∑ p, l p • T.v p := by
  have hD := T.pos_oriented
  set D := det3 (T.v 0) (T.v 1) (T.v 2)
  refine ⟨fun p => dot (T.edgeNormal p) x / D, fun p => div_nonneg (hx.2 p) hD.le, ?_⟩
  have key : D • x = dot (cross (T.v 1) (T.v 2)) x • T.v 0 + dot (cross (T.v 2) (T.v 0)) x • T.v 1 +
      dot (cross (T.v 0) (T.v 1)) x • T.v 2 := by
    funext i; fin_cases i <;> simp [D, det3, dot, cross] <;> ring
  funext i
  have hi := congrFun key i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi
  simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one, SphericalTriangle.edgeNormal_two]
  field_simp
  linarith

/-- A triangle whose vertices are positive combinations α v_p + κ Σ v of T's vertices has its closed
region inside T's open interior. -/
theorem closed_sub_open {T T' : SphericalTriangle} {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (h : ∀ p, T'.v p = α • T.v p + κ • (T.v 0 + T.v 1 + T.v 2)) :
    T'.closedRegion ⊆ T.openInterior := by
  intro x hx
  obtain ⟨l, hl, hxl⟩ := nonneg_of_mem_closed T' hx
  have hL : 0 < l 0 + l 1 + l 2 := by
    rcases (add_nonneg (add_nonneg (hl 0) (hl 1)) (hl 2)).lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have z0 : l 0 = 0 := by linarith [hl 0, hl 1, hl 2]
      have z1 : l 1 = 0 := by linarith [hl 0, hl 1, hl 2]
      have z2 : l 2 = 0 := by linarith [hl 0, hl 1, hl 2]
      have hx0 : x = 0 := by rw [hxl]; simp [Fin.sum_univ_three, z0, z1, z2]
      have := hx.1
      simp [UnitSphere, hx0, dot] at this
  refine mem_of_pos T hx.1 (fun p => α * l p + κ * (l 0 + l 1 + l 2))
    (fun p => by have := hl p; positivity) ?_
  rw [hxl]
  simp only [Fin.sum_univ_three, h]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem rot_rel {c c' : ℝ} (h0 : -1 / 2 < c) (h1 : c' ≤ 1) (h2 : c < 1) (F : Matrix (Fin 3) (Fin 3) ℝ)
    (p : Fin 3) : F *ᵥ triC c' p = (sr c' / sr c) • (F *ᵥ triC c p) +
      ((cr c' - sr c' / sr c * cr c) / (3 * cr c)) •
        (F *ᵥ triC c 0 + F *ᵥ triC c 1 + F *ᵥ triC c 2) := by
  rw [triC_rel h0 h1 h2 p, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_add,
    Matrix.mulVec_add]

theorem kappa_pos {c c' : ℝ} (h0 : -1 / 2 < c) (h : c < c') (h1 : c' < 1) :
    0 < (cr c' - sr c' / sr c * cr c) / (3 * cr c) := by
  have a := sr_pos (h.trans h1)
  have a' := sr_pos h1
  have b := cr_pos h0 (h.trans h1).le
  have hs := sr_lt h h1.le
  have hc := cr_lt h0 h h1.le
  apply div_pos _ (by positivity)
  rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ a]
  nlinarith [mul_lt_mul_of_pos_right hs b, mul_lt_mul_of_pos_left hc a]

/-- The pose of triangle k of a packing. -/
noncomputable def poseOf {n : ℕ} {c : ℝ} (P : TrianglePacking n c) (k : Fin n) : Matrix (Fin 3) (Fin 3) ℝ :=
  Classical.choose (packing_poses P k)

theorem poseOf_rot {n : ℕ} {c : ℝ} (P : TrianglePacking n c) (k : Fin n) : IsRot (poseOf P k) :=
  (Classical.choose_spec (packing_poses P k)).1

theorem poseOf_v {n : ℕ} {c : ℝ} (P : TrianglePacking n c) (k : Fin n) (p : Fin 3) :
    (P.triangles k).v p = poseOf P k *ᵥ triC c p :=
  (Classical.choose_spec (packing_poses P k)).2 p

theorem rotT_triT_equi {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsRot F) {c : ℝ} (h : -1 / 2 < c ∧ c < 1) :
    (rotT F hF (triT c h)).IsEquilateralWithEdgeCos c := by
  have e : ∀ p q : Fin 3, p ≠ q → dot ((rotT F hF (triT c h)).v p) ((rotT F hF (triT c h)).v q) = c := by
    intro p q hpq
    change dot (F *ᵥ triC c p) (F *ᵥ triC c q) = c
    rw [hF.dot, triC_gram h.1.le h.2.le, if_neg hpq]
  exact ⟨e 0 1 (by decide), e 1 2 (by decide), e 2 0 (by decide)⟩

/-- Triangle k shrunk to edge cosine c' in its own pose. -/
noncomputable def shT {n : ℕ} {c : ℝ} (P : TrianglePacking n c) (hn : 0 < n) {c' : ℝ} (hcc : c < c')
    (hc' : c' < 1) (k : Fin n) : SphericalTriangle :=
  rotT (poseOf P k) (poseOf_rot P k) (triT c' ⟨by linarith [(packing_cos_bounds P ⟨0, hn⟩).1], hc'⟩)

theorem shT_v {n : ℕ} {c : ℝ} (P : TrianglePacking n c) (hn : 0 < n) {c' : ℝ} (hcc : c < c')
    (hc' : c' < 1) (k : Fin n) (p : Fin 3) : (shT P hn hcc hc' k).v p = poseOf P k *ᵥ triC c' p := rfl

theorem shT_sub {n : ℕ} {c : ℝ} (P : TrianglePacking n c) (hn : 0 < n) {c' : ℝ} (hcc : c < c')
    (hc' : c' < 1) (k : Fin n) : (shT P hn hcc hc' k).closedRegion ⊆ (P.triangles k).openInterior := by
  have hb := packing_cos_bounds P ⟨0, hn⟩
  refine closed_sub_open (div_pos (sr_pos hc') (sr_pos hb.2)) (kappa_pos hb.1 hcc hc') (fun p => ?_)
  rw [shT_v, poseOf_v, poseOf_v, poseOf_v, poseOf_v]
  exact rot_rel hb.1 hc'.le hb.2 _ p

/-- **Frame-preserving shrink**: each triangle shrunk to edge cosine c' in its own pose. -/
noncomputable def shrinkP {n : ℕ} {c : ℝ} (P : TrianglePacking n c) (hn : 0 < n) {c' : ℝ} (hcc : c < c')
    (hc' : c' < 1) : TrianglePacking n c' where
  triangles := shT P hn hcc hc'
  equilateral k := rotT_triT_equi _ _
  pairwise_disjoint i j hij := by
    rw [DisjointInteriors, Set.disjoint_left]
    intro x hi hj
    exact Set.disjoint_left.1 (P.pairwise_disjoint i j hij) (shT_sub P hn hcc hc' i ⟨hi.1, fun k => (hi.2 k).le⟩)
      (shT_sub P hn hcc hc' j ⟨hj.1, fun k => (hj.2 k).le⟩)

end N6.FinalP
