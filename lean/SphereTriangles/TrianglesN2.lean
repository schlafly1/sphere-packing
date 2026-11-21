/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  N = 2 equilateral triangles, including the degenerate angle θ = π.

  `SphericalTriangle` requires `det3 > 0`, so it excludes the angle-π triangle:
  three unit vertices with pairwise inner product `-1/2` are coplanar with the
  origin.  The degenerate convention is `HemiTriangle`: those vertices, a unit
  pole orthogonal to all three, and positive orientation `det3(v₀,v₁,pole) > 0`.
  The open interior is the open hemisphere `{x ∈ S² | pole · x > 0}`.

  The packing parameter is the interior angle.  Its cosine is `c` in the
  manuscript formulas `cos a = c/(1-c)` and `cos² R = (1+c)/(3(1-c))`.
  Edge cosine `-1/2` is exactly `c = -1`, i.e. angle cosine `-1`, and that
  forces `cos² R = 0`.  The angle is π; the circumradius is π/2.  Those are
  different numbers.
-/
module

public import SphereTriangles.Basic
public meta import SphereTriangles.Basic


@[expose] public section

namespace SphereTriangles

lemma dot_comm (u v : Vec3) : dot u v = dot v u := by unfold dot; ring_nf

def negVec (u : Vec3) : Vec3 := fun j => -u j

lemma dot_self_nonneg (x : Vec3) : 0 ≤ dot x x := by
  unfold dot; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

lemma vec_eq_zero_of_dot (x : Vec3) (h : dot x x = 0) : x = fun _ => 0 := by
  have h0 : x 0 = 0 := by unfold dot at h; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h1 : x 1 = 0 := by unfold dot at h; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by unfold dot at h; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  funext j; fin_cases j <;> assumption

lemma det3_sq_gram (a b c : Vec3) :
    det3 a b c ^ 2 =
      dot a a * (dot b b * dot c c - dot b c ^ 2)
        - dot a b * (dot a b * dot c c - dot b c * dot a c)
        + dot a c * (dot a b * dot b c - dot b b * dot a c) := by
  unfold det3 dot cross
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring_nf

/-- Three unit vectors with equal pairwise inner product `c` satisfy `c ≥ -1/2`. -/
theorem equilateral_edge_cos_ge_neg_half (v0 v1 v2 : Vec3) (c : ℝ)
    (h0 : dot v0 v0 = 1) (h1 : dot v1 v1 = 1) (h2 : dot v2 v2 = 1)
    (h01 : dot v0 v1 = c) (h12 : dot v1 v2 = c) (h20 : dot v2 v0 = c) :
    -1 / 2 ≤ c := by
  have h02 : dot v0 v2 = c := by rw [dot_comm]; exact h20
  have hg := det3_sq_gram v0 v1 v2
  rw [h0, h1, h2, h01, h12, h02] at hg
  have hnn : 0 ≤ det3 v0 v1 v2 ^ 2 := sq_nonneg _
  rw [hg] at hnn
  have hfac : (1 - c) ^ 2 * (1 + 2 * c) = 1 - 3 * c ^ 2 + 2 * c ^ 3 := by ring_nf
  have : 0 ≤ (1 - c) ^ 2 * (1 + 2 * c) := by linarith
  by_contra hlt
  push_neg at hlt
  have h1c : 0 < (1 - c) ^ 2 := by nlinarith [sq_nonneg (1 - c)]
  have h2c : 1 + 2 * c < 0 := by linarith
  have : (1 - c) ^ 2 * (1 + 2 * c) < 0 := mul_neg_of_pos_of_neg h1c h2c
  linarith

/-- A nondegenerate equilateral triangle has edge cosine strictly above `-1/2`,
    so it does not attain angle cosine `-1`. -/
theorem n2_nondegenerate_edge_cos_gt {T : SphericalTriangle} {c : ℝ}
    (hT : T.IsEquilateralWithEdgeCos c) : -1 / 2 < c := by
  obtain ⟨h01, h12, h20⟩ := hT
  have h02 : dot (T.v 0) (T.v 2) = c := by rw [dot_comm]; exact h20
  have hg := det3_sq_gram (T.v 0) (T.v 1) (T.v 2)
  rw [T.unit_vertices 0, T.unit_vertices 1, T.unit_vertices 2, h01, h12, h02] at hg
  have hpos : 0 < det3 (T.v 0) (T.v 1) (T.v 2) ^ 2 := by
    exact pow_pos (T.pos_oriented) 2
  rw [hg] at hpos
  have hge := equilateral_edge_cos_ge_neg_half (T.v 0) (T.v 1) (T.v 2) c
    (T.unit_vertices 0) (T.unit_vertices 1) (T.unit_vertices 2) h01 h12 h20
  by_contra hle
  push_neg at hle
  have hc : c = -1 / 2 := by linarith
  rw [hc] at hpos
  norm_num at hpos

/-- **Degenerate convention.** An equilateral triangle of angle cosine `-1`
    (edge cosine `-1/2`).  `SphericalTriangle.pos_oriented` forbids it. -/
structure HemiTriangle where
  v : Fin 3 → Vec3
  pole : Vec3
  unit_vertices : ∀ k : Fin 3, dot (v k) (v k) = 1
  edge01 : dot (v 0) (v 1) = -1 / 2
  edge12 : dot (v 1) (v 2) = -1 / 2
  edge20 : dot (v 2) (v 0) = -1 / 2
  pole_unit : dot pole pole = 1
  pole_orth0 : dot pole (v 0) = 0
  pole_orth1 : dot pole (v 1) = 0
  pole_orth2 : dot pole (v 2) = 0
  pole_side : 0 < det3 (v 0) (v 1) pole

namespace HemiTriangle

/-- Open hemisphere on the side of `pole`.  The vertex triple may still spin
    on the boundary great circle; the interior depends only on `pole`. -/
def openInterior (H : HemiTriangle) : Set Vec3 :=
  {x | dot x x = 1 ∧ 0 < dot H.pole x}

theorem interior_eq_pole (H H' : HemiTriangle) (hp : H.pole = H'.pole) :
    H.openInterior = H'.openInterior := by
  simp [openInterior, hp]

end HemiTriangle

/-- Manuscript formulas.  `c` is the interior-angle cosine, not the edge cosine. -/
noncomputable def angleCosToEdge (c : ℝ) : ℝ := c / (1 - c)

noncomputable def angleCosToCircumSq (c : ℝ) : ℝ := (1 + c) / ((Nat.cast 3 : ℝ) * (1 - c))

/-- Edge cosine `-1/2` is angle cosine `-1`.  At that angle, `cos² R = 0`. -/
theorem n2_angle_cos_iff_edge (c : ℝ) (hc : c < 1) :
    angleCosToEdge c = -1 / 2 ↔ c = -1 := by
  unfold angleCosToEdge
  constructor
  · intro h
    have hden : (1 - c) ≠ 0 := by linarith
    field_simp at h
    linarith
  · intro h
    rw [h]
    norm_num

theorem n2_circum_sq_at_angle_pi :
    angleCosToCircumSq (-1) = 0 := by
  unfold angleCosToCircumSq
  norm_num

/-- Unit vectors are antipodal exactly at inner product `-1`. -/
theorem unit_antipodal_iff (n m : Vec3) (hn : dot n n = 1) (hm : dot m m = 1) :
    m = negVec n ↔ dot n m = -1 := by
  constructor
  · intro h
    rw [h]
    unfold negVec dot
    beta_reduce
    have := hn
    unfold dot at this
    nlinarith
  · intro h
    have hsum : dot (fun j => n j + m j) (fun j => n j + m j) = 0 := by
      have hexp : dot (fun j => n j + m j) (fun j => n j + m j) =
          dot n n + dot m m + 2 * dot n m := by unfold dot; ring_nf
      rw [hexp, hn, hm, h]; norm_num
    have hz := vec_eq_zero_of_dot _ hsum
    funext j
    have := congr_fun hz j
    simp only [negVec] at *
    linarith

theorem unit_dot_ge_neg_one (n m : Vec3) (hn : dot n n = 1) (hm : dot m m = 1) :
    -1 ≤ dot n m := by
  have hnn : 0 ≤ dot (fun j => n j + m j) (fun j => n j + m j) := dot_self_nonneg _
  have hexp : dot (fun j => n j + m j) (fun j => n j + m j) = 2 + 2 * dot n m := by
    unfold dot at *
    beta_reduce
    nlinarith
  rw [hexp] at hnn
  linarith

def northPole : Vec3 := ![0, 0, 1]
def southPole : Vec3 := ![0, 0, -1]

noncomputable def sqrt3 : ℝ := Real.sqrt 3

lemma sqrt3_sq : sqrt3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

noncomputable def hemiNorth : HemiTriangle where
  v := fun k =>
    match k with
    | 0 => ![1, 0, 0]
    | 1 => ![-1 / 2, sqrt3 / 2, 0]
    | 2 => ![-1 / 2, -(sqrt3 / 2), 0]
  pole := northPole
  unit_vertices := by
    intro k
    fin_cases k <;> simp [dot] <;> nlinarith [sqrt3_sq]
  edge01 := by simp [dot]
  edge12 := by simp [dot]; nlinarith [sqrt3_sq]
  edge20 := by simp [dot]
  pole_unit := by simp [northPole, dot]
  pole_orth0 := by simp [northPole, dot]
  pole_orth1 := by simp [northPole, dot]
  pole_orth2 := by simp [northPole, dot]
  pole_side := by
    have h : det3 ![1, 0, 0] ![-1 / 2, sqrt3 / 2, 0] northPole = sqrt3 / 2 := by
      unfold det3 dot cross northPole
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
    rw [h]
    exact div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num)

noncomputable def hemiSouth : HemiTriangle where
  v := fun k =>
    match k with
    | 0 => ![-1, 0, 0]
    | 1 => ![1 / 2, sqrt3 / 2, 0]
    | 2 => ![1 / 2, -(sqrt3 / 2), 0]
  pole := southPole
  unit_vertices := by
    intro k
    fin_cases k <;> simp [dot] <;> nlinarith [sqrt3_sq]
  edge01 := by simp [dot]; norm_num
  edge12 := by simp [dot]; nlinarith [sqrt3_sq]
  edge20 := by simp [dot]; norm_num
  pole_unit := by simp [southPole, dot]
  pole_orth0 := by simp [southPole, dot]
  pole_orth1 := by simp [southPole, dot]
  pole_orth2 := by simp [southPole, dot]
  pole_side := by
    have h : det3 ![-1, 0, 0] ![1 / 2, sqrt3 / 2, 0] southPole = sqrt3 / 2 := by
      unfold det3 dot cross southPole
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
    rw [h]
    exact div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num)

structure TwoHemiPacking where
  tri : Fin 2 → HemiTriangle
  disjoint : Disjoint (tri 0).openInterior (tri 1).openInterior

/-- Opposite poles have disjoint open hemispheres. -/
theorem hemi_antipodal_disjoint (H K : HemiTriangle)
    (h : K.pole = negVec H.pole) :
    Disjoint H.openInterior K.openInterior := by
  rw [Set.disjoint_left]
  intro x hx hk
  have h1 : 0 < dot H.pole x := hx.2
  have h2 : 0 < dot K.pole x := hk.2
  rw [h] at h2
  have hsign : dot (negVec H.pole) x = -dot H.pole x := by
    unfold negVec dot; ring_nf
  rw [hsign] at h2
  linarith

/-- Disjoint open hemispheres are opposite. -/
theorem hemi_disjoint_antipodal (H K : HemiTriangle)
    (hdisj : Disjoint H.openInterior K.openInterior) :
    K.pole = negVec H.pole := by
  by_contra hne
  have hdot : -1 < dot H.pole K.pole := by
    have hge := unit_dot_ge_neg_one H.pole K.pole H.pole_unit K.pole_unit
    have hne' : dot H.pole K.pole ≠ -1 := by
      intro heq
      exact hne ((unit_antipodal_iff H.pole K.pole H.pole_unit K.pole_unit).2 heq)
    exact lt_of_le_of_ne hge (Ne.symm hne')
  let w : Vec3 := fun j => H.pole j + K.pole j
  have hw : 0 < dot w w := by
    have : dot w w = dot H.pole H.pole + dot K.pole K.pole + 2 * dot H.pole K.pole := by
      simp only [w]; unfold dot; beta_reduce; ring_nf
    rw [this, H.pole_unit, K.pole_unit]
    linarith
  let s : ℝ := Real.sqrt (dot w w)
  have hs : 0 < s := Real.sqrt_pos.2 hw
  have hs2 : s ^ 2 = dot w w := Real.sq_sqrt hw.le
  let x : Vec3 := fun j => (1 / s) * w j
  have hx1 : dot x x = 1 := by
    have : dot x x = (1 / s) ^ 2 * dot w w := by simp only [x]; unfold dot; ring_nf
    rw [this]
    have hs0 : s ≠ 0 := ne_of_gt hs
    field_simp [hs0]
    exact hs2.symm
  have hxH : 0 < dot H.pole x := by
    have : dot H.pole x = (1 / s) * (dot H.pole H.pole + dot H.pole K.pole) := by
      simp only [x, w]; unfold dot; beta_reduce; ring_nf
    rw [this, H.pole_unit]
    have hsum : 0 < 1 + dot H.pole K.pole := by linarith
    exact mul_pos (one_div_pos.2 hs) hsum
  have hxK : 0 < dot K.pole x := by
    have : dot K.pole x = (1 / s) * (dot K.pole K.pole + dot K.pole H.pole) := by
      simp only [x, w]; unfold dot; beta_reduce; ring_nf
    rw [this, K.pole_unit, dot_comm K.pole H.pole]
    have hsum : 0 < 1 + dot H.pole K.pole := by linarith
    exact mul_pos (one_div_pos.2 hs) hsum
  have hxmem : x ∈ H.openInterior := ⟨hx1, hxH⟩
  have hkmem : x ∈ K.openInterior := ⟨hx1, hxK⟩
  rw [Set.disjoint_left] at hdisj
  exact hdisj hxmem hkmem

theorem n2_hemispheres_disjoint_iff (H K : HemiTriangle) :
    Disjoint H.openInterior K.openInterior ↔ K.pole = negVec H.pole :=
  ⟨hemi_disjoint_antipodal H K, hemi_antipodal_disjoint H K⟩

/-- The coordinate hemispheres pack at angle cosine `-1`. -/
noncomputable def n2HemiPacking : TwoHemiPacking where
  tri := fun i =>
    match i with
    | 0 => hemiNorth
    | 1 => hemiSouth
  disjoint := by
    apply hemi_antipodal_disjoint
    funext j
    fin_cases j <;> simp [hemiNorth, hemiSouth, northPole, southPole, negVec]

/-- **N = 2 triangles, angle cosine `-1`.** Edge cosine `-1/2` is the manuscript
    angle cosine `c = -1`, at which `cos² R = 0`.  The coordinate hemispheres
    attain it and are opposite.  `equilateral_edge_cos_ge_neg_half` is the bound,
    `n2_nondegenerate_edge_cos_gt` excludes equality for `SphericalTriangle`, and
    `n2_hemispheres_disjoint_iff` is the uniqueness of the poles. -/
theorem n2_triangles_hemispheres :
    angleCosToEdge (-1) = -1 / 2 ∧
    angleCosToCircumSq (-1) = 0 ∧
    Disjoint hemiNorth.openInterior hemiSouth.openInterior ∧
    hemiSouth.pole = negVec hemiNorth.pole := by
  refine ⟨?_, n2_circum_sq_at_angle_pi, n2HemiPacking.disjoint, ?_⟩
  · unfold angleCosToEdge; norm_num
  · funext j; fin_cases j <;> simp [hemiNorth, hemiSouth, northPole, southPole, negVec]

/-- Opposite degenerate hemispheres attain angle cosine `-1`, where the edge cosine is `-1/2`
and `cos² R = 0`. -/
theorem n2_hemisphere_pair :
    angleCosToEdge (-1) = -1 / 2 ∧
    angleCosToCircumSq (-1) = 0 ∧
    ∃ H K : HemiTriangle, Disjoint H.openInterior K.openInterior ∧ K.pole = negVec H.pole := by
  refine ⟨n2_triangles_hemispheres.1, n2_triangles_hemispheres.2.1, hemiNorth, hemiSouth,
    n2_triangles_hemispheres.2.2.1, n2_triangles_hemispheres.2.2.2⟩

end SphereTriangles
