/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Volume comparison for cones over equilateral spherical triangles (generalizing the N = 8
argument of `N8Octahedron.lean` from the octant to any reference triangle).

* `coneMap_vol`: two equilateral triangles with the same edge cosine have cones (cut by the unit
  ball) of equal volume: the linear map sending the vertices of one to the vertices of the other
  preserves the Gram matrix, hence is orthogonal.
* `shrink`: an equilateral triangle with edge cosine `c < c₀` contains, in its cone, the cone over
  an equilateral triangle with edge cosine `c₀`, plus a nonempty open set disjoint from it.
* `cone_volume_gt_ref`: hence `vol (cone R ∩ B) + vol E ≤ vol (cone T ∩ B)` for any reference
  triangle `R` with edge cosine `c₀`.
-/
module

public import RP2.N3
public meta import RP2.N3

@[expose] public section

namespace SphereTriangles

open SphericalTriangle MeasureTheory N8

noncomputable section

namespace RP2

lemma cramer (T : SphericalTriangle) (x : Vec3) :
    (fun i => det3 (T.v 0) (T.v 1) (T.v 2) * x i) =
      fun i => dot (T.edgeNormal 0) x * T.v 0 i + dot (T.edgeNormal 1) x * T.v 1 i +
        dot (T.edgeNormal 2) x * T.v 2 i := by
  funext i
  simp only [edgeNormal_zero, edgeNormal_one, edgeNormal_two]
  unfold det3 dot cross
  fin_cases i <;> simp <;> ring

lemma en_dot_v (T : SphericalTriangle) (m k : Fin 3) :
    dot (T.edgeNormal m) (T.v k) = if m = k then det3 (T.v 0) (T.v 1) (T.v 2) else 0 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := cross_dot_facts (T.v 0) (T.v 1) (T.v 2)
  match m, k with
  | 0, 0 => simp only [edgeNormal_zero]; rw [f1]; simp
  | 0, 1 => simp only [edgeNormal_zero]; rw [f2]; simp
  | 0, 2 => simp only [edgeNormal_zero]; rw [f3]; simp
  | 1, 0 => simp only [edgeNormal_one]; rw [f6]; simp
  | 1, 1 => simp only [edgeNormal_one]; rw [f4]; simp
  | 1, 2 => simp only [edgeNormal_one]; rw [f5]; simp
  | 2, 0 => simp only [edgeNormal_two]; rw [f8]; simp
  | 2, 1 => simp only [edgeNormal_two]; rw [f9]; simp
  | 2, 2 => simp only [edgeNormal_two]; rw [f7]; simp

/-- Coordinates of `x` in the vertex basis. -/
lemma coords (T : SphericalTriangle) (x : Vec3) :
    x = fun i => (dot (T.edgeNormal 0) x / det3 (T.v 0) (T.v 1) (T.v 2)) * T.v 0 i +
      (dot (T.edgeNormal 1) x / det3 (T.v 0) (T.v 1) (T.v 2)) * T.v 1 i +
      (dot (T.edgeNormal 2) x / det3 (T.v 0) (T.v 1) (T.v 2)) * T.v 2 i := by
  have hD := T.pos_oriented
  funext i
  have h := congrFun (cramer T x) i
  try simp only at h
  field_simp
  linarith

lemma dot_comb_en (T U : SphericalTriangle) (m : Fin 3) (a0 a1 a2 : ℝ) :
    dot (U.edgeNormal m) (fun i => a0 * U.v 0 i + a1 * U.v 1 i + a2 * U.v 2 i) =
      (![a0, a1, a2] m) * det3 (U.v 0) (U.v 1) (U.v 2) := by
  rw [dot_comb3, en_dot_v, en_dot_v, en_dot_v]
  match m with
  | 0 => simp
  | 1 => simp
  | 2 => simp

lemma gram_eq {R U : SphericalTriangle} {c : ℝ} (hR : R.IsEquilateralWithEdgeCos c)
    (hU : U.IsEquilateralWithEdgeCos c) :
    det3 (U.v 0) (U.v 1) (U.v 2) = det3 (R.v 0) (R.v 1) (R.v 2) := by
  have gR := det3_sq_gram (R.v 0) (R.v 1) (R.v 2)
  have gU := det3_sq_gram (U.v 0) (U.v 1) (U.v 2)
  obtain ⟨r01, r12, r20⟩ := hR
  obtain ⟨u01, u12, u20⟩ := hU
  rw [dot_comm (R.v 0) (R.v 2)] at gR; rw [dot_comm (U.v 0) (U.v 2)] at gU
  rw [R.unit_vertices 0, R.unit_vertices 1, R.unit_vertices 2, r01, r12, r20] at gR
  rw [U.unit_vertices 0, U.unit_vertices 1, U.unit_vertices 2, u01, u12, u20] at gU
  have := R.pos_oriented; have := U.pos_oriented
  nlinarith

/-- The vertex-to-vertex linear map. -/
def coneMap (R U : SphericalTriangle) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (U.v 0 i * R.edgeNormal 0 j + U.v 1 i * R.edgeNormal 1 j +
    U.v 2 i * R.edgeNormal 2 j) / det3 (R.v 0) (R.v 1) (R.v 2)

lemma coneMap_apply (R U : SphericalTriangle) (x : Vec3) :
    Matrix.toLin' (coneMap R U) x = fun i =>
      (dot (R.edgeNormal 0) x / det3 (R.v 0) (R.v 1) (R.v 2)) * U.v 0 i +
      (dot (R.edgeNormal 1) x / det3 (R.v 0) (R.v 1) (R.v 2)) * U.v 1 i +
      (dot (R.edgeNormal 2) x / det3 (R.v 0) (R.v 1) (R.v 2)) * U.v 2 i := by
  funext i; rw [toLin_apply]; simp only [coneMap, Matrix.of_apply]; unfold dot; ring

set_option maxHeartbeats 4000000 in
lemma coneMap_det (R U : SphericalTriangle) :
    (coneMap R U).det = det3 (U.v 0) (U.v 1) (U.v 2) / det3 (R.v 0) (R.v 1) (R.v 2) := by
  have hD := R.pos_oriented.ne'
  rw [Matrix.det_fin_three]
  simp only [coneMap, Matrix.of_apply, edgeNormal_zero, edgeNormal_one, edgeNormal_two]
  field_simp
  unfold det3 dot cross
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- Equal-volume cones: `vol (cone R ∩ B) ≤ vol (cone U ∩ B)` for equilateral triangles with the
    same edge cosine (and hence equality, by symmetry). -/
theorem coneMap_vol {R U : SphericalTriangle} {c : ℝ} (hR : R.IsEquilateralWithEdgeCos c)
    (hU : U.IsEquilateralWithEdgeCos c) :
    volume (openCone R ∩ Ball) ≤ volume (openCone U ∩ Ball) := by
  have hDR := R.pos_oriented
  have hDU := U.pos_oriented
  have hg := gram_eq hR hU
  have hdet : |(coneMap R U).det| = 1 := by
    rw [coneMap_det, hg, div_self hDR.ne', abs_one]
  rw [← vol_image _ hdet]
  apply measure_mono
  rintro _ ⟨x, ⟨hx, hb⟩, rfl⟩
  rw [coneMap_apply]
  refine ⟨fun m => ?_, ?_⟩
  · rw [dot_comb_en R U m]
    have := hx m
    fin_cases m <;> simp <;> positivity
  · show dot _ _ < 1
    have e := coords R x
    obtain ⟨r01, r12, r20⟩ := hR
    obtain ⟨u01, u12, u20⟩ := hU
    have hxx := congrArg (fun z => dot z z) e
    rw [dot_comb3_self] at hxx
    simp only [Ball, Set.mem_setOf_eq] at hb
    rw [dot_comb3_self, U.unit_vertices 0, U.unit_vertices 1, U.unit_vertices 2, u01,
      dot_comm (U.v 0) (U.v 2), u20, u12]
    rw [R.unit_vertices 0, R.unit_vertices 1, R.unit_vertices 2, r01,
      dot_comm (R.v 0) (R.v 2), r20, r12] at hxx
    rw [← hxx]; exact hb

set_option maxHeartbeats 2000000 in
/-- Shrinking an equilateral triangle to a smaller edge length, inside its own cone. -/
theorem shrink {T : SphericalTriangle} {c c0 : ℝ} (hT : T.IsEquilateralWithEdgeCos c)
    (hc : c < c0) (hc0 : c0 < 1) :
    ∃ U : SphericalTriangle, U.IsEquilateralWithEdgeCos c0 ∧ openCone U ⊆ openCone T ∧
      ∃ E : Set Vec3, IsOpen E ∧ E.Nonempty ∧ E ⊆ openCone T ∩ Ball ∧
        Disjoint (openCone U) E := by
  have hc2 := equilateral_cos_gt_neg_half hT
  obtain ⟨h01, h12, h20⟩ := hT
  have h10 : dot (T.v 1) (T.v 0) = c := by rw [dot_comm]; exact h01
  have h21 : dot (T.v 2) (T.v 1) = c := by rw [dot_comm]; exact h12
  have h02 : dot (T.v 0) (T.v 2) = c := by rw [dot_comm]; exact h20
  have u0 := T.unit_vertices 0; have u1 := T.unit_vertices 1; have u2 := T.unit_vertices 2
  have hD := T.pos_oriented
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := cross_dot_facts (T.v 0) (T.v 1) (T.v 2)
  obtain ⟨D, hDd⟩ : ∃ D, D = det3 (T.v 0) (T.v 1) (T.v 2) := ⟨_, rfl⟩
  rw [← hDd] at f1 f4 f7 hD
  have h12c : 0 < 1 + 2 * c := by linarith
  have h1c0 : 0 < 1 - c0 := by linarith
  -- τ > 0 with (1 - c₀)(1 + 2c)(3τ² + 2τ) = c₀ - c
  obtain ⟨τ, hτ0, hτ⟩ : ∃ τ : ℝ, 0 < τ ∧
      (1 - c0) * (1 + 2 * c) * (3 * τ ^ 2 + 2 * τ) = c0 - c := by
    obtain ⟨κ, hκd⟩ : ∃ κ, κ = (c0 - c) / ((1 - c0) * (1 + 2 * c)) := ⟨_, rfl⟩
    have hκ : 0 < κ := by rw [hκd]; exact div_pos (by linarith) (mul_pos h1c0 h12c)
    have hκe : (1 - c0) * (1 + 2 * c) * κ = c0 - c := by
      rw [hκd]; field_simp
    refine ⟨(Real.sqrt (1 + 3 * κ) - 1) / 3, ?_, ?_⟩
    · have : 1 < Real.sqrt (1 + 3 * κ) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith
      linarith
    · have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 3 * κ by linarith)
      rw [← hκe]; congr 1; nlinarith
  have hq : 0 < (1 + 2 * c) * (3 * τ ^ 2 + 2 * τ) := by positivity
  obtain ⟨ℓ, hℓ0, hℓ⟩ : ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ^ 2 = 1 + (1 + 2 * c) * (3 * τ ^ 2 + 2 * τ) :=
    ⟨Real.sqrt _, Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  obtain ⟨g, hg⟩ : ∃ g : Vec3, g = fun i => T.v 0 i + T.v 1 i + T.v 2 i := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → Vec3, w = fun k i => (T.v k i + τ * g i) / ℓ := ⟨_, rfl⟩
  have hℓ2 : ℓ ^ 2 ≠ 0 := by positivity
  have hℓ1 : ℓ ≠ 0 := hℓ0.ne'
  have gen : ∀ k l : Fin 3, dot (w k) (w l) =
      (dot (T.v k) (T.v l) + τ * (dot (T.v k) g + dot g (T.v l)) + τ ^ 2 * dot g g) / ℓ ^ 2 := by
    intro k l; rw [hw]; unfold dot; field_simp; ring
  have dg : ∀ k, dot (T.v k) g = 1 + 2 * c ∧ dot g (T.v k) = 1 + 2 * c := by
    intro k
    have e1 : dot (T.v k) g = dot (T.v k) (T.v 0) + dot (T.v k) (T.v 1) + dot (T.v k) (T.v 2) := by
      rw [hg]; unfold dot; ring
    have e2 : dot g (T.v k) = dot (T.v 0) (T.v k) + dot (T.v 1) (T.v k) + dot (T.v 2) (T.v k) := by
      rw [hg]; unfold dot; ring
    rw [e1, e2]
    match k with
    | 0 => rw [u0, h01, h02, h10, h20]; constructor <;> ring
    | 1 => rw [u1, h10, h12, h01, h21]; constructor <;> ring
    | 2 => rw [u2, h20, h21, h02, h12]; constructor <;> ring
  have gg : dot g g = 3 + 6 * c := by
    have : dot g g = dot (T.v 0) g + dot (T.v 1) g + dot (T.v 2) g := by
      rw [hg]; unfold dot; ring
    rw [this, (dg 0).1, (dg 1).1, (dg 2).1]; ring
  have wdiag : ∀ k, dot (w k) (w k) = 1 := by
    intro k; rw [gen k k, (dg k).1, (dg k).2, gg, T.unit_vertices k, div_eq_one_iff_eq hℓ2, hℓ]
    ring
  have woff : ∀ k l : Fin 3, k ≠ l → dot (w k) (w l) = c0 := by
    intro k l hkl
    rw [gen k l, (dg k).1, (dg l).2, gg]
    have hvkl : dot (T.v k) (T.v l) = c := by
      match k, l with
      | 0, 0 => exact absurd rfl hkl
      | 1, 1 => exact absurd rfl hkl
      | 2, 2 => exact absurd rfl hkl
      | 0, 1 => exact h01
      | 0, 2 => exact h02
      | 1, 0 => exact h10
      | 1, 2 => exact h12
      | 2, 0 => exact h20
      | 2, 1 => exact h21
    rw [hvkl, div_eq_iff hℓ2, hℓ]; linear_combination hτ
  have hdetw : det3 (w 0) (w 1) (w 2) = (1 + 3 * τ) * D / ℓ ^ 3 := by
    rw [hDd, hw, hg]; unfold det3 dot cross
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    field_simp; ring
  have hDw : 0 < det3 (w 0) (w 1) (w 2) := by rw [hdetw]; positivity
  let U : SphericalTriangle := ⟨w, wdiag, hDw⟩
  have nw : ∀ m : Fin 3, ∀ k : Fin 3, dot (T.edgeNormal m) (w k) =
      (D / ℓ) * ((if m = k then 1 else 0) + τ) := by
    intro m k
    have e : dot (T.edgeNormal m) (w k) = (dot (T.edgeNormal m) (T.v k) + τ *
        (dot (T.edgeNormal m) (T.v 0) + dot (T.edgeNormal m) (T.v 1) +
          dot (T.edgeNormal m) (T.v 2))) / ℓ := by
      rw [hw, hg]; unfold dot; field_simp; ring
    rw [e]
    match m, k with
    | 0, 0 => simp only [edgeNormal_zero]; rw [f1, f2, f3]; simp; field_simp; try ring
    | 0, 1 => simp only [edgeNormal_zero]; rw [f1, f2, f3]; simp; field_simp; try ring
    | 0, 2 => simp only [edgeNormal_zero]; rw [f1, f2, f3]; simp; field_simp; try ring
    | 1, 0 => simp only [edgeNormal_one]; rw [f4, f5, f6]; simp; field_simp; try ring
    | 1, 1 => simp only [edgeNormal_one]; rw [f4, f5, f6]; simp; field_simp; try ring
    | 1, 2 => simp only [edgeNormal_one]; rw [f4, f5, f6]; simp; field_simp; try ring
    | 2, 0 => simp only [edgeNormal_two]; rw [f7, f8, f9]; simp; field_simp; try ring
    | 2, 1 => simp only [edgeNormal_two]; rw [f7, f8, f9]; simp; field_simp; try ring
    | 2, 2 => simp only [edgeNormal_two]; rw [f7, f8, f9]; simp; field_simp; try ring
  -- T-edge-normal coordinates of a point of cone U, scaled by det U
  have key : ∀ y : Vec3, ∀ m : Fin 3,
      det3 (w 0) (w 1) (w 2) * dot (T.edgeNormal m) y = (D / ℓ) *
        (dot (U.edgeNormal m) y + τ * (dot (U.edgeNormal 0) y + dot (U.edgeNormal 1) y +
          dot (U.edgeNormal 2) y)) := by
    intro y m
    have h := cramer U y
    have e1' : dot (T.edgeNormal m) (fun i => det3 (U.v 0) (U.v 1) (U.v 2) * y i) =
        det3 (w 0) (w 1) (w 2) * dot (T.edgeNormal m) y := by
      show dot _ (fun i => det3 (w 0) (w 1) (w 2) * y i) = _
      unfold dot; ring
    rw [← e1', h, dot_comb3]
    show _ * dot (T.edgeNormal m) (w 0) + _ * dot (T.edgeNormal m) (w 1) +
      _ * dot (T.edgeNormal m) (w 2) = _
    rw [nw, nw, nw]
    fin_cases m <;> simp <;> ring
  have hDℓ : 0 < D / ℓ := div_pos hD hℓ0
  refine ⟨U, ⟨woff 0 1 (by decide), woff 1 2 (by decide), woff 2 0 (by decide)⟩, ?_, ?_⟩
  · intro y hy m
    have := key y m
    have h0 := hy 0; have h1 := hy 1; have h2 := hy 2; have hm := hy m
    have : 0 < det3 (w 0) (w 1) (w 2) * dot (T.edgeNormal m) y := by rw [key]; positivity
    exact pos_of_mul_pos_right this hDw.le
  obtain ⟨E, hEd⟩ : ∃ E : Set Vec3, E = (Ball ∩ openCone T) ∩ {y | (1 + 3 * τ) *
      dot (T.edgeNormal 0) y < τ * (dot (T.edgeNormal 0) y + dot (T.edgeNormal 1) y +
        dot (T.edgeNormal 2) y)} := ⟨_, rfl⟩
  have hEo : IsOpen E := by
    rw [hEd]
    refine (ball_isOpen.inter (openCone_isOpen T)).inter (isOpen_lt ?_ ?_)
    · exact continuous_const.mul (continuous_dot_left _)
    · exact continuous_const.mul (((continuous_dot_left _).add (continuous_dot_left _)).add
        (continuous_dot_left _))
  have hEne : E.Nonempty := by
    rw [hEd]
    obtain ⟨η, hηd⟩ : ∃ η, η = τ / (1 + 2 * τ) := ⟨_, rfl⟩
    have hη : 0 < η := by rw [hηd]; exact div_pos hτ0 (by linarith)
    have hηe : η * (1 + 2 * τ) = τ := by rw [hηd]; field_simp
    obtain ⟨z, hz⟩ : ∃ z : Vec3, z = fun i => η * T.v 0 i + 1 * T.v 1 i + 1 * T.v 2 i :=
      ⟨_, rfl⟩
    obtain ⟨q, hqd⟩ : ∃ q, q = dot z z := ⟨_, rfl⟩
    have hq : 0 ≤ q := by
      rw [hqd]; unfold dot
      exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = 1 / (q + 1) := ⟨_, rfl⟩
    have hδ : 0 < δ := by rw [hδd]; positivity
    have hδe : δ * (q + 1) = 1 := by rw [hδd]; field_simp
    refine ⟨fun i => δ * z i, ⟨⟨?_, fun m => ?_⟩, ?_⟩⟩
    · show dot _ _ < 1
      have : dot (fun i => δ * z i) (fun i => δ * z i) = δ ^ 2 * q := by
        rw [hqd]; unfold dot; ring
      rw [this]; nlinarith
    · have : dot (T.edgeNormal m) (fun i => δ * z i) = δ * dot (T.edgeNormal m) z := by
        unfold dot; ring
      rw [this, hz, dot_comb3]
      match m with
      | 0 => simp only [edgeNormal_zero]; rw [f1, f2, f3]; nlinarith [mul_pos hδ (mul_pos hη hD)]
      | 1 => simp only [edgeNormal_one]; rw [f4, f5, f6]; nlinarith [mul_pos hδ hD]
      | 2 => simp only [edgeNormal_two]; rw [f7, f8, f9]; nlinarith [mul_pos hδ hD]
    · show (1 + 3 * τ) * dot (T.edgeNormal 0) (fun i => δ * z i) < τ * (dot (T.edgeNormal 0)
        (fun i => δ * z i) + dot (T.edgeNormal 1) (fun i => δ * z i) +
          dot (T.edgeNormal 2) (fun i => δ * z i))
      have e : ∀ n : Vec3, dot n (fun i => δ * z i) =
          δ * (η * dot n (T.v 0) + 1 * dot n (T.v 1) + 1 * dot n (T.v 2)) := by
        intro n; rw [hz]; unfold dot; ring
      rw [e, e, e]; simp only [edgeNormal_zero, edgeNormal_one, edgeNormal_two]
      rw [f1, f2, f3, f4, f5, f6, f7, f8, f9]
      have : (1 + 3 * τ) * η < τ * (η + 2) := by nlinarith
      nlinarith [mul_pos hδ hD]
  refine ⟨E, hEo, hEne, ?_, ?_⟩
  · intro y hy; rw [hEd] at hy; exact ⟨hy.1.2, hy.1.1⟩
  · rw [Set.disjoint_left]
    intro y hy hyE
    rw [hEd] at hyE
    have hE := hyE.2
    simp only [Set.mem_setOf_eq] at hE
    have k0 := key y 0; have k1 := key y 1; have k2 := key y 2
    have a0 := hy 0; have a1 := hy 1; have a2 := hy 2
    have hm := mul_lt_mul_of_pos_left hE hDw
    nlinarith [mul_pos hDℓ a0, mul_pos hDℓ hτ0]

/-- **Strict volume comparison** against a reference triangle with larger edge cosine. -/
theorem cone_volume_gt_ref {T R : SphericalTriangle} {c c0 : ℝ}
    (hT : T.IsEquilateralWithEdgeCos c) (hR : R.IsEquilateralWithEdgeCos c0) (hc : c < c0)
    (hc0 : c0 < 1) : ∃ E : Set Vec3, IsOpen E ∧ E.Nonempty ∧
      volume (openCone R ∩ Ball) + volume E ≤ volume (openCone T ∩ Ball) := by
  obtain ⟨U, hU, hUT, E, hEo, hEne, hET, hdisj⟩ := shrink hT hc hc0
  refine ⟨E, hEo, hEne, ?_⟩
  calc volume (openCone R ∩ Ball) + volume E ≤ volume (openCone U ∩ Ball) + volume E :=
        add_le_add_left (coneMap_vol hR hU) _
    _ = volume ((openCone U ∩ Ball) ∪ E) :=
        (measure_union (hdisj.mono_left Set.inter_subset_left) hEo.measurableSet).symm
    _ ≤ volume (openCone T ∩ Ball) := by
        apply measure_mono
        apply Set.union_subset _ hET
        exact Set.inter_subset_inter_left _ hUT

end RP2

end

end SphereTriangles
