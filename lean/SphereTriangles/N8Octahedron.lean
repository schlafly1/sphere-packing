/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  N = 8 congruent equilateral spherical triangles: the octahedral (octant) packing is optimal.

  `n8_packing_cos_edge_nonneg`: every packing of 8 congruent equilateral spherical triangles
  with pairwise disjoint interiors has edge cosine `c ≥ 0` (side `a ≤ 90°`).
  `n8_octant_packing`: the 8 coordinate octants form such a packing with `c = 0`.

  Proof of the bound (volume, no Girard formula needed). Work with the open cones over the
  triangles intersected with the open unit ball `B`, under Lebesgue measure on ℝ³.
  * `B` is covered by the 8 sign-images of `Oct ∩ B` plus the (null) coordinate planes,
    so `vol B ≤ 8 · vol (Oct ∩ B)`.
  * If `c < 0`, write `u_k = v_k + τ g` (`g = v₀+v₁+v₂`) with `τ > 0` chosen so that the `u_k`
    are pairwise orthogonal; normalising gives an orthogonal matrix `M` (|det M| = 1) with
    `M (Oct ∩ B) ⊆ cone T ∩ B`, and `cone T ∩ B` additionally contains a nonempty open set `E`
    disjoint from `M (Oct ∩ B)`. Hence `vol (cone T ∩ B) ≥ vol (Oct ∩ B) + vol E` with
    `vol E > 0`.
  * The 8 cones are pairwise disjoint, so `8 vol(Oct ∩ B) + Σ vol Eᵢ ≤ vol B ≤ 8 vol(Oct ∩ B)`,
    contradiction.
-/
module

public import SphereTriangles.SeparationBound
public meta import SphereTriangles.SeparationBound
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public meta import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar


@[expose] public section

namespace SphereTriangles

open SphericalTriangle MeasureTheory

noncomputable section

namespace N8

/-- A packing of 8 congruent equilateral spherical triangles with edge cosine `cos_a`. -/
structure EightTrianglePacking (cos_a : ℝ) where
  triangles : Fin 8 → SphericalTriangle
  equilateral : ∀ i : Fin 8, (triangles i).IsEquilateralWithEdgeCos cos_a
  pairwise_disjoint : ∀ i j : Fin 8, i ≠ j → DisjointInteriors (triangles i) (triangles j)

def Oct : Set Vec3 := {x | ∀ i, 0 < x i}
def Ball : Set Vec3 := {x | dot x x < 1}

lemma continuous_dot_self : Continuous fun x : Vec3 => dot x x := by
  unfold dot; fun_prop

lemma ball_isOpen : IsOpen Ball := isOpen_lt continuous_dot_self continuous_const

lemma ball_finite : volume Ball < ⊤ := by
  apply Bornology.IsBounded.measure_lt_top
  apply (Metric.isBounded_closedBall (x := (0 : Vec3)) (r := 1)).subset
  intro x hx
  simp only [Ball, Set.mem_setOf_eq, dot] at hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; rw [Real.norm_eq_abs, abs_le]
  have h0 := sq_nonneg (x 0); have h1 := sq_nonneg (x 1); have h2 := sq_nonneg (x 2)
  match i with
  | 0 => constructor <;> nlinarith
  | 1 => constructor <;> nlinarith
  | 2 => constructor <;> nlinarith

lemma toLin_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Vec3) (i : Fin 3) :
    Matrix.toLin' M x i = M i 0 * x 0 + M i 1 * x 1 + M i 2 * x 2 := by
  rw [Matrix.toLin'_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]

lemma vol_image (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : |M.det| = 1) (s : Set Vec3) :
    volume ((Matrix.toLin' M) '' s) = volume s := by
  rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin', hM]; simp

lemma plane_null (i : Fin 3) : volume {x : Vec3 | x i = 0} = 0 := by
  have : {x : Vec3 | x i = 0} = (LinearMap.ker (LinearMap.proj i : Vec3 →ₗ[ℝ] ℝ) : Set Vec3) := by
    ext x; simp
  rw [this]; apply Measure.addHaar_submodule
  intro h; have := (Submodule.eq_top_iff'.1 h) (Pi.single i 1); simp at this

def sg (b : Bool) : ℝ := if b then 1 else -1

def signMat (b : Fin 3 → Bool) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i => sg (b i)

lemma signMat_det (b : Fin 3 → Bool) : |(signMat b).det| = 1 := by
  rw [signMat, Matrix.det_diagonal, Finset.abs_prod]
  apply Finset.prod_eq_one; intro i _; unfold sg; split_ifs <;> simp

/-- `vol B ≤ 8 · vol (Oct ∩ B)`. -/
lemma ball_le_eight : volume Ball ≤ 8 * volume (Oct ∩ Ball) := by
  have hcov : Ball ⊆ (⋃ b : Fin 3 → Bool, (Matrix.toLin' (signMat b)) '' (Oct ∩ Ball)) ∪
      ⋃ i : Fin 3, {x : Vec3 | x i = 0} := by
    intro x hx
    by_cases hz : ∃ i, x i = 0
    · obtain ⟨i, hi⟩ := hz; exact Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩)
    · push_neg at hz
      left
      refine Set.mem_iUnion.2 ⟨fun i => decide (0 < x i), fun i => sg (decide (0 < x i)) * x i,
        ⟨fun i => ?_, ?_⟩, ?_⟩
      · show 0 < sg (decide (0 < x i)) * x i
        unfold sg; split_ifs with h
        · simp at h; linarith
        · simp at h; have := hz i; have : x i < 0 := lt_of_le_of_ne h this; linarith
      · have e : ∀ i, sg (decide (0 < x i)) * x i * (sg (decide (0 < x i)) * x i) = x i * x i := by
          intro i; unfold sg; split_ifs <;> ring
        simp only [Ball, Set.mem_setOf_eq, dot] at hx ⊢; rw [e, e, e]; exact hx
      · funext i
        rw [toLin_apply]
        simp only [signMat, Matrix.diagonal_apply]
        have e : ∀ i, sg (decide (0 < x i)) * (sg (decide (0 < x i)) * x i) = x i := by
          intro i; unfold sg; split_ifs <;> ring
        match i with
        | 0 => simp [e]
        | 1 => simp [e]
        | 2 => simp [e]
  calc volume Ball ≤ volume ((⋃ b : Fin 3 → Bool, (Matrix.toLin' (signMat b)) '' (Oct ∩ Ball)) ∪
        ⋃ i : Fin 3, {x : Vec3 | x i = 0}) := measure_mono hcov
    _ ≤ volume (⋃ b : Fin 3 → Bool, (Matrix.toLin' (signMat b)) '' (Oct ∩ Ball)) +
        volume (⋃ i : Fin 3, {x : Vec3 | x i = 0}) := measure_union_le _ _
    _ ≤ (∑ b : Fin 3 → Bool, volume ((Matrix.toLin' (signMat b)) '' (Oct ∩ Ball))) +
        ∑ i : Fin 3, volume {x : Vec3 | x i = 0} :=
          add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _)
    _ = 8 * volume (Oct ∩ Ball) := by
          simp only [vol_image _ (signMat_det _), plane_null, Finset.sum_const_zero, add_zero,
            Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          norm_num

/-! ### Geometry of a single obtuse-sided equilateral triangle -/

lemma cross_coords (u v : Vec3) :
    cross u v 0 = u 1 * v 2 - u 2 * v 1 ∧
    cross u v 1 = u 2 * v 0 - u 0 * v 2 ∧
    cross u v 2 = u 0 * v 1 - u 1 * v 0 := by
  unfold cross
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]

lemma dot_cross_eq (u v w : Vec3) :
    dot (cross u v) w = u 1 * v 2 * w 0 - u 2 * v 1 * w 0 +
      (u 2 * v 0 * w 1 - u 0 * v 2 * w 1) + (u 0 * v 1 * w 2 - u 1 * v 0 * w 2) := by
  unfold dot
  obtain ⟨h0, h1, h2⟩ := cross_coords u v
  rw [h0, h1, h2]
  ring

lemma cross_dot_facts (a b c : Vec3) :
    dot (cross b c) a = det3 a b c ∧ dot (cross b c) b = 0 ∧ dot (cross b c) c = 0 ∧
    dot (cross c a) b = det3 a b c ∧ dot (cross c a) c = 0 ∧ dot (cross c a) a = 0 ∧
    dot (cross a b) c = det3 a b c ∧ dot (cross a b) a = 0 ∧ dot (cross a b) b = 0 := by
  have hdet : det3 a b c = a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) +
      a 2 * (b 0 * c 1 - b 1 * c 0) := by
    unfold det3
    rw [dot_cross_eq]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dot_cross_eq, hdet]; ring
  · rw [dot_cross_eq]; ring
  · rw [dot_cross_eq]; ring
  · rw [dot_cross_eq, hdet]; ring
  · rw [dot_cross_eq]; ring
  · rw [dot_cross_eq]; ring
  · unfold det3; rw [dot_cross_eq]
  · rw [dot_cross_eq]; ring
  · rw [dot_cross_eq]; ring

lemma dot_comb3 (n a b c : Vec3) (x y z : ℝ) :
    dot n (fun i => x * a i + y * b i + z * c i) = x * dot n a + y * dot n b + z * dot n c := by
  unfold dot; ring

lemma dot_comb3_self (a b c : Vec3) (x y z : ℝ) :
    dot (fun i => x * a i + y * b i + z * c i) (fun i => x * a i + y * b i + z * c i) =
      x ^ 2 * dot a a + y ^ 2 * dot b b + z ^ 2 * dot c c + 2 * x * y * dot a b
        + 2 * x * z * dot a c + 2 * y * z * dot b c := by
  unfold dot; ring

set_option maxHeartbeats 2000000 in
theorem cone_volume_gt {T : SphericalTriangle} {c : ℝ} (hT : T.IsEquilateralWithEdgeCos c)
    (hc : c < 0) : ∃ E : Set Vec3, IsOpen E ∧ E.Nonempty ∧
      volume (Oct ∩ Ball) + volume E ≤ volume (openCone T ∩ Ball) := by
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
  -- τ > 0 with (1+2c)(3τ²+2τ) = -c
  have h12c : 0 < 1 + 2 * c := by linarith
  obtain ⟨τ, hτ0, hτ⟩ : ∃ τ : ℝ, 0 < τ ∧ (1 + 2 * c) * (3 * τ ^ 2 + 2 * τ) = -c := by
    obtain ⟨κ, hκd⟩ : ∃ κ, κ = -c / (1 + 2 * c) := ⟨_, rfl⟩
    have hκ : 0 < κ := by rw [hκd]; exact div_pos (by linarith) h12c
    have hκe : (1 + 2 * c) * κ = -c := by rw [hκd]; field_simp
    refine ⟨(Real.sqrt (1 + 3 * κ) - 1) / 3, ?_, ?_⟩
    · have : 1 < Real.sqrt (1 + 3 * κ) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith
      linarith
    · have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 3 * κ by linarith)
      rw [← hκe]; congr 1; nlinarith
  obtain ⟨ℓ, hℓ0, hℓ⟩ : ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ^ 2 = 1 - c :=
    ⟨Real.sqrt (1 - c), Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  -- columns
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
    linear_combination hτ
  have woff : ∀ k l : Fin 3, k ≠ l → dot (w k) (w l) = 0 := by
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
    rw [hvkl]; rw [div_eq_zero_iff]; left; linear_combination hτ
  -- the matrix
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M = Matrix.of fun i k => w k i := ⟨_, rfl⟩
  have Mx : ∀ x : Vec3, Matrix.toLin' M x = fun i => x 0 * w 0 i + x 1 * w 1 i + x 2 * w 2 i := by
    intro x; funext i; rw [toLin_apply]; simp only [hM, Matrix.of_apply]; ring
  have hdetM : |M.det| = 1 := by
    have e : M.det = det3 (w 0) (w 1) (w 2) := by
      rw [Matrix.det_fin_three]; simp only [hM, Matrix.of_apply]
      unfold det3 dot cross
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]; ring
    have g2 := det3_sq_gram (w 0) (w 1) (w 2)
    rw [wdiag 0, wdiag 1, wdiag 2, woff 0 1 (by decide), woff 0 2 (by decide),
      woff 1 2 (by decide)] at g2
    rw [e]
    have : |det3 (w 0) (w 1) (w 2)| ^ 2 = 1 := by rw [sq_abs, g2]; ring
    have h0 := abs_nonneg (det3 (w 0) (w 1) (w 2))
    have hf : (|det3 (w 0) (w 1) (w 2)| - 1) * (|det3 (w 0) (w 1) (w 2)| + 1) = 0 := by
      linear_combination this
    rcases mul_eq_zero.1 hf with h | h
    · linarith
    · linarith
  have Mdot : ∀ x : Vec3, dot (Matrix.toLin' M x) (Matrix.toLin' M x) = dot x x := by
    intro x; rw [Mx, dot_comb3_self, wdiag, wdiag, wdiag, woff 0 1 (by decide),
      woff 0 2 (by decide), woff 1 2 (by decide)]; unfold dot; ring
  -- edge-normal coordinates of M x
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
  have nMx : ∀ x : Vec3, ∀ m : Fin 3, dot (T.edgeNormal m) (Matrix.toLin' M x) =
      (D / ℓ) * (x m + τ * (x 0 + x 1 + x 2)) := by
    intro x m; rw [Mx, dot_comb3, nw, nw, nw]
    match m with
    | 0 => simp; ring
    | 1 => simp; ring
    | 2 => simp; ring
  have hDℓ : 0 < D / ℓ := div_pos hD hℓ0
  -- image inside the cone ∩ ball
  have himg : (Matrix.toLin' M) '' (Oct ∩ Ball) ⊆ openCone T ∩ Ball := by
    rintro _ ⟨x, ⟨hx, hb⟩, rfl⟩
    refine ⟨fun m => ?_, ?_⟩
    · rw [nMx]; have := hx 0; have := hx 1; have := hx 2; have := hx m; positivity
    · show dot _ _ < 1; rw [Mdot]; exact hb
  -- the extra open set
  obtain ⟨E, hEd⟩ : ∃ E : Set Vec3, E = (Ball ∩ openCone T) ∩ {y | (1 + 3 * τ) * dot (T.edgeNormal 0) y <
      τ * (dot (T.edgeNormal 0) y + dot (T.edgeNormal 1) y + dot (T.edgeNormal 2) y)} :=
    ⟨_, rfl⟩
  have hEo : IsOpen E := by
    rw [hEd]
    refine (ball_isOpen.inter (openCone_isOpen T)).inter (isOpen_lt ?_ ?_)
    · exact continuous_const.mul (continuous_dot_left _)
    · exact continuous_const.mul (((continuous_dot_left _).add (continuous_dot_left _)).add
        (continuous_dot_left _))
  have hEdisj : Disjoint ((Matrix.toLin' M) '' (Oct ∩ Ball)) E := by
    rw [hEd]
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨hx, _⟩, rfl⟩ ⟨_, hE⟩
    simp only [Set.mem_setOf_eq, nMx] at hE
    have := hx 0
    nlinarith [mul_pos hDℓ this, mul_pos hDℓ hτ0]
  have hEne : E.Nonempty := by
    rw [hEd]
    obtain ⟨η, hηd⟩ : ∃ η, η = τ / (1 + 2 * τ) := ⟨_, rfl⟩
    have hη : 0 < η := by rw [hηd]; exact div_pos hτ0 (by linarith)
    have hηe : η * (1 + 2 * τ) = τ := by rw [hηd]; field_simp
    obtain ⟨z, hz⟩ : ∃ z : Vec3, z = fun i => η * T.v 0 i + 1 * T.v 1 i + 1 * T.v 2 i := ⟨_, rfl⟩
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
      -- (1+3τ) η < τ (η + 2)  ⇔  η (1 + 2τ) < 2τ
      have : (1 + 3 * τ) * η < τ * (η + 2) := by nlinarith
      nlinarith [mul_pos hδ hD]
  refine ⟨E, hEo, hEne, ?_⟩
  calc volume (Oct ∩ Ball) + volume E
      = volume ((Matrix.toLin' M) '' (Oct ∩ Ball)) + volume E := by rw [vol_image M hdetM]
    _ = volume ((Matrix.toLin' M) '' (Oct ∩ Ball) ∪ E) :=
        (measure_union hEdisj hEo.measurableSet).symm
    _ ≤ volume (openCone T ∩ Ball) := by
        apply measure_mono
        apply Set.union_subset himg
        intro y hy; rw [hEd] at hy; exact ⟨hy.1.2, hy.1.1⟩

/-- **N = 8 upper bound.** Every packing of 8 congruent equilateral spherical triangles has
    edge cosine `c ≥ 0`, i.e. side `a ≤ 90°` (vertex angle `θ ≤ 90°`). -/
theorem n8_packing_cos_edge_nonneg {c : ℝ} (P : EightTrianglePacking c) : 0 ≤ c := by
  by_contra hc
  push_neg at hc
  choose E hEo hEne hE using fun i => cone_volume_gt (P.equilateral i) hc
  set V := volume (Oct ∩ Ball)
  set C : Fin 8 → Set Vec3 := fun i => openCone (P.triangles i) ∩ Ball
  have hdisj : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    exact ((openCone_disjoint (P.pairwise_disjoint i j hij)).mono Set.inter_subset_left
      Set.inter_subset_left)
  have hmeas : ∀ i, MeasurableSet (C i) := fun i =>
    ((openCone_isOpen _).inter ball_isOpen).measurableSet
  have hsum : ∑ i, volume (C i) ≤ volume Ball := by
    rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion hdisj hmeas]
    exact measure_mono (Set.iUnion_subset fun i => Set.inter_subset_right)
  have hlow : ∑ i : Fin 8, (V + volume (E i)) ≤ ∑ i, volume (C i) :=
    Finset.sum_le_sum fun i _ => hE i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hlow
  have hV : 8 * V ≠ ⊤ := by
    apply ne_of_lt
    calc 8 * V ≤ 8 * volume Ball := by gcongr; exact measure_mono Set.inter_subset_right
      _ < ⊤ := ENNReal.mul_lt_top (by norm_num) ball_finite
  have hpos : (∑ i, volume (E i)) ≠ 0 := by
    apply ne_of_gt
    calc (0 : ENNReal) < volume (E 0) := (hEo 0).measure_pos volume (hEne 0)
      _ ≤ ∑ i, volume (E i) :=
          Finset.single_le_sum (f := fun i => volume (E i)) (fun i _ => zero_le)
            (Finset.mem_univ 0)
  have h1 := ENNReal.lt_add_right hV hpos
  have h2 := ball_le_eight
  push_cast at hlow
  exact absurd (lt_of_lt_of_le h1 (hlow.trans (hsum.trans h2))) (lt_irrefl _)

end N8

end

end SphereTriangles
