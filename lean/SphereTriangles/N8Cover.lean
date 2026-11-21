/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  N = 8, equality case of the volume argument: at `c = 0` the eight closed triangle cones
  cover all of ℝ³ (equivalently, the eight closed octant triangles cover S²).
-/
module

public import SphereTriangles.N8Attain
public meta import SphereTriangles.N8Attain


@[expose] public section

namespace SphereTriangles

open SphericalTriangle MeasureTheory

noncomputable section

namespace N8

/-- For an octant-shaped triangle (`c = 0`), `vol (Oct ∩ B) ≤ vol (cone T ∩ B)`
    (the vertex matrix is orthogonal and maps `Oct ∩ B` into `cone T ∩ B`). -/
theorem cone_volume_ge_zero {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0) :
    volume (Oct ∩ Ball) ≤ volume (openCone T ∩ Ball) := by
  obtain ⟨h01, h12, h20⟩ := hT
  have h10 : dot (T.v 1) (T.v 0) = 0 := by rw [dot_comm]; exact h01
  have h21 : dot (T.v 2) (T.v 1) = 0 := by rw [dot_comm]; exact h12
  have h02 : dot (T.v 0) (T.v 2) = 0 := by rw [dot_comm]; exact h20
  have u0 := T.unit_vertices 0; have u1 := T.unit_vertices 1; have u2 := T.unit_vertices 2
  have hD := T.pos_oriented
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := cross_dot_facts (T.v 0) (T.v 1) (T.v 2)
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M = Matrix.of fun i k => T.v k i := ⟨_, rfl⟩
  have Mx : ∀ x : Vec3, Matrix.toLin' M x =
      fun i => x 0 * T.v 0 i + x 1 * T.v 1 i + x 2 * T.v 2 i := by
    intro x; funext i; rw [toLin_apply]; simp only [hM, Matrix.of_apply]; ring
  have hdetM : |M.det| = 1 := by
    have e : M.det = det3 (T.v 0) (T.v 1) (T.v 2) := by
      rw [Matrix.det_fin_three]; simp only [hM, Matrix.of_apply]
      unfold det3 dot cross
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]; ring
    have g2 := det3_sq_gram (T.v 0) (T.v 1) (T.v 2)
    rw [u0, u1, u2, h01, h02, h12] at g2
    rw [e, abs_of_pos hD]
    have hf : (det3 (T.v 0) (T.v 1) (T.v 2) - 1) * (det3 (T.v 0) (T.v 1) (T.v 2) + 1) = 0 := by
      linear_combination g2
    rcases mul_eq_zero.1 hf with h | h
    · linarith
    · linarith
  have himg : (Matrix.toLin' M) '' (Oct ∩ Ball) ⊆ openCone T ∩ Ball := by
    rintro _ ⟨x, ⟨hx, hb⟩, rfl⟩
    have p0 := hx 0; have p1 := hx 1; have p2 := hx 2
    refine ⟨fun m => ?_, ?_⟩
    · rw [Mx, dot_comb3]
      match m with
      | 0 => simp only [edgeNormal_zero]; rw [f1, f2, f3]; nlinarith [mul_pos p0 hD]
      | 1 => simp only [edgeNormal_one]; rw [f4, f5, f6]; nlinarith [mul_pos p1 hD]
      | 2 => simp only [edgeNormal_two]; rw [f7, f8, f9]; nlinarith [mul_pos p2 hD]
    · show dot _ _ < 1
      rw [Mx, dot_comb3_self, u0, u1, u2, h01, h02, h12]
      simp only [Ball, Set.mem_setOf_eq, dot] at hb; nlinarith [hb]
  calc volume (Oct ∩ Ball) = volume ((Matrix.toLin' M) '' (Oct ∩ Ball)) :=
        (vol_image M hdetM _).symm
    _ ≤ _ := measure_mono himg

/-- **N = 8 covering (equality case).** In every packing of 8 octant-sized triangles
    (`c = 0`), every point of ℝ³ lies in one of the eight closed cones. -/
theorem n8_cover (P : EightTrianglePacking 0) (x : Vec3) :
    ∃ i, ∀ k, 0 ≤ dot ((P.triangles i).edgeNormal k) x := by
  by_contra hno
  push_neg at hno
  choose kk hkk using hno
  obtain ⟨q, hqd⟩ : ∃ q, q = dot x x := ⟨_, rfl⟩
  have hq : 0 ≤ q := by
    rw [hqd]; unfold dot
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = 1 / (q + 1) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδd]; positivity
  have hδe : δ * (q + 1) = 1 := by rw [hδd]; field_simp
  obtain ⟨U, hUd⟩ : ∃ U : Set Vec3,
      U = Ball ∩ {y | ∀ i, dot ((P.triangles i).edgeNormal (kk i)) y < 0} := ⟨_, rfl⟩
  have hUo : IsOpen U := by
    rw [hUd]
    refine ball_isOpen.inter ?_
    have : {y : Vec3 | ∀ i, dot ((P.triangles i).edgeNormal (kk i)) y < 0} =
        ⋂ i, {y | dot ((P.triangles i).edgeNormal (kk i)) y < 0} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_dot_left _) continuous_const
  have hUne : U.Nonempty := by
    refine ⟨fun j => δ * x j, ?_⟩
    rw [hUd]
    refine ⟨?_, fun i => ?_⟩
    · show dot _ _ < 1
      have : dot (fun j => δ * x j) (fun j => δ * x j) = δ ^ 2 * q := by rw [hqd]; unfold dot; ring
      rw [this]; nlinarith
    · show dot _ (fun j => δ * x j) < 0
      have : dot ((P.triangles i).edgeNormal (kk i)) (fun j => δ * x j) =
          δ * dot ((P.triangles i).edgeNormal (kk i)) x := by unfold dot; ring
      rw [this]; exact mul_neg_of_pos_of_neg hδ (hkk i)
  set V := volume (Oct ∩ Ball)
  set C : Fin 8 → Set Vec3 := fun i => openCone (P.triangles i) ∩ Ball
  have hdisj : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    exact ((openCone_disjoint (P.pairwise_disjoint i j hij)).mono Set.inter_subset_left
      Set.inter_subset_left)
  have hmeas : ∀ i, MeasurableSet (C i) := fun i =>
    ((openCone_isOpen _).inter ball_isOpen).measurableSet
  have hUC : Disjoint (⋃ i, C i) U := by
    rw [Set.disjoint_iUnion_left]; intro i
    rw [Set.disjoint_left]; intro y hy hU
    rw [hUd] at hU
    have := hy.1 (kk i); have := hU.2 i; linarith
  have hsum : (∑ i, volume (C i)) + volume U ≤ volume Ball := by
    rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion hdisj hmeas,
      ← measure_union hUC hUo.measurableSet]
    apply measure_mono
    apply Set.union_subset (Set.iUnion_subset fun i => Set.inter_subset_right)
    rw [hUd]; exact Set.inter_subset_left
  have hlow : ∑ _i : Fin 8, V ≤ ∑ i, volume (C i) :=
    Finset.sum_le_sum fun i _ => cone_volume_ge_zero (P.equilateral i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlow
  have hV : 8 * V ≠ ⊤ := by
    apply ne_of_lt
    calc 8 * V ≤ 8 * volume Ball := by gcongr; exact measure_mono Set.inter_subset_right
      _ < ⊤ := ENNReal.mul_lt_top (by norm_num) ball_finite
  have hpos : volume U ≠ 0 := (hUo.measure_pos volume hUne).ne'
  have h1 := ENNReal.lt_add_right hV hpos
  push_cast at hlow
  have hchain : 8 * V + volume U ≤ 8 * V := by
    calc
      8 * V + volume U ≤ (∑ i, volume (C i)) + volume U := by gcongr
      _ ≤ volume Ball := hsum
      _ ≤ 8 * V := ball_le_eight
  exact absurd (lt_of_lt_of_le h1 hchain) (lt_irrefl _)

end N8

end

end SphereTriangles
