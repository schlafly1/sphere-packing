/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
a4: a holding tab atom of the N=6 global problem makes two triangles of the box0 gauge overlap.
Cases of TabHolds: (ii) caps w ≤ zlo contradicts the centre separation (pair_sep, cos zlo > cos 2r);
otherwise the witness atoms (Atoms) make the pair-frame triangles overlap, and (i) the pair frame
(Frame) transports this to T_i, T_j; (v) at w = π the pair-frame triangles lie in opposite
hemispheres, so no atom can hold.
-/
import N6.Tab.Atoms
import N6.Tab.Frame
import N6.Tab.CapNum
import N6.Global.Plain

namespace N6.Tab

open Real SphereTriangles Matrix Interval64 Interval64.KF RealFP RealFP.Grid N6.Global RealFP.N6.P6

set_option linter.concreteInstances false

theorem cos_zlo_gt : cos2r cT < Real.cos (CapN.zlo : ℝ) := by
  have h := RealFP.I128Q.prove_gt CapN.eG [] 0 .leaf CapN.g128 [] List.Forall₂.nil
  have e : CapN.eG.denote [] = Real.cos (CapN.zlo : ℝ) - cos2r cT := by
    simp [CapN.eG, CapN.eC, IExpr.denote, cos2r, cT, edgeCosOfAngle, thetaT_eq, CapN.th]
  rw [e] at h; push_cast at h; linarith

theorem zloR_eq : zloR hdr6 = (CapN.zlo : ℝ) := by
  unfold zloR Float.toReal; rw [CapN.zlo_eq]

theorem zlo_le_pi : (CapN.zlo : ℝ) ≤ π := by
  have := Real.pi_gt_three; simp only [CapN.zlo]; push_cast; linarith

theorem cos2r_lt_one : cos2r cT < 1 := by
  have h := hcT
  unfold cos2r; rw [div_lt_one (by linarith)]; linarith

theorem dot_neg_of_mem (T : SphericalTriangle) (n : Vec3) (h : ∀ j, dot n (T.v j) < 0) {x : Vec3}
    (hx : x ∈ T.openInterior) : dot n x < 0 := by
  have hc := cramer3_identity (T.v 0) (T.v 1) (T.v 2) n x
  have hd := T.pos_oriented
  have h0 := hx.2 0; have h1 := hx.2 1; have h2 := hx.2 2
  simp only [SphericalTriangle.edgeNormal_zero, SphericalTriangle.edgeNormal_one,
    SphericalTriangle.edgeNormal_two] at h0 h1 h2
  have m0 := mul_neg_of_pos_of_neg h0 (h 0)
  have m1 := mul_neg_of_pos_of_neg h1 (h 1)
  have m2 := mul_neg_of_pos_of_neg h2 (h 2)
  have : det3 (T.v 0) (T.v 1) (T.v 2) * dot n x < 0 := by rw [hc]; linarith
  exact neg_of_mul_neg_right this hd.le

theorem triC_z (j : Fin 3) : triC cT j 2 = Real.sqrt (1 - Real.sqrt ((1 - cT) * 2 / 3) ^ 2) := by
  fin_cases j <;> rfl

theorem cr_pos : 0 < Real.sqrt (1 - Real.sqrt ((1 - cT) * 2 / 3) ^ 2) := by
  have h := hcT
  apply Real.sqrt_pos.2
  rw [Real.sq_sqrt (by linarith)]; linarith

/-- **(v)**: at w = π the pair-frame triangles have disjoint interiors. -/
theorem hemi (a b : ℝ) : DisjointInteriors (PA a) (PB b π) := by
  rw [DisjointInteriors, Set.disjoint_left]
  intro x hA hB
  have h1 := dot_neg_of_mem (PA a) ![0, 0, -1] (fun j => by
    show dot ![0, 0, -1] (MA a *ᵥ triC cT j) < 0
    have := cr_pos
    have hz : (MA a *ᵥ triC cT j) 2 = triC cT j 2 := by
      simp [MA, rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, zero_add]
    rw [hz, triC_z]; linarith) hA
  have h2 := dot_neg_of_mem (PB b π) ez (fun j => by
    show dot ez (MB b π *ᵥ triC cT j) < 0
    have := cr_pos
    have hz : (MB b π *ᵥ triC cT j) 2 = -triC cT j 2 := by
      simp [MB, rotZ, rotY, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply]
    rw [dot_ez, hz, triC_z]; linarith) hB
  rw [dot_ez] at h2
  simp [dot] at h1
  linarith

/-- **a4, one pair**: a TabHolds with the pair-frame values of (T_i, T_j) makes them overlap. -/
theorem pair_case {Fi Fj : Matrix (Fin 3) (Fin 3) ℝ} (hi : IsRot Fi) (hj : IsRot Fj) (σi σj w : ℝ)
    (hsep : dot (Fi *ᵥ ez) (Fj *ᵥ ez) ≤ cos2r cT)
    (hw : w = arccos ((Fiᵀ *ᵥ (Fj *ᵥ ez)) 2))
    (h : TabHolds RealFP.N6.PairTab.qs hdr6 true true w σi ((Fiᵀ *ᵥ (Fj *ᵥ ez)) 1)
      ((Fiᵀ *ᵥ (Fj *ᵥ ez)) 0) σj ((Fjᵀ *ᵥ (Fi *ᵥ ez)) 1) ((Fjᵀ *ᵥ (Fi *ᵥ ez)) 0)) :
    ¬ DisjointInteriors (rotT (Fi * rotZ σi) (hi.mul (isRot_rotZ σi)) (triT cT hcT))
      (rotT (Fj * rotZ σj) (hj.mul (isRot_rotZ σj)) (triT cT hcT)) := by
  set u := Fiᵀ *ᵥ (Fj *ᵥ ez) with hu
  have hu2 : u 2 = dot (Fi *ᵥ ez) (Fj *ᵥ ez) := by rw [hu, tz_eq]
  have uu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    rw [hu]; exact unit_F (isRot_transpose hi) _ (by rw [hj.dot]; exact dot_ez_ez)
  have hb2 : -1 ≤ u 2 ∧ u 2 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2 + 1), sq_nonneg (u 2 - 1)]
  rcases h with hcap | ⟨a, b, ⟨K, ha⟩, ⟨K', hb⟩, hany⟩
  · exfalso
    rw [zloR_eq, hw] at hcap
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) zlo_le_pi hcap
    rw [Real.cos_arccos hb2.1 hb2.2] at hc
    have := cos_zlo_gt
    linarith
  · have hov := anyHolds_overlap a b w hany
    simp only [angOf, ite_true] at ha hb
    by_cases hρ : 0 < u 0 ^ 2 + u 1 ^ 2
    · rw [hw] at hov
      exact pair_transport hi hj σi σj a b K K' hρ ha hb hov
    · exfalso
      have h0 : u 0 ^ 2 + u 1 ^ 2 = 0 := le_antisymm (not_lt.1 hρ) (by positivity)
      have hsq : u 2 ^ 2 = 1 := by linarith
      have hf : (u 2 - 1) * (u 2 + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.1 hf with h1 | h1
      · have := cos2r_lt_one; linarith
      · have hwπ : w = π := by rw [hw, show u 2 = -1 by linarith, Real.arccos_neg_one]
        rw [hwπ] at hov
        exact hov (hemi a b)

/-! ### The box0 gauge -/

/-- Frames without spin: F_0 = 1, F_{j+1} = Rz(ψ_j)·Ry(t_j). -/
noncomputable def Fm (x : Fin 5 → ℝ × ℝ × ℝ) (k : Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  Fin.cases 1 (fun j => rotZ (x j).2.1 * rotY (x j).1) k

/-- Spins: σ_0 = 0, σ_{j+1} = (x j).2.2. -/
noncomputable def sg (x : Fin 5 → ℝ × ℝ × ℝ) (k : Fin 6) : ℝ := Fin.cases 0 (fun j => (x j).2.2) k

theorem isRot_Fm (x : Fin 5 → ℝ × ℝ × ℝ) (k : Fin 6) : IsRot (Fm x k) := by
  refine Fin.cases ?_ (fun j => ?_) k
  · exact IsRot.one
  · exact (isRot_rotZ _).mul (isRot_rotY _)

theorem poseM_eq (x : Fin 5 → ℝ × ℝ × ℝ) (k : Fin 6) : poseM x k = Fm x k * rotZ (sg x k) := by
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [poseM, Fm, sg, rotZ_zero]
  · rfl

/-- The gauge triangles T_k = F_k·Rz(σ_k)·tri(c_t). -/
noncomputable def TT (x : Fin 5 → ℝ × ℝ × ℝ) (k : Fin 6) : SphericalTriangle :=
  rotT (Fm x k * rotZ (sg x k)) ((isRot_Fm x k).mul (isRot_rotZ _)) (triT cT hcT)

theorem Fm_ez (x : Fin 5 → ℝ × ℝ × ℝ) (k : Fin 6) : Fm x k *ᵥ ez = centreN x k := by
  rw [centreN, poseM_eq, ← Matrix.mulVec_mulVec, rotZ_ez]

theorem xs15_get (x : Fin 5 → ℝ × ℝ × ℝ) (k : ℕ) (hk : k < 5) :
    (xs15 x).getD (3 * k) 0 = (x ⟨k, hk⟩).1 ∧ (xs15 x).getD (3 * k + 1) 0 = (x ⟨k, hk⟩).2.1 ∧
      (xs15 x).getD (3 * k + 2) 0 = (x ⟨k, hk⟩).2.2 := by
  interval_cases k <;> simp [xs15]

theorem uvec (ti pi tj pj : ℝ) : (rotZ pi * rotY ti)ᵀ *ᵥ ((rotZ pj * rotY tj) *ᵥ ez) =
    ![cos ti * sin tj * cos (pj - pi) - sin ti * cos tj, sin tj * sin (pj - pi),
      cos ti * cos tj + sin ti * sin tj * cos (pj - pi)] := by
  ext k; fin_cases k <;>
    simp [rotZ, rotY, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, ez,
      Matrix.transpose_apply, Real.cos_sub, Real.sin_sub] <;> ring

theorem Fvec (tj pj : ℝ) : (rotZ pj * rotY tj) *ᵥ ez = ![sin tj * cos pj, sin tj * sin pj, cos tj] := by
  ext k; fin_cases k <;>
    simp [rotZ, rotY, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, ez] <;> ring

theorem FvecT (tj pj : ℝ) : (rotZ pj * rotY tj)ᵀ *ᵥ ez = ![-sin tj, 0, cos tj] := by
  ext k; fin_cases k <;>
    simp [rotZ, rotY, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, ez,
      Matrix.transpose_apply] <;> nlinarith [Real.sin_sq_add_cos_sq pj]

theorem uvec0 (tj pj : ℝ) : (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ((rotZ pj * rotY tj) *ᵥ ez) =
    ![sin tj * cos pj, sin tj * sin pj, cos tj] := by
  ext k; fin_cases k <;>
    simp [rotZ, rotY, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, ez] <;> ring

theorem uvec0' (tj pj : ℝ) : (rotZ pj * rotY tj)ᵀ *ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ez) =
    ![-sin tj, 0, cos tj] := by
  ext k; fin_cases k <;>
    simp [rotZ, rotY, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, ez,
      Matrix.transpose_apply] <;> nlinarith [Real.sin_sq_add_cos_sq pj]

/-- **a4**: in the box0 gauge at c_t, a holding tab atom (table with witness atoms PairTab.qs and
header hdr6) makes two gauge triangles overlap. -/
theorem tab_overlap {x : Fin 5 → ℝ × ℝ × ℝ} (hB : Box0R cT x) {ta : TabAtom} (hta : ta ∈ tabAtoms)
    {T : XTab} (hq : T.qs = RealFP.N6.PairTab.qs) (hh : T.hdr = hdr6)
    (h : TabAtomHolds ta T (xs15 x)) : ∃ i j : Fin 6, i ≠ j ∧ ¬ DisjointInteriors (TT x i) (TT x j) := by
  simp only [tabAtoms, List.mem_map] at hta
  obtain ⟨⟨i, j⟩, hp, rfl⟩ := hta
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq] at hp
  obtain ⟨i', hi', j', ⟨hj', hij'⟩, rfl, rfl⟩ := hp
  have sep := fun (a b : Fin 6) (hab : a ≠ b) => pair_sep hB a b hab
  rcases i' with _ | i'
  · -- the pole
    obtain ⟨j'', rfl⟩ : ∃ j'', j' = j'' + 1 := ⟨j' - 1, by omega⟩
    have hj5 : j'' < 5 := by omega
    obtain ⟨g1, g2, g3⟩ := xs15_get x j'' hj5
    simp only [List.getD_eq_getElem?_getD] at g1 g2 g3
    refine ⟨0, Fin.succ ⟨j'', hj5⟩, (Fin.succ_ne_zero _).symm, ?_⟩
    have hsep := sep 0 (Fin.succ ⟨j'', hj5⟩) (Fin.succ_ne_zero _).symm
    rw [← Fm_ez, ← Fm_ez] at hsep
    have ht := hB.t_mem ⟨j'', hj5⟩
    simp only [TabAtomHolds] at h
    rw [hq, hh] at h
    refine pair_case (isRot_Fm x 0) (isRot_Fm x _) (sg x 0) (sg x _) _ hsep ?_
      (by convert h using 1 <;>
            simp [Fm, sg, pairExprs, tri, IExpr.denote, g1, g2, g3, rotZ, rotY, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, Matrix.transpose_apply, ez, Real.cos_sub, Real.sin_sub] <;>
            first | ring | nlinarith [Real.sin_sq_add_cos_sq (x ⟨j'', hj5⟩).2.1])
    simp [Fm, pairExprs, tri, IExpr.denote, g1, rotZ, rotY, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, Matrix.transpose_apply, ez, Real.cos_sub, Real.sin_sub]
    exact (Real.arccos_cos ht.1 ht.2).symm
  · have hi5 : i' + 1 < 5 := by omega
    obtain ⟨j'', rfl⟩ : ∃ j'', j' = j'' + 1 := ⟨j' - 1, by omega⟩
    have hj5 : j'' < 5 := by omega
    obtain ⟨f1, f2, f3⟩ := xs15_get x i' (by omega)
    obtain ⟨g1, g2, g3⟩ := xs15_get x j'' hj5
    simp only [List.getD_eq_getElem?_getD] at f1 f2 f3 g1 g2 g3
    have hne : Fin.succ (⟨i', by omega⟩ : Fin 5) ≠ Fin.succ ⟨j'', hj5⟩ := by
      intro e; have := congrArg Fin.val (Fin.succ_injective _ e); simp at this; omega
    refine ⟨Fin.succ ⟨i', by omega⟩, Fin.succ ⟨j'', hj5⟩, hne, ?_⟩
    have hsep := sep _ _ hne
    rw [← Fm_ez, ← Fm_ez] at hsep
    simp only [TabAtomHolds] at h
    rw [hq, hh] at h
    refine pair_case (isRot_Fm x _) (isRot_Fm x _) (sg x _) (sg x _) _ hsep ?_
      (by convert h using 1 <;>
            simp [Fm, sg, pairExprs, tri, IExpr.denote, f1, f2, f3, g1, g2, g3, rotZ, rotY, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, Matrix.transpose_apply, ez, Real.cos_sub, Real.sin_sub] <;> ring)
    simp [Fm, pairExprs, tri, IExpr.denote, f1, f2, g1, g2, rotZ, rotY, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, Matrix.transpose_apply, ez, Real.cos_sub, Real.sin_sub]
    congr 1; ring

end N6.Tab
