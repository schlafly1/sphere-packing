/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
local_L25 from what math's wleaf certificate proves (WHolds PL on the box bsL): either some
vertex of some triangle is strictly inside another triangle (contradicting disjointness, via
not_disjoint_of_vertex), or every |c_k| ≤ wc ≤ 2.5° (then local_H). The parameter slots are
discharged by starParam_bsT (Center/Kraw128). The certificate check itself is a hypothesis here.
-/
import N6.Local.Body
import N6.Center.Kraw128
import N6.Wedge.Local
import N6.Global.Pose
import RealFPGridXSound.W

namespace N6.LocalW

open Real Interval64 Interval64.KF RealFP RealFP.Grid SphereTriangles Matrix

set_option linter.concreteInstances false

/-- The 18 coordinates: the body coordinates of triangles 1..5, then θ*, t*, φ*. -/
noncomputable def xsOf (x : Fin 5 → ℝ × ℝ × ℝ) : List ℝ :=
  [(x 0).1, (x 0).2.1, (x 0).2.2, (x 1).1, (x 1).2.1, (x 1).2.2, (x 2).1, (x 2).2.1, (x 2).2.2,
   (x 3).1, (x 3).2.1, (x 3).2.2, (x 4).1, (x 4).2.1, (x 4).2.2,
   starParam.1, starParam.2.1, starParam.2.2]

theorem par_xsOf (x : Fin 5 → ℝ × ℝ × ℝ) :
    (θx (xsOf x), tx (xsOf x), φx (xsOf x)) = starParam := rfl

theorem isRot_frameD3 (k : Fin 6) : IsRot (frameD3 k) := N6.Wedge.RD3_eq k ▸ N6.Flex.isRot_RD3 k

theorem BM_xsOf (x : Fin 5 → ℝ × ℝ × ℝ) (k : Fin 6) : BM (xsOf x) k =
    Fin.cases (frameD3 0) (fun j : Fin 5 => frameD3 j.succ * rotX (x j).1 * rotY (x j).2.1 *
      rotZ (x j).2.2) k := by
  have hg : ∀ j : Fin 5, (xsOf x).getD (3 * j) 0 = (x j).1 ∧ (xsOf x).getD (3 * j + 1) 0 = (x j).2.1 ∧
      (xsOf x).getD (3 * j + 2) 0 = (x j).2.2 := by
    intro j; fin_cases j <;> exact ⟨rfl, rfl, rfl⟩
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · simp only [BM, Fin.cases_zero]
  · simp only [BM, Fin.cases_succ, (hg j).1, (hg j).2.1, (hg j).2.2]

theorem isRot_BM (x : Fin 5 → ℝ × ℝ × ℝ) (k : Fin 6) : IsRot (BM (xsOf x) k) := by
  rw [BM_xsOf]
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · exact isRot_frameD3 0
  · simp only [Fin.cases_succ]
    exact (((isRot_frameD3 _).mul (N6.Psatz.isRot_rotX _)).mul (isRot_rotY _)).mul (isRot_rotZ _)

theorem BM_vert (x : Fin 5 → ℝ × ℝ × ℝ) (k : Fin 6) (p : Fin 3) :
    BM (xsOf x) k *ᵥ refVerts thetaStar p = bodyVerts x k p := by
  rw [BM_xsOf]
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · simp only [Fin.cases_zero, bodyVerts, antiprismVerts]
  · simp only [Fin.cases_succ, bodyVerts]

theorem dv_vert (x : Fin 5 → ℝ × ℝ × ℝ) (i : Fin 6) (p : Fin 3) :
    dv (xsOf x) (body i (V0.getD p [])) = bodyVerts x i p := by
  rw [dv_body _ (par_xsOf x), dv_V0]; exact BM_vert x i p

theorem dv_norm (x : Fin 5 → ℝ × ℝ × ℝ) (j : Fin 6) (a : Fin 3) :
    dv (xsOf x) (body j (N0.getD a [])) = cross (bodyVerts x j a) (bodyVerts x j (a + 1)) := by
  rw [dv_body _ (par_xsOf x), dv_N0, ← (isRot_BM x j).cross]
  exact congrArg₂ cross (BM_vert x j a) (BM_vert x j (a + 1))

theorem d_gexpr' (x : Fin 5 → ℝ × ℝ × ℝ) (i j : Fin 6) (p a : Fin 3) :
    (gexpr i p j a).denote (xsOf x) =
      -dot (cross (bodyVerts x j a) (bodyVerts x j (a + 1))) (bodyVerts x i p) := by
  simp only [gexpr, d_eNeg, d_dotE, dv_norm, dv_vert]

/-! ### The box -/

theorem bsL_eq : bsL = [(-Wq, Wq), (-Wq, Wq), (-C60q, C60q), (-Wq, Wq), (-Wq, Wq), (-C60q, C60q),
    (-Wq, Wq), (-Wq, Wq), (-C60q, C60q), (-Wq, Wq), (-Wq, Wq), (-C60q, C60q),
    (-Wq, Wq), (-Wq, Wq), (-C60q, C60q),
    (3772935759651095 / 2251799813685248, 7545871519302191 / 4503599627370496),
    (578635620667003 / 562949953421312, 4629084965336025 / 4503599627370496),
    (8183066865430285 / 18014398509481984, 4091533432715143 / 9007199254740992)] := rfl

theorem deg25_le_W : deg 2.5 ≤ ((Wq : ℚ) : ℝ) := by
  rw [deg]; push_cast [Wq]; linarith [Real.pi_lt_d20]

theorem wc_le_deg25 : ((wcQ : ℚ) : ℝ) ≤ deg 2.5 := by
  rw [deg]; push_cast [wcQ]; linarith [Real.pi_gt_d20]

theorem deg60_le_C60 : deg 60 ≤ ((C60q : ℚ) : ℝ) := by
  rw [deg]; push_cast [C60q]; linarith [Real.pi_lt_d20]

theorem sym_box {y d : ℝ} {q : ℚ} (h : |y| ≤ d) (hd : d ≤ (q : ℝ)) :
    (((-q : ℚ) : ℝ) ≤ y ∧ y ≤ ((q : ℚ) : ℝ)) := by
  rw [abs_le] at h; push_cast; constructor <;> linarith [h.1, h.2]

theorem box_sub {y : ℝ} {a b c d : ℚ} (h : (c : ℝ) ≤ y ∧ y ≤ d) (h1 : a ≤ c) (h2 : d ≤ b) :
    (a : ℝ) ≤ y ∧ y ≤ b :=
  ⟨le_trans (by exact_mod_cast h1) h.1, le_trans h.2 (by exact_mod_cast h2)⟩

theorem xsOf_box (x : Fin 5 → ℝ × ℝ × ℝ)
    (hx : ∀ k, |(x k).1| ≤ deg 2.5 ∧ |(x k).2.1| ≤ deg 2.5 ∧ |(x k).2.2| ≤ deg 60) :
    InBoxes (xsOf x) bsL := by
  have hb : ∀ k, ((((-Wq : ℚ) : ℝ) ≤ (x k).1 ∧ (x k).1 ≤ ((Wq : ℚ) : ℝ)) ∧
      (((-Wq : ℚ) : ℝ) ≤ (x k).2.1 ∧ (x k).2.1 ≤ ((Wq : ℚ) : ℝ)) ∧
      (((-C60q : ℚ) : ℝ) ≤ (x k).2.2 ∧ (x k).2.2 ≤ ((C60q : ℚ) : ℝ))) := fun k =>
    ⟨sym_box (hx k).1 deg25_le_W, sym_box (hx k).2.1 deg25_le_W, sym_box (hx k).2.2 deg60_le_C60⟩
  have hs := N6.Center.starParam_bsT
  simp only [InBoxes, N6.Center.bsT, N6.Center.mT, List.map_cons, List.map_nil,
    List.forall₂_cons] at hs
  obtain ⟨h0, h1, h2, -⟩ := hs
  simp only [InBoxes, xsOf, bsL_eq, List.forall₂_cons, List.Forall₂.nil, and_true]
  exact ⟨(hb 0).1, (hb 0).2.1, (hb 0).2.2, (hb 1).1, (hb 1).2.1, (hb 1).2.2,
    (hb 2).1, (hb 2).2.1, (hb 2).2.2, (hb 3).1, (hb 3).2.1, (hb 3).2.2,
    (hb 4).1, (hb 4).2.1, (hb 4).2.2,
    box_sub h0 (by norm_num) (by norm_num), box_sub h1 (by norm_num) (by norm_num),
    box_sub h2 (by norm_num) (by norm_num)⟩

/-! ### local_L25 from the certificate's conclusion -/

theorem local_L25_of_cert (hcert : ∀ ys, InBoxes ys bsL → WHolds PL [] ys)
    (x : Fin 5 → ℝ × ℝ × ℝ)
    (hx : ∀ k, |(x k).1| ≤ deg 2.5 ∧ |(x k).2.1| ≤ deg 2.5 ∧ |(x k).2.2| ≤ deg 60)
    (P : TrianglePacking 6 cosEdgeStar) (hP : ∀ k p, (P.triangles k).v p = bodyVerts x k p) :
    x = 0 := by
  rcases hcert _ (xsOf_box x hx) with ⟨xa, hxa, hh⟩ | ⟨ta, hta, -⟩ | ⟨F, hF, -⟩
  · simp only [PL, List.mem_append, List.mem_map, List.mem_singleton] at hxa
    rcases hxa with ⟨s, hs, rfl⟩ | rfl
    · -- a vertex strictly inside another triangle
      exfalso
      simp only [slots, List.mem_flatMap, List.mem_range] at hs
      obtain ⟨i, hi, j, hj, hs⟩ := hs
      split_ifs at hs with hij
      · simp at hs
      simp only [List.mem_map, List.mem_range] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      have hneg : ∀ a : Fin 3, 0 < dot (cross (bodyVerts x ⟨j, hj⟩ a) (bodyVerts x ⟨j, hj⟩ (a + 1)))
          (bodyVerts x ⟨i, hi⟩ ⟨p, hp⟩) := by
        intro a
        have h := hh _ (List.mem_map.2 ⟨a.val, List.mem_range.2 a.isLt, rfl⟩)
        simp only [GAtom.Holds, GAtom.P, ite_true] at h
        have e := d_gexpr' x ⟨i, hi⟩ ⟨j, hj⟩ ⟨p, hp⟩ a
        have h2 : -dot (cross (bodyVerts x ⟨j, hj⟩ a) (bodyVerts x ⟨j, hj⟩ (a + 1)))
            (bodyVerts x ⟨i, hi⟩ ⟨p, hp⟩) ≤ ((STRICT : ℚ) : ℝ) := by rw [← e]; exact h
        have hS : ((STRICT : ℚ) : ℝ) < 0 := by norm_num [STRICT]
        linarith
      apply N6.Wedge.not_disjoint_of_vertex (P.triangles ⟨i, hi⟩) (P.triangles ⟨j, hj⟩) ⟨p, hp⟩ _
        (P.pairwise_disjoint _ _ (fun h => hij (Fin.mk.inj_iff.1 h)))
      intro k
      have hk2 : k + 2 = (k + 1) + 1 := by revert k; decide
      rw [N6.Global.edgeNormal_eq, hP, hP, hP, hk2]
      exact hneg (k + 1)
    · -- the hand-off box: |c_k| ≤ wc
      have hc : ∀ k : Fin 5, |(x k).2.2| ≤ deg 2.5 := by
        intro k
        have hu := hh { e := .var (3 * k.val + 2), upper := true, c := wcQ, ord := 1 }
          (List.mem_flatMap.2 ⟨k.val, List.mem_range.2 k.isLt, by simp⟩)
        have hl := hh { e := .var (3 * k.val + 2), upper := false, c := -wcQ, ord := 1 }
          (List.mem_flatMap.2 ⟨k.val, List.mem_range.2 k.isLt, by simp⟩)
        simp only [GAtom.Holds, GAtom.P, ite_true, ite_false, Bool.false_eq_true, IExpr.denote] at hu hl
        have ev : (xsOf x).getD (3 * k.val + 2) 0 = (x k).2.2 := by fin_cases k <;> rfl
        rw [ev] at hu hl
        push_cast at hl
        rw [abs_le]; constructor <;> linarith [wc_le_deg25]
      exact N6.Wedge.local_H x (fun k => ⟨(hx k).1, (hx k).2.1, hc k⟩) P hP
  · simp [PL] at hta
  · simp [PL] at hF

end N6.LocalW
