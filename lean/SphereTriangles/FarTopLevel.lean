/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 14 (item 2): top-level `BoxCoverMod` for concrete poses.
  Reference poses R i u (per item and bin, with inverses Ri) whose pairwise relative rotations
  have exact ZYZ angles (A, D, B); actual poses within w i u of their bin's reference.
  Then β, σ, d are within eb ≥ π(wᵢ+wⱼ)/(2/3), es ≥ same, ed ≥ wᵢ+wⱼ of (−A, D, B), and a
  `Cover9` of each pair list closes `BoxCoverMod T (S.toFrame hdr) ub cb bin`.
-/
module

public import SphereTriangles.FarKnownRef
public meta import SphereTriangles.FarKnownRef
public import SphereTriangles.FarBoxCover
public meta import SphereTriangles.FarBoxCover


@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.Far SphereTriangles.AtomGlue

variable {Cfg : Type} {n M : ℕ}

lemma ref_d {Pi Pj Qi : Rot} {a d b : ℝ} (l : ∀ x, Qi.app (Pi.app x) = x)
    (hrel : ∀ x, Qi.app (Pj.app x) = (rotZ a).app ((rotY d).app ((rotZ b).app x)))
    (h0 : 0 ≤ d) (h1 : d ≤ Real.pi) : sdist (Pi.app (ev 2)) (Pj.app (ev 2)) = d := by
  unfold sdist
  rw [← Qi.dot_app, l, hrel, rel_e2, show ∀ y : Vec3, dot (ev 2) y = dot y (ev 2) from
    fun y => by unfold dot; ring, dot_ev]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact Real.arccos_cos h0 h1

theorem boxCoverMod_poses (T : Table) (S : Poses Cfg n)
    (hdr : ∀ c i j, i ≠ j →
      1.3 * Real.arcsin (Real.sqrt (3 / 7)) ≤
        Real.arccos (dot ((S.P c i).app (ev 2)) ((S.P c j).app (ev 2))) ∧
      Real.arccos (dot ((S.P c i).app (ev 2)) ((S.P c j).app (ev 2))) ≤ 2 * Real.pi / 3)
    (ub : Fin n → Fin M → List QBox) (cb : Fin n → Fin n → Fin M → Fin M → List QBox)
    (bin : Cfg → Fin n → Fin M)
    (hu : ∀ c i, ∃ β d σ, T.Resid β d σ ∧ ∃ B ∈ ub i (bin c i), B.mem β d σ)
    (R Ri : Fin n → Fin M → Rot) (hl : ∀ i u x, (Ri i u).app ((R i u).app x) = x)
    (hr : ∀ i u x, (R i u).app ((Ri i u).app x) = x)
    (w : Fin n → Fin M → ℝ) (hw : ∀ c i, Close (S.P c i) (R i (bin c i)) (w i (bin c i)))
    (A D B eb ed es : Fin n → Fin n → Fin M → Fin M → ℝ)
    (hrel : ∀ i j u v x, (Ri i u).app ((R j v).app x) =
      (rotZ (A i j u v)).app ((rotY (D i j u v)).app ((rotZ (B i j u v)).app x)))
    (hpair : ∀ i j u v, i ≠ j →
      0 ≤ D i j u v ∧ D i j u v ≤ Real.pi ∧
      Real.pi * (w i u + w j v) / (2 / 3) ≤ eb i j u v ∧
      Real.pi * (w i u + w j v) / (2 / 3) ≤ es i j u v ∧ w i u + w j v ≤ ed i j u v ∧
      -(2 * Real.pi / 3) ≤ -A i j u v ∧ -A i j u v < 0 ∧
      0 ≤ B i j u v ∧ B i j u v < 2 * Real.pi / 3 ∧
      eb i j u v < 2 * Real.pi / 3 ∧ es i j u v < 2 * Real.pi / 3 ∧
      Cover9 (cb i j u v) (-A i j u v) (D i j u v) (B i j u v)
        (eb i j u v) (ed i j u v) (es i j u v)) :
    BoxCoverMod T (S.toFrame hdr) ub cb bin := by
  refine boxCoverMod_of T _ ub cb bin hu fun c i j hij => ?_
  obtain ⟨D0, D1, hb, hs, hd, a1, a2, a3, a4, a5, a6, hc⟩ := hpair i j (bin c i) (bin c j) hij
  set u := bin c i; set v := bin c j
  have hdr' := (S.toFrame hdr).drange c i j hij
  have hsin : (2 / 3 : ℝ) ≤ Real.sin (S.ang c i j).2.1 := sin_d_lower hdr'.1 hdr'.2
  have hD0 : 0 ≤ Real.sin (D i j u v) := Real.sin_nonneg_of_nonneg_of_le_pi D0 D1
  have hs0 : (0 : ℝ) < 2 / 3 := by norm_num
  obtain ⟨k, hk⟩ := beta_known S c i j (A i j u v) (D i j u v) (B i j u v) _ _ (2 / 3)
    (hw c i) (hw c j) (hl i u) (hr i u) (hrel i j u v) hD0 hs0 hsin
  obtain ⟨l, hl'⟩ := sigma_known S c i j (A i j u v) (D i j u v) (B i j u v) _ _ (2 / 3)
    (hw c i) (hw c j) (hl i u) (hr i u) (hl j v) (hr j v) (hrel i j u v) hD0 hs0 hsin
  -- d bound
  have un : ∀ Q : Rot, dot (Q.app (ev 2)) (Q.app (ev 2)) = 1 := fun Q => unit_rot Q ev2_unit
  have hdd : |(S.ang c i j).2.1 - D i j u v| ≤ w i u + w j v := by
    rw [S.d_eq, ← ref_d (hl i u) (hrel i j u v) D0 D1]
    exact le_trans (sdist_pert (un _) (un _) (un _) (un _))
      (add_le_add (hw c i (ev 2) ev2_unit) (hw c j (ev 2) ev2_unit))
  refine ⟨-A i j u v, D i j u v, B i j u v, eb i j u v, ed i j u v, es i j u v,
    3 * (-k), 3 * (-l), ?_, le_trans hdd hd, ?_, a1, a2, a3, a4, a5, a6, hc⟩
  · show |-(S.ang c i j).1 - _| ≤ _
    have e : -(S.ang c i j).1 - (-A i j u v + ((3 * (-k) : ℤ) : ℝ) * (2 * Real.pi / 3)) =
        -((S.ang c i j).1 - (A i j u v + k * (2 * Real.pi))) := by push_cast; ring
    rw [e, abs_neg]; exact le_trans hk hb
  · show |(S.ang c i j).2.2 - _| ≤ _
    have e : (S.ang c i j).2.2 - (B i j u v + ((3 * (-l) : ℤ) : ℝ) * (2 * Real.pi / 3)) =
        -((Real.pi - (S.ang c i j).2.2) - ((Real.pi - B i j u v) + l * (2 * Real.pi))) := by
      push_cast; ring
    rw [e, abs_neg]; exact le_trans hl' hs

end SphereTriangles.Far.G1
