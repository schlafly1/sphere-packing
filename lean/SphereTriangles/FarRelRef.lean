/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 16 (gap 1, per-pair reference frames). In item i's frame the reference for i is
  the identity and the reference for j is Z(A)·Y(D)·Z(B); the hypothesis is per pair:
  the actual relative rotation rel c i j is w-close to Z(A)·Y(D)·Z(B), w = w i j (bin c i) (bin c j).
  (It follows from per-item closeness via `rel_close`; the generator bounds it per bin pair.)
  Then β, σ, d are within π·w/(2/3), π·w/(2/3), w of (−A, B, D), and `Cover9` closes BoxCoverMod.
-/
module

public import SphereTriangles.FarTopLevel
public meta import SphereTriangles.FarTopLevel


@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.Far SphereTriangles.AtomGlue

variable {Cfg : Type} {n M : ℕ}

noncomputable def zyz (A D B : ℝ) : Rot := (rotZ A).comp ((rotY D).comp (rotZ B))
noncomputable def zyzInv (A D B : ℝ) : Rot := (rotZ (-B)).comp ((rotY (-D)).comp (rotZ (-A)))

lemma zyz_app (A D B : ℝ) (x : Vec3) :
    (zyz A D B).app x = (rotZ A).app ((rotY D).app ((rotZ B).app x)) := rfl

lemma zyzInv_app (A D B : ℝ) (x : Vec3) :
    (zyzInv A D B).app x = (rotZ (-B)).app ((rotY (-D)).app ((rotZ (-A)).app x)) := rfl

lemma zyz_left (A D B : ℝ) (x : Vec3) : (zyzInv A D B).app ((zyz A D B).app x) = x := by
  rw [zyz_app, zyzInv_app, rotZ_inv, rotY_inv, rotZ_inv]

lemma zyz_right (A D B : ℝ) (x : Vec3) : (zyz A D B).app ((zyzInv A D B).app x) = x := by
  rw [zyzInv_app, zyz_app, euler_rotZ_inv', euler_rotY_inv', euler_rotZ_inv']

lemma sdist_e2_zyz (a d b : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ Real.pi) :
    sdist (ev 2) ((rotZ a).app ((rotY d).app ((rotZ b).app (ev 2)))) = d := by
  unfold sdist
  rw [rel_e2, show ∀ y : Vec3, dot (ev 2) y = dot y (ev 2) from fun y => by unfold dot; ring, dot_ev]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact Real.arccos_cos h0 h1

theorem rel_bounds (S : Poses Cfg n) (c : Cfg) (i j : Fin n) (A D B w : ℝ)
    (hw : Close (S.rel c i j) (zyz A D B) w) (hD0 : 0 ≤ D) (hD1 : D ≤ Real.pi)
    (hsin : (2 / 3 : ℝ) ≤ Real.sin (S.ang c i j).2.1) :
    (∃ k : ℤ, |(S.ang c i j).1 - (A + k * (2 * Real.pi))| ≤ Real.pi * w / (2 / 3)) ∧
    (∃ k : ℤ, |(Real.pi - (S.ang c i j).2.2) - ((Real.pi - B) + k * (2 * Real.pi))| ≤
      Real.pi * w / (2 / 3)) ∧
    |(S.ang c i j).2.1 - D| ≤ w := by
  obtain ⟨d0, d1, -, he⟩ := S.ang_spec c i j
  have un : ∀ Q : Rot, dot (Q.app (ev 2)) (Q.app (ev 2)) = 1 := fun Q => unit_rot Q ev2_unit
  have hs0 : (0 : ℝ) < 2 / 3 := by norm_num
  have hDs : 0 ≤ Real.sin D := Real.sin_nonneg_of_nonneg_of_le_pi hD0 hD1
  have hc := hw (ev 2) ev2_unit
  refine ⟨?_, ?_, ?_⟩
  · have hu := he (ev 2); rw [rel_e2] at hu
    have hu₀ : (zyz A D B).app (ev 2) =
        ![Real.sin D * Real.cos A, Real.sin D * Real.sin A, Real.cos D] := by
      rw [zyz_app]; exact rel_e2 A D B
    exact azimuth_angle _ _ _ _ _ _ _ _ hu hu₀ (un _) (un _) hs0 hsin hDs hc
  · have hl : ∀ x, ((S.Pi c j).comp (S.P c i)).app ((S.rel c i j).app x) = x := fun x => by
      show (S.Pi c j).app ((S.P c i).app ((S.Pi c i).app ((S.P c j).app x))) = x
      rw [S.right, S.left]
    have hr : ∀ x, (S.rel c i j).app (((S.Pi c j).comp (S.P c i)).app x) = x := fun x => by
      show (S.Pi c i).app ((S.P c j).app ((S.Pi c j).app ((S.P c i).app x))) = x
      rw [S.right, S.left]
    have hci := close_inv hw hl hr (zyz_left A D B) (zyz_right A D B)
    have hu := inv_e2 _ _ _ _ _ he hl
    have hu₀ := inv_e2 (zyz A D B) _ A D B (zyz_app A D B) (zyz_left A D B)
    exact azimuth_angle _ _ _ _ _ _ _ _ hu hu₀ (un _) (un _) hs0 hsin hDs (hci (ev 2) ev2_unit)
  · have e1 := sdist_e2_zyz (S.ang c i j).1 _ (S.ang c i j).2.2 d0 d1
    rw [← he (ev 2)] at e1
    have e2 := sdist_e2_zyz A D B hD0 hD1
    have hp := sdist_pert (a := ev 2) (b := (S.rel c i j).app (ev 2)) (a' := ev 2)
      (b' := (zyz A D B).app (ev 2)) ev2_unit (un _) ev2_unit (un _)
    have z : sdist (ev 2) (ev 2) = 0 := by
      unfold sdist; rw [ev2_unit, Real.arccos_one]
    rw [e1, z] at hp
    have e2' : sdist (ev 2) ((zyz A D B).app (ev 2)) = D := by rw [zyz_app]; exact e2
    rw [e2'] at hp
    linarith

theorem boxCoverMod_rel (T : Table) (S : Poses Cfg n)
    (hdr : ∀ c i j, i ≠ j →
      1.3 * Real.arcsin (Real.sqrt (3 / 7)) ≤
        Real.arccos (dot ((S.P c i).app (ev 2)) ((S.P c j).app (ev 2))) ∧
      Real.arccos (dot ((S.P c i).app (ev 2)) ((S.P c j).app (ev 2))) ≤ 2 * Real.pi / 3)
    (ub : Fin n → Fin M → List QBox) (cb : Fin n → Fin n → Fin M → Fin M → List QBox)
    (bin : Cfg → Fin n → Fin M)
    (hu : ∀ c i, ∃ β d σ, T.Resid β d σ ∧ ∃ B ∈ ub i (bin c i), B.mem β d σ)
    (A D B w eb ed es : Fin n → Fin n → Fin M → Fin M → ℝ)
    (hw : ∀ c i j, i ≠ j →
      Close (S.rel c i j) (zyz (A i j (bin c i) (bin c j)) (D i j (bin c i) (bin c j))
        (B i j (bin c i) (bin c j))) (w i j (bin c i) (bin c j)))
    (hpair : ∀ i j u v, i ≠ j →
      0 ≤ D i j u v ∧ D i j u v ≤ Real.pi ∧
      Real.pi * w i j u v / (2 / 3) ≤ eb i j u v ∧
      Real.pi * w i j u v / (2 / 3) ≤ es i j u v ∧ w i j u v ≤ ed i j u v ∧
      -(2 * Real.pi / 3) ≤ -A i j u v ∧ -A i j u v < 0 ∧
      0 ≤ B i j u v ∧ B i j u v < 2 * Real.pi / 3 ∧
      eb i j u v < 2 * Real.pi / 3 ∧ es i j u v < 2 * Real.pi / 3 ∧
      Cover9 (cb i j u v) (-A i j u v) (D i j u v) (B i j u v)
        (eb i j u v) (ed i j u v) (es i j u v)) :
    BoxCoverMod T (S.toFrame hdr) ub cb bin := by
  refine boxCoverMod_of T _ ub cb bin hu fun c i j hij => ?_
  obtain ⟨D0, D1, hb, hs, hd, a1, a2, a3, a4, a5, a6, hc⟩ := hpair i j (bin c i) (bin c j) hij
  have hdr' := (S.toFrame hdr).drange c i j hij
  have hsin : (2 / 3 : ℝ) ≤ Real.sin (S.ang c i j).2.1 := sin_d_lower hdr'.1 hdr'.2
  obtain ⟨⟨k, hk⟩, ⟨l, hl'⟩, hdd⟩ := rel_bounds S c i j _ _ _ _ (hw c i j hij) D0 D1 hsin
  refine ⟨-A i j (bin c i) (bin c j), D i j (bin c i) (bin c j), B i j (bin c i) (bin c j),
    eb i j (bin c i) (bin c j), ed i j (bin c i) (bin c j), es i j (bin c i) (bin c j),
    3 * (-k), 3 * (-l), ?_, le_trans hdd hd, ?_, a1, a2, a3, a4, a5, a6, hc⟩
  · show |-(S.ang c i j).1 - _| ≤ _
    have e : -(S.ang c i j).1 - (-A i j (bin c i) (bin c j) + ((3 * (-k) : ℤ) : ℝ) * (2 * Real.pi / 3)) =
        -((S.ang c i j).1 - (A i j (bin c i) (bin c j) + k * (2 * Real.pi))) := by push_cast; ring
    rw [e, abs_neg]; exact le_trans hk hb
  · show |(S.ang c i j).2.2 - _| ≤ _
    have e : (S.ang c i j).2.2 - (B i j (bin c i) (bin c j) + ((3 * (-l) : ℤ) : ℝ) * (2 * Real.pi / 3)) =
        -((Real.pi - (S.ang c i j).2.2) - ((Real.pi - B i j (bin c i) (bin c j)) + l * (2 * Real.pi))) := by
      push_cast; ring
    rw [e, abs_neg]; exact le_trans hl' hs

end SphereTriangles.Far.G1
