/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 18: per-item-pair, per-bin-pair `rel_close` bound feeding `boxCoverMod_rel`.
  Per item and bin, a reference pose R i u (with inverse Ri i u) and a closeness radius ε i u
  (e.g. from a ZYZ coordinate box via `close_of_boxNear`). Per pair of bins, the reference
  relative rotation Ri i u ∘ R j v is η-close to zyz A D B. Then the actual relative rotation is
  (ε i u + ε j v + η)-close to zyz A D B (`rel_close_pair`), which is `boxCoverMod_rel`'s hypothesis.
-/
module

public import SphereTriangles.FarRelRef
public meta import SphereTriangles.FarRelRef


@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.Far SphereTriangles.AtomGlue

variable {Cfg : Type} {n M : ℕ}

theorem close_trans {P Q R : Rot} {e f : ℝ} (h1 : Close P Q e) (h2 : Close Q R f) :
    Close P R (e + f) := by
  intro x hx
  have uP := unit_rot P hx; have uQ := unit_rot Q hx; have uR := unit_rot R hx
  exact le_trans (sdist_triangle uP uQ uR) (add_le_add (h1 x hx) (h2 x hx))

theorem close_mono {P Q : Rot} {e f : ℝ} (h : Close P Q e) (hef : e ≤ f) : Close P Q f :=
  fun x hx => le_trans (h x hx) hef

/-- Exact references: if the reference relative rotation equals zyz A D B pointwise, η = 0. -/
theorem close_of_eq {P Q : Rot} (h : ∀ x, P.app x = Q.app x) : Close P Q 0 := by
  intro x hx
  rw [h]; unfold sdist; rw [unit_rot Q hx, Real.arccos_one]

theorem rel_close_pair (S : Poses Cfg n) (c : Cfg) (i j : Fin n) {Ri0 Rj0 Qi0 : Rot}
    {εi εj η A D B : ℝ} (hi : Close (S.P c i) Ri0 εi) (hj : Close (S.P c j) Rj0 εj)
    (l0 : ∀ x, Qi0.app (Ri0.app x) = x) (r0 : ∀ x, Ri0.app (Qi0.app x) = x)
    (hη : Close (Qi0.comp Rj0) (zyz A D B) η) :
    Close (S.rel c i j) (zyz A D B) (εi + εj + η) :=
  close_trans (rel_close hi hj (S.left c i) (S.right c i) l0 r0) hη

theorem boxCoverMod_refs (T : Table) (S : Poses Cfg n)
    (hdr : ∀ c i j, i ≠ j →
      1.3 * Real.arcsin (Real.sqrt (3 / 7)) ≤
        Real.arccos (dot ((S.P c i).app (ev 2)) ((S.P c j).app (ev 2))) ∧
      Real.arccos (dot ((S.P c i).app (ev 2)) ((S.P c j).app (ev 2))) ≤ 2 * Real.pi / 3)
    (ub : Fin n → Fin M → List QBox) (cb : Fin n → Fin n → Fin M → Fin M → List QBox)
    (bin : Cfg → Fin n → Fin M)
    (hu : ∀ c i, ∃ β d σ, T.Resid β d σ ∧ ∃ B ∈ ub i (bin c i), B.mem β d σ)
    (R Ri : Fin n → Fin M → Rot) (hl : ∀ i u x, (Ri i u).app ((R i u).app x) = x)
    (hr : ∀ i u x, (R i u).app ((Ri i u).app x) = x)
    (ε : Fin n → Fin M → ℝ) (hε : ∀ c i, Close (S.P c i) (R i (bin c i)) (ε i (bin c i)))
    (A D B η w eb ed es : Fin n → Fin n → Fin M → Fin M → ℝ)
    (hη : ∀ i j u v, i ≠ j → Close ((Ri i u).comp (R j v)) (zyz (A i j u v) (D i j u v) (B i j u v))
      (η i j u v))
    (hw : ∀ i j u v, i ≠ j → ε i u + ε j v + η i j u v ≤ w i j u v)
    (hpair : ∀ i j u v, i ≠ j →
      0 ≤ D i j u v ∧ D i j u v ≤ Real.pi ∧
      Real.pi * w i j u v / (2 / 3) ≤ eb i j u v ∧
      Real.pi * w i j u v / (2 / 3) ≤ es i j u v ∧ w i j u v ≤ ed i j u v ∧
      -(2 * Real.pi / 3) ≤ -A i j u v ∧ -A i j u v < 0 ∧
      0 ≤ B i j u v ∧ B i j u v < 2 * Real.pi / 3 ∧
      eb i j u v < 2 * Real.pi / 3 ∧ es i j u v < 2 * Real.pi / 3 ∧
      Cover9 (cb i j u v) (-A i j u v) (D i j u v) (B i j u v)
        (eb i j u v) (ed i j u v) (es i j u v)) :
    BoxCoverMod T (S.toFrame hdr) ub cb bin :=
  boxCoverMod_rel T S hdr ub cb bin hu A D B w eb ed es
    (fun c i j hij => close_mono (rel_close_pair S c i j (hε c i) (hε c j)
      (hl i (bin c i)) (hr i (bin c i)) (hη i j (bin c i) (bin c j) hij))
      (hw i j (bin c i) (bin c j) hij)) hpair

end SphereTriangles.Far.G1
