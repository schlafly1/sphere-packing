/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 21: wiring the rigorous η certificate (`etaOK`, part 20) into
  `boxCoverMod_refs`. References are rational ZYZ poses R i u = zyz (ψ i u) (t i u) (φ i u)
  with exact inverses zyzInv; per bin pair, a rational target (A, D, B) and η with
  `etaOK (LRel ..) (LZ ..) η = true`. `etaAll` bundles all pair checks as one Bool.
-/
module

public import SphereTriangles.FarEtaCert
public meta import SphereTriangles.FarEtaCert


@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.Far SphereTriangles.AtomGlue

variable {Cfg : Type} {n M : ℕ}

/-- All per-pair η checks as one decidable Bool. -/
def etaAll (ψ t φ : Fin n → Fin M → ℚ) (A D B η : Fin n → Fin n → Fin M → Fin M → ℚ) : Bool :=
  decide (∀ i j : Fin n, ∀ u v : Fin M, i ≠ j →
    etaOK (LRel (ψ i u) (t i u) (φ i u) (ψ j v) (t j v) (φ j v))
      (LZ (A i j u v) (D i j u v) (B i j u v)) (η i j u v) = true)

theorem etaAll_close {ψ t φ : Fin n → Fin M → ℚ} {A D B η : Fin n → Fin n → Fin M → Fin M → ℚ}
    (h : etaAll ψ t φ A D B η = true) (i j : Fin n) (u v : Fin M) (hij : i ≠ j) :
    Close ((zyzInv (ψ i u) (t i u) (φ i u)).comp (zyz (ψ j v) (t j v) (φ j v)))
      (zyz (A i j u v) (D i j u v) (B i j u v)) (η i j u v) :=
  eta_close ((of_decide_eq_true h) i j u v hij)

/-- A rational per-pair η certificate gives `BoxCoverMod`. -/
theorem boxCoverMod_etaCert (T : Table) (S : Poses Cfg n)
    (hdr : ∀ c i j, i ≠ j →
      1.3 * Real.arcsin (Real.sqrt (3 / 7)) ≤
        Real.arccos (dot ((S.P c i).app (ev 2)) ((S.P c j).app (ev 2))) ∧
      Real.arccos (dot ((S.P c i).app (ev 2)) ((S.P c j).app (ev 2))) ≤ 2 * Real.pi / 3)
    (ub : Fin n → Fin M → List QBox) (cb : Fin n → Fin n → Fin M → Fin M → List QBox)
    (bin : Cfg → Fin n → Fin M)
    (hu : ∀ c i, ∃ β d σ, T.Resid β d σ ∧ ∃ B ∈ ub i (bin c i), B.mem β d σ)
    (ψ t φ : Fin n → Fin M → ℚ) (ε : Fin n → Fin M → ℝ)
    (hε : ∀ c i, Close (S.P c i)
      (zyz (ψ i (bin c i)) (t i (bin c i)) (φ i (bin c i))) (ε i (bin c i)))
    (A D B η : Fin n → Fin n → Fin M → Fin M → ℚ) (hη : etaAll ψ t φ A D B η = true)
    (w eb ed es : Fin n → Fin n → Fin M → Fin M → ℝ)
    (hw : ∀ i j u v, i ≠ j → ε i u + ε j v + η i j u v ≤ w i j u v)
    (hpair : ∀ i j u v, i ≠ j →
      0 ≤ (D i j u v : ℝ) ∧ (D i j u v : ℝ) ≤ Real.pi ∧
      Real.pi * w i j u v / (2 / 3) ≤ eb i j u v ∧
      Real.pi * w i j u v / (2 / 3) ≤ es i j u v ∧ w i j u v ≤ ed i j u v ∧
      -(2 * Real.pi / 3) ≤ -(A i j u v : ℝ) ∧ -(A i j u v : ℝ) < 0 ∧
      0 ≤ (B i j u v : ℝ) ∧ (B i j u v : ℝ) < 2 * Real.pi / 3 ∧
      eb i j u v < 2 * Real.pi / 3 ∧ es i j u v < 2 * Real.pi / 3 ∧
      Cover9 (cb i j u v) (-(A i j u v : ℝ)) (D i j u v) (B i j u v)
        (eb i j u v) (ed i j u v) (es i j u v)) :
    BoxCoverMod T (S.toFrame hdr) ub cb bin :=
  boxCoverMod_refs T S hdr ub cb bin hu
    (fun i u => zyz (ψ i u) (t i u) (φ i u)) (fun i u => zyzInv (ψ i u) (t i u) (φ i u))
    (fun i u x => zyz_left _ _ _ x) (fun i u x => zyz_right _ _ _ x) ε hε
    (fun i j u v => (A i j u v : ℝ)) (fun i j u v => (D i j u v : ℝ))
    (fun i j u v => (B i j u v : ℝ)) (fun i j u v => (η i j u v : ℝ)) w eb ed es
    (fun i j u v hij => etaAll_close hη i j u v hij) hw hpair

end SphereTriangles.Far.G1
