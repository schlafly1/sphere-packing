/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 22: one generated certificate ⇒ BoxCoverMod, end to end.
  Rational data per item/bin: snapped ZYZ reference (ψ, t, φ) and per-coordinate radii
  (eψ, et, eφ) = box half-width + snap error, rounded up. Per pair: (A, D, B), η, w, eb, ed, es,
  shifts mA, mB and the pair box list. `genOK` is one Bool covering
    η (`etaAll`), ε ≤ π, hw (εi + εj + η ≤ w), and the shifted range/Cover9 side conditions.
  `close_of_coordBox` discharges hε from coordinate boxes (via `close_of_boxNear`).
-/
module

public import SphereTriangles.FarEtaWire
public meta import SphereTriangles.FarEtaWire
public import SphereTriangles.FarShift
public meta import SphereTriangles.FarShift
public import SphereTriangles.FarBoxEps
public meta import SphereTriangles.FarBoxEps


@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.Far SphereTriangles.AtomGlue

variable {Cfg : Type} {n M : ℕ}

/-- hε for any generated table: ZYZ coordinates within per-coordinate radii of the reference. -/
theorem close_of_coordBox {Q : Rot} {ψ t φ : ℝ} {ψr tr φr eψ et eφ : ℚ}
    (hQ : Q = zyz ψ t φ) (h1 : |ψ - ψr| ≤ eψ) (h2 : |t - tr| ≤ et) (h3 : |φ - φr| ≤ eφ)
    (hπ : eψ + et + eφ ≤ piLo) :
    Close Q (zyz ψr tr φr) ((eψ + et + eφ : ℚ) : ℝ) := by
  have p := pi_bounds.1
  have hπ' : ((eψ + et + eφ : ℚ) : ℝ) ≤ (piLo : ℝ) := by exact_mod_cast hπ
  push_cast at hπ' ⊢
  subst hQ
  exact close_of_boxNear ⟨ψ, t, φ, ψr, tr, φr, rfl, rfl, by linarith, by linarith⟩

/-- Range and shifted Cover9 side conditions for one pair, exact over ℚ. -/
def pairOK (Bs : List QBox) (A D B w eb ed es : ℚ) (mA mB : ℤ) : Bool :=
  decide (0 ≤ D) && decide (D ≤ piLo) && decide (0 ≤ w) &&
  decide (piHi * w * 3 / 2 ≤ eb) && decide (piHi * w * 3 / 2 ≤ es) && decide (w ≤ ed) &&
  decide (-(2 * piLo / 3) ≤ -A + shLo mA) && decide (-A + shHi mA < 0) &&
  decide (0 ≤ B + shLo mB) && decide (B + shHi mB < 2 * piLo / 3) &&
  decide (eb < 2 * piLo / 3) && decide (es < 2 * piLo / 3) &&
  cover9CheckS Bs (-A) mA D B mB eb ed es

theorem pair_of_OK {Bs : List QBox} {A D B w eb ed es : ℚ} {mA mB : ℤ}
    (h : pairOK Bs A D B w eb ed es mA mB = true) :
    0 ≤ (D : ℝ) ∧ (D : ℝ) ≤ Real.pi ∧
      Real.pi * (w : ℝ) / (2 / 3) ≤ eb ∧ Real.pi * (w : ℝ) / (2 / 3) ≤ es ∧ (w : ℝ) ≤ ed ∧
      -(2 * Real.pi / 3) ≤ -(A : ℝ) + mA * (2 * Real.pi / 3) ∧
      -(A : ℝ) + mA * (2 * Real.pi / 3) < 0 ∧
      0 ≤ (B : ℝ) + mB * (2 * Real.pi / 3) ∧ (B : ℝ) + mB * (2 * Real.pi / 3) < 2 * Real.pi / 3 ∧
      (eb : ℝ) < 2 * Real.pi / 3 ∧ (es : ℝ) < 2 * Real.pi / 3 ∧
      Cover9 Bs (-(A : ℝ) + mA * (2 * Real.pi / 3)) D ((B : ℝ) + mB * (2 * Real.pi / 3)) eb ed es := by
  simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩, o8⟩, o9⟩, o10⟩, o11⟩, o12⟩, hc⟩ := h
  obtain ⟨pl, ph⟩ := pi_bounds
  obtain ⟨a1, a2⟩ := sh_bounds mA; obtain ⟨b1, b2⟩ := sh_bounds mB
  have c := cover9_of_checkS hc
  push_cast at c
  have q1 : (0 : ℝ) ≤ D := by exact_mod_cast o1
  have q2 : (D : ℝ) ≤ piLo := by exact_mod_cast o2
  have q3 : (0 : ℝ) ≤ w := by exact_mod_cast o3
  have q4 : ((piHi * w * 3 / 2 : ℚ) : ℝ) ≤ eb := by exact_mod_cast o4
  have q5 : ((piHi * w * 3 / 2 : ℚ) : ℝ) ≤ es := by exact_mod_cast o5
  have q6 : (w : ℝ) ≤ ed := by exact_mod_cast o6
  have q7 : ((-(2 * piLo / 3) : ℚ) : ℝ) ≤ ((-A + shLo mA : ℚ) : ℝ) := by exact_mod_cast o7
  have q8 : ((-A + shHi mA : ℚ) : ℝ) < 0 := by exact_mod_cast o8
  have q9 : (0 : ℝ) ≤ ((B + shLo mB : ℚ) : ℝ) := by exact_mod_cast o9
  have q10 : ((B + shHi mB : ℚ) : ℝ) < ((2 * piLo / 3 : ℚ) : ℝ) := by exact_mod_cast o10
  have q11 : (eb : ℝ) < ((2 * piLo / 3 : ℚ) : ℝ) := by exact_mod_cast o11
  have q12 : (es : ℝ) < ((2 * piLo / 3 : ℚ) : ℝ) := by exact_mod_cast o12
  push_cast at q4 q5 q7 q8 q9 q10 q11 q12
  have r4 : Real.pi * (w : ℝ) / (2 / 3) ≤ (piHi : ℝ) * w * 3 / 2 := by nlinarith
  refine ⟨q1, by linarith, by linarith, by linarith, q6, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, c⟩

/-- Radius of item i in bin u. -/
def epsQ (eψ et eφ : Fin n → Fin M → ℚ) (i : Fin n) (u : Fin M) : ℚ := eψ i u + et i u + eφ i u

/-- The whole generated certificate as one Bool. -/
def genOK (ψ t φ eψ et eφ : Fin n → Fin M → ℚ) (A D B η w eb ed es : Fin n → Fin n → Fin M → Fin M → ℚ)
    (mA mB : Fin n → Fin n → Fin M → Fin M → ℤ) (cb : Fin n → Fin n → Fin M → Fin M → List QBox) :
    Bool :=
  etaAll ψ t φ A D B η &&
  decide (∀ i : Fin n, ∀ u : Fin M, epsQ eψ et eφ i u ≤ piLo) &&
  decide (∀ i j : Fin n, ∀ u v : Fin M, i ≠ j →
    epsQ eψ et eφ i u + epsQ eψ et eφ j v + η i j u v ≤ w i j u v ∧
    pairOK (cb i j u v) (A i j u v) (D i j u v) (B i j u v) (w i j u v) (eb i j u v) (ed i j u v)
      (es i j u v) (mA i j u v) (mB i j u v) = true)

/-- End to end: a generated certificate plus coordinate boxes and the unary cover give BoxCoverMod. -/
theorem boxCoverMod_gen (T : Table) (S : Poses Cfg n)
    (hdr : ∀ c i j, i ≠ j →
      1.3 * Real.arcsin (Real.sqrt (3 / 7)) ≤
        Real.arccos (dot ((S.P c i).app (ev 2)) ((S.P c j).app (ev 2))) ∧
      Real.arccos (dot ((S.P c i).app (ev 2)) ((S.P c j).app (ev 2))) ≤ 2 * Real.pi / 3)
    (ub : Fin n → Fin M → List QBox) (cb : Fin n → Fin n → Fin M → Fin M → List QBox)
    (bin : Cfg → Fin n → Fin M)
    (hu : ∀ c i, ∃ β d σ, T.Resid β d σ ∧ ∃ B ∈ ub i (bin c i), B.mem β d σ)
    (ψ t φ eψ et eφ : Fin n → Fin M → ℚ)
    (hbox : ∀ c i, ∃ ψ' t' φ' : ℝ, S.P c i = zyz ψ' t' φ' ∧
      |ψ' - ψ i (bin c i)| ≤ eψ i (bin c i) ∧ |t' - t i (bin c i)| ≤ et i (bin c i) ∧
      |φ' - φ i (bin c i)| ≤ eφ i (bin c i))
    (A D B η w eb ed es : Fin n → Fin n → Fin M → Fin M → ℚ) (mA mB : Fin n → Fin n → Fin M → Fin M → ℤ)
    (hok : genOK ψ t φ eψ et eφ A D B η w eb ed es mA mB cb = true) :
    BoxCoverMod T (S.toFrame hdr) ub cb bin := by
  simp only [genOK, Bool.and_eq_true] at hok
  obtain ⟨⟨hη, hπ⟩, hp⟩ := hok
  have hπ' := of_decide_eq_true hπ
  have hp' := of_decide_eq_true hp
  have hε : ∀ c i, Close (S.P c i) (zyz (ψ i (bin c i)) (t i (bin c i)) (φ i (bin c i)))
      (epsQ eψ et eφ i (bin c i)) := fun c i => by
    obtain ⟨a, b, d, hQ, h1, h2, h3⟩ := hbox c i
    exact close_of_coordBox hQ h1 h2 h3 (hπ' i (bin c i))
  refine boxCoverMod_relS T S hdr ub cb bin hu (fun i j u v => (A i j u v : ℝ))
    (fun i j u v => (D i j u v : ℝ)) (fun i j u v => (B i j u v : ℝ)) (fun i j u v => (w i j u v : ℝ))
    (fun i j u v => (eb i j u v : ℝ)) (fun i j u v => (ed i j u v : ℝ)) (fun i j u v => (es i j u v : ℝ))
    mA mB (fun c i j hij => ?_) (fun i j u v hij => pair_of_OK (hp' i j u v hij).2)
  have hw := (hp' i j (bin c i) (bin c j) hij).1
  have hw' : ((epsQ eψ et eφ i (bin c i) + epsQ eψ et eφ j (bin c j) + η i j (bin c i) (bin c j) : ℚ) : ℝ)
      ≤ (w i j (bin c i) (bin c j) : ℝ) := by exact_mod_cast hw
  push_cast at hw'
  exact close_mono (rel_close_pair S c i j (hε c i) (hε c j) (zyz_left _ _ _) (zyz_right _ _ _)
    (etaAll_close hη i j (bin c i) (bin c j) hij)) hw'

end SphereTriangles.Far.G1
