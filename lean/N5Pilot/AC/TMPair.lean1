/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
/-! Item 1 (spin contraction) in Lean, prototype layer 1: first-order Taylor models of 3-vectors and the
pair bound used by the arc-consistency (AC) checker.  Integer data only; everything is kernel-decidable. -/
namespace N5Pilot
namespace AC

open Finset

/-- an integer first-order Taylor model of a 3-vector over the cube `u ∈ [-1,1]^3`. -/
structure TM where
  a0 : Fin 3 → ℤ
  a1 : Fin 3 → Fin 3 → ℤ      -- a1 l c : coefficient of u_l in component c
  rho : Fin 3 → ℤ

/-- `F` (a vector function of `u`) is enclosed by `T` on the unit cube. -/
def Encl (T : TM) (F : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∀ u : Fin 3 → ℝ, (∀ l, |u l| ≤ 1) →
    ∀ c, |F u c - ((T.a0 c : ℝ) + ∑ l, (T.a1 l c : ℝ) * u l)| ≤ T.rho c

def idot (a b : Fin 3 → ℤ) : ℤ := ∑ c, a c * b c

/-- the integer upper bound of `<U, W>` (same formula as `ub_pair` in spin/rig.py). -/
def ubPair (A B : TM) : ℤ :=
  idot A.a0 B.a0 + ∑ l, |idot (A.a1 l) B.a0| + ∑ k, |idot A.a0 (B.a1 k)|
  + ∑ l, ∑ k, |idot (A.a1 l) (B.a1 k)|
  + ∑ c, A.rho c * (|B.a0 c| + ∑ k, |B.a1 k c|)
  + ∑ c, (|A.a0 c| + ∑ l, |A.a1 l c|) * B.rho c + ∑ c, A.rho c * B.rho c

lemma abs_lin_le (a : Fin 3 → ℤ) (u : Fin 3 → ℝ) (hu : ∀ l, |u l| ≤ 1) (s : ℤ) :
    |∑ l, (a l : ℝ) * u l * s| ≤ ∑ l, |((a l * s : ℤ) : ℝ)| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [show (a l : ℝ) * u l * s = ((a l * s : ℤ) : ℝ) * u l by push_cast; ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hu l)

/-- soundness of the pair bound: for `u, v` in the unit cube, `<U u, W v> ≤ ubPair A B`. -/
theorem ubPair_sound (A B : TM) (U W : (Fin 3 → ℝ) → Fin 3 → ℝ) (hA : Encl A U) (hB : Encl B W)
    (u v : Fin 3 → ℝ) (hu : ∀ l, |u l| ≤ 1) (hv : ∀ l, |v l| ≤ 1) :
    ∑ c, U u c * W v c ≤ (ubPair A B : ℝ) := by
  set LU : Fin 3 → ℝ := fun c => (A.a0 c : ℝ) + ∑ l, (A.a1 l c : ℝ) * u l
  set LW : Fin 3 → ℝ := fun c => (B.a0 c : ℝ) + ∑ k, (B.a1 k c : ℝ) * v k
  set eU : Fin 3 → ℝ := fun c => U u c - LU c
  set eW : Fin 3 → ℝ := fun c => W v c - LW c
  have heU : ∀ c, |eU c| ≤ A.rho c := hA u hu
  have heW : ∀ c, |eW c| ≤ B.rho c := hB v hv
  have hLU : ∀ c, |LU c| ≤ |(A.a0 c : ℝ)| + ∑ l, |(A.a1 l c : ℝ)| := fun c => by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)))
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hu l)
  have hLW : ∀ c, |LW c| ≤ |(B.a0 c : ℝ)| + ∑ k, |(B.a1 k c : ℝ)| := fun c => by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)))
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hv l)
  have hsplit : ∑ c, U u c * W v c = ∑ c, LU c * LW c + (∑ c, eU c * LW c + ∑ c, LU c * eW c + ∑ c, eU c * eW c) := by
    simp only [eU, eW, ← sum_add_distrib]; refine sum_congr rfl fun c _ => by ring
  -- main bilinear part
  have hmain : ∑ c, LU c * LW c ≤ (idot A.a0 B.a0 : ℝ) + ∑ l, |((idot (A.a1 l) B.a0 : ℤ) : ℝ)|
      + ∑ k, |((idot A.a0 (B.a1 k) : ℤ) : ℝ)| + ∑ l, ∑ k, |((idot (A.a1 l) (B.a1 k) : ℤ) : ℝ)| := by
    have e : ∑ c, LU c * LW c = (idot A.a0 B.a0 : ℝ) + ∑ l, ((idot (A.a1 l) B.a0 : ℤ) : ℝ) * u l
        + ∑ k, ((idot A.a0 (B.a1 k) : ℤ) : ℝ) * v k + ∑ l, ∑ k, ((idot (A.a1 l) (B.a1 k) : ℤ) : ℝ) * (u l * v k) := by
      simp only [LU, LW, idot, Fin.sum_univ_three]; push_cast; ring
    rw [e]
    have b1 : ∀ (z : ℝ) (w : ℝ), |w| ≤ 1 → z * w ≤ |z| := fun z w hw =>
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hw)
    have huv : ∀ l k, |u l * v k| ≤ 1 := fun l k => by
      rw [abs_mul]; exact (mul_le_mul (hu l) (hv k) (abs_nonneg _) zero_le_one).trans (by norm_num)
    exact add_le_add (add_le_add (add_le_add le_rfl (sum_le_sum fun l _ => b1 _ _ (hu l)))
      (sum_le_sum fun k _ => b1 _ _ (hv k))) (sum_le_sum fun l _ => sum_le_sum fun k _ => b1 _ _ (huv l k))
  have herr : ∑ c, eU c * LW c + ∑ c, LU c * eW c + ∑ c, eU c * eW c
      ≤ ∑ c, (A.rho c : ℝ) * (|(B.a0 c : ℝ)| + ∑ k, |(B.a1 k c : ℝ)|)
        + ∑ c, (|(A.a0 c : ℝ)| + ∑ l, |(A.a1 l c : ℝ)|) * B.rho c + ∑ c, (A.rho c : ℝ) * B.rho c := by
    have m : ∀ (p q P Q : ℝ), |p| ≤ P → |q| ≤ Q → p * q ≤ P * Q := fun p q P Q hp hq =>
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp))
    exact add_le_add (add_le_add (sum_le_sum fun c _ => m _ _ _ _ (heU c) (hLW c))
      (sum_le_sum fun c _ => m _ _ _ _ (hLU c) (heW c))) (sum_le_sum fun c _ => m _ _ _ _ (heU c) (heW c))
  rw [hsplit]
  have := add_le_add hmain herr
  refine this.trans (le_of_eq ?_)
  simp only [ubPair]; push_cast; ring

end AC
end N5Pilot
#print axioms N5Pilot.AC.ubPair_sound
