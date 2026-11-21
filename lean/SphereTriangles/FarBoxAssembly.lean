/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 4 (assembly pieces).
  * `rel_close`: if each pose is εₖ-close to its reference, the relative rotation of a pair is
    (εᵢ + εⱼ)-close to the reference relative rotation.
  * `rel_e2`: the relative rotation sends e₂ to (sin d cos a, sin d sin a, cos d) (Euler data).
  * `chord_sq`: |e^{ia} − e^{ia₀}|² = 4 sin²((a − a₀)/2).
  * `angle_of_chord` (Jordan): for |a − a₀| ≤ π, |a − a₀| ≤ (π/2)·|e^{ia} − e^{ia₀}|.
  Together with `horiz_le` and `azimuth_chord`: |β − β₀| ≤ π(εᵢ + εⱼ)/sin d₀ (mod 2π), with
  sin d₀ = sin(1.3 r) on the frame range.
-/
module

public import SphereTriangles.FarRotPert
public meta import SphereTriangles.FarRotPert
public import SphereTriangles.FarAnglePert
public meta import SphereTriangles.FarAnglePert
public import SphereTriangles.PairFrameInst
public meta import SphereTriangles.PairFrameInst


@[expose] public section

namespace SphereTriangles.Far
open SphereTriangles

theorem rel_close {Pi Pj Pii Pi0 Pj0 Pii0 : Rot} {εi εj : ℝ}
    (hi : Close Pi Pi0 εi) (hj : Close Pj Pj0 εj)
    (l : ∀ x, Pii.app (Pi.app x) = x) (r : ∀ x, Pi.app (Pii.app x) = x)
    (l0 : ∀ x, Pii0.app (Pi0.app x) = x) (r0 : ∀ x, Pi0.app (Pii0.app x) = x) :
    Close (Pii.comp Pj) (Pii0.comp Pj0) (εi + εj) :=
  close_comp (close_inv hi l r l0 r0) hj

lemma rel_e2 (a d b : ℝ) :
    (rotZ a).app ((rotY d).app ((rotZ b).app (ev 2))) =
      ![Real.sin d * Real.cos a, Real.sin d * Real.sin a, Real.cos d] := by
  funext i; fin_cases i <;> simp [rotZ, rotY, ev] <;> ring

lemma chord_sq (a a₀ : ℝ) :
    (Real.cos a - Real.cos a₀) ^ 2 + (Real.sin a - Real.sin a₀) ^ 2 =
      4 * Real.sin ((a - a₀) / 2) ^ 2 := by
  have h : Real.cos (a - a₀) = 1 - 2 * Real.sin ((a - a₀) / 2) ^ 2 := by
    have c := Real.cos_two_mul ((a - a₀) / 2); rw [show 2 * ((a - a₀) / 2) = a - a₀ by ring] at c; have p := Real.sin_sq_add_cos_sq ((a - a₀) / 2)
    linarith
  rw [Real.cos_sub] at h
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq a₀]

/-- Jordan: chord controls angle on |a − a₀| ≤ π. -/
theorem angle_of_chord (a a₀ : ℝ) (h : |a - a₀| ≤ Real.pi) :
    |a - a₀| ≤ Real.pi / 2 *
      Real.sqrt ((Real.cos a - Real.cos a₀) ^ 2 + (Real.sin a - Real.sin a₀) ^ 2) := by
  rw [chord_sq, show (4 : ℝ) * Real.sin ((a - a₀) / 2) ^ 2 = (2 * |Real.sin ((a - a₀) / 2)|) ^ 2 by
    rw [mul_pow, sq_abs]; ring, Real.sqrt_sq (by positivity)]
  set x := |a - a₀| / 2
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ Real.pi / 2 := by simp only [x]; linarith
  have hs : |Real.sin ((a - a₀) / 2)| = Real.sin x := by
    have hp := Real.pi_pos
    rcases le_total 0 (a - a₀) with hn | hn
    · have e : x = (a - a₀) / 2 := by simp only [x]; rw [abs_of_nonneg hn]
      rw [e, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_le.1 h]))]
    · have e : x = -((a - a₀) / 2) := by simp only [x]; rw [abs_of_nonpos hn]; ring
      rw [e, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
        (by linarith [abs_le.1 h]))]
  have j := Real.mul_le_sin hx0 hx1
  rw [hs]
  have hp := Real.pi_pos
  have : |a - a₀| = 2 * x := by simp only [x]; ring
  rw [this]
  calc 2 * x = Real.pi / 2 * (2 * (2 / Real.pi * x)) := by field_simp
    _ ≤ Real.pi / 2 * (2 * Real.sin x) := by gcongr

end SphereTriangles.Far
