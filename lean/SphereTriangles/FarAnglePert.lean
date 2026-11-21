/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 2: azimuth perturbation away from the poles. A point at polar angle d and
  azimuth a has horizontal part sin d · e^{ia}. If two such points have horizontal parts p, p'
  then sin d · |e^{ia} − e^{ia'}| ≤ 2 |p − p'| (`azimuth_pert`); so with d ∈ [d₀, π − d₀] the
  azimuth chord is at most 2|p − p'| / sin d₀. Applied to Q e₂ this bounds the Euler angle a
  (hence β = −a); applied to Qᵀ e₂ it bounds b (hence σ).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public meta import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public meta import Mathlib.Analysis.Complex.Basic


@[expose] public section

namespace SphereTriangles.Far

theorem azimuth_pert (s s' : ℝ) (e e' : ℂ) (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (hs : 0 ≤ s)
    (hs' : 0 ≤ s') : s * ‖e - e'‖ ≤ 2 * ‖(s : ℂ) * e - (s' : ℂ) * e'‖ := by
  set p : ℂ := (s : ℂ) * e
  set p' : ℂ := (s' : ℂ) * e'
  have np : ‖p‖ = s := by simp [p, he, abs_of_nonneg hs]
  have np' : ‖p'‖ = s' := by simp [p', he', abs_of_nonneg hs']
  have h1 : |s - s'| ≤ ‖p - p'‖ := by rw [← np, ← np']; exact abs_norm_sub_norm_le p p'
  have key : (s : ℂ) * (e - e') = (p - p') + ((s' : ℂ) - s) * e' := by simp only [p, p']; ring
  have h2 : s * ‖e - e'‖ = ‖(p - p') + ((s' : ℂ) - s) * e'‖ := by
    rw [← key, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  rw [h2]
  calc ‖(p - p') + ((s' : ℂ) - s) * e'‖ ≤ ‖p - p'‖ + ‖((s' : ℂ) - s) * e'‖ := norm_add_le _ _
    _ = ‖p - p'‖ + |s' - s| := by
        rw [norm_mul, he', mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 2 * ‖p - p'‖ := by rw [abs_sub_comm]; linarith

/-- With the polar angle bounded away from the poles, the azimuth chord is controlled. -/
theorem azimuth_chord (d d' a a' d₀ : ℝ) (hd0 : 0 < Real.sin d₀) (hlo : Real.sin d₀ ≤ Real.sin d)
    (hs' : 0 ≤ Real.sin d') :
    ‖Complex.exp (a * Complex.I) - Complex.exp (a' * Complex.I)‖ ≤
      2 * ‖(Real.sin d : ℂ) * Complex.exp (a * Complex.I) -
        (Real.sin d' : ℂ) * Complex.exp (a' * Complex.I)‖ / Real.sin d₀ := by
  have hsd : 0 < Real.sin d := lt_of_lt_of_le hd0 hlo
  have h := azimuth_pert (Real.sin d) (Real.sin d') _ _ (Complex.norm_exp_ofReal_mul_I a)
    (Complex.norm_exp_ofReal_mul_I a') hsd.le hs'
  rw [le_div_iff₀ hd0]
  calc ‖Complex.exp (a * Complex.I) - Complex.exp (a' * Complex.I)‖ * Real.sin d₀
      ≤ ‖Complex.exp (a * Complex.I) - Complex.exp (a' * Complex.I)‖ * Real.sin d :=
        mul_le_mul_of_nonneg_left hlo (norm_nonneg _)
    _ ≤ _ := by rw [mul_comm]; exact h

end SphereTriangles.Far
