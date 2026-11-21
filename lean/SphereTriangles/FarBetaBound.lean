/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 5: from rotation closeness to an angle bound on the Euler azimuth.
  If u = (sin d cos a, sin d sin a, cos d) and u' = (sin d' cos a', sin d' sin a', cos d') are within
  spherical distance ε, sin d ≥ s₀ > 0 and sin d' ≥ 0, then for some integer k,
  |a − (a' + 2πk)| ≤ π ε / s₀ (`azimuth_angle`). Applied to the relative rotation's image of e₂
  (`rel_e2`, `rel_close`) this bounds the frame β = −a against the reference.
-/
module

public import SphereTriangles.FarBoxAssembly
public meta import SphereTriangles.FarBoxAssembly


@[expose] public section

namespace SphereTriangles.Far
open SphereTriangles

lemma chord_real (s s' a a' s₀ : ℝ) (hs0 : 0 < s₀) (hs : s₀ ≤ s) (hs' : 0 ≤ s') :
    Real.sqrt ((Real.cos a - Real.cos a') ^ 2 + (Real.sin a - Real.sin a') ^ 2) ≤
      2 * Real.sqrt ((s * Real.cos a - s' * Real.cos a') ^ 2 + (s * Real.sin a - s' * Real.sin a') ^ 2)
        / s₀ := by
  have hp := azimuth_pert s s' (Complex.exp (a * Complex.I)) (Complex.exp (a' * Complex.I))
    (Complex.norm_exp_ofReal_mul_I a) (Complex.norm_exp_ofReal_mul_I a') (by linarith) hs'
  have n1 : ‖Complex.exp (a * Complex.I) - Complex.exp (a' * Complex.I)‖ =
      Real.sqrt ((Real.cos a - Real.cos a') ^ 2 + (Real.sin a - Real.sin a') ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring_nf
  have n2 : ‖(s : ℂ) * Complex.exp (a * Complex.I) - (s' : ℂ) * Complex.exp (a' * Complex.I)‖ =
      Real.sqrt ((s * Real.cos a - s' * Real.cos a') ^ 2 + (s * Real.sin a - s' * Real.sin a') ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring_nf
  rw [n1, n2] at hp
  rw [le_div_iff₀ hs0]
  calc _ ≤ Real.sqrt ((Real.cos a - Real.cos a') ^ 2 + (Real.sin a - Real.sin a') ^ 2) * s :=
        mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
    _ ≤ _ := by rw [mul_comm]; exact hp

theorem azimuth_angle (u u' : Vec3) (a d a' d' s₀ ε : ℝ)
    (hu : u = ![Real.sin d * Real.cos a, Real.sin d * Real.sin a, Real.cos d])
    (hu' : u' = ![Real.sin d' * Real.cos a', Real.sin d' * Real.sin a', Real.cos d'])
    (hun : dot u u = 1) (hun' : dot u' u' = 1)
    (hs0 : 0 < s₀) (hs : s₀ ≤ Real.sin d) (hs' : 0 ≤ Real.sin d') (hε : sdist u u' ≤ ε) :
    ∃ k : ℤ, |a - (a' + k * (2 * Real.pi))| ≤ Real.pi * ε / s₀ := by
  have hp := Real.pi_pos
  set k := round ((a - a') / (2 * Real.pi))
  have hr := abs_sub_round ((a - a') / (2 * Real.pi))
  have hk : |a - (a' + k * (2 * Real.pi))| ≤ Real.pi := by
    have e : a - (a' + k * (2 * Real.pi)) = ((a - a') / (2 * Real.pi) - k) * (2 * Real.pi) := by
      field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
    nlinarith
  refine ⟨k, ?_⟩
  have ha := angle_of_chord a (a' + k * (2 * Real.pi)) hk
  rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi] at ha
  have hc := chord_real (Real.sin d) (Real.sin d') a a' s₀ hs0 hs hs'
  have hh := horiz_le hun hun'
  rw [hu, hu'] at hh
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hh
  have : 2 * Real.sqrt ((Real.sin d * Real.cos a - Real.sin d' * Real.cos a') ^ 2 +
      (Real.sin d * Real.sin a - Real.sin d' * Real.sin a') ^ 2) / s₀ ≤ 2 * ε / s₀ := by
    gcongr; rw [hu, hu'] at hε; linarith
  calc |a - (a' + k * (2 * Real.pi))| ≤ Real.pi / 2 * (2 * ε / s₀) := by
        linarith [mul_le_mul_of_nonneg_left (hc.trans this) (by positivity : (0:ℝ) ≤ Real.pi / 2)]
    _ = Real.pi * ε / s₀ := by ring

/-- The inverse of rotZ a ∘ rotY d ∘ rotZ b sends e₂ to the point with azimuth π − b. -/
lemma inv_e2 (Q Qi : Rot) (a d b : ℝ) (hQ : ∀ x, Q.app x = (rotZ a).app ((rotY d).app ((rotZ b).app x)))
    (hl : ∀ x, Qi.app (Q.app x) = x) :
    Qi.app (ev 2) = ![Real.sin d * Real.cos (Real.pi - b), Real.sin d * Real.sin (Real.pi - b),
      Real.cos d] := by
  have e : ev 2 = Q.app ((rotZ (-b)).app ((rotY (-d)).app ((rotZ (-a)).app (ev 2)))) := by
    rw [hQ, euler_rotZ_inv' b, euler_rotY_inv' d, euler_rotZ_inv' a]
  rw [e, hl]
  funext i; fin_cases i <;> simp [rotZ, rotY, ev, Real.cos_pi_sub, Real.sin_pi_sub] <;> ring

end SphereTriangles.Far
