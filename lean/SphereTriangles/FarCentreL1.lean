/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Gap 4 (cont.): the third `CentreBound` branch (taken when g_min < 0). The search uses
  Dc = hypot(wt, S·wp) with S ≥ sin t on the box; the straight-coordinate-path argument behind
  hypot needs path-length theory that is not available here, so we prove the slightly weaker
  L¹ bound Dc = wt + S·wp (meridian leg plus latitude-circle leg). hypot ≤ L¹, so a certificate
  must recheck this branch's kills with wt + S·wp.
-/
module

public import SphereTriangles.FarCentre
public meta import SphereTriangles.FarCentre
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public meta import Mathlib.Analysis.Convex.SpecificFunctions.Deriv


@[expose] public section

namespace SphereTriangles.Far

/-- Concavity of sin: s · sin x ≤ sin (s · x) for s ∈ [0,1], x ∈ [0,π]. -/
lemma mul_sin_le_sin_mul {s x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx0 : 0 ≤ x) (hx : x ≤ Real.pi) :
    s * Real.sin x ≤ Real.sin (s * x) := by
  have h := strictConcaveOn_sin_Icc.concaveOn.2 (show (0:ℝ) ∈ Set.Icc 0 Real.pi from
    ⟨le_refl 0, Real.pi_pos.le⟩) (show x ∈ Set.Icc 0 Real.pi from ⟨hx0, hx⟩)
    (show 0 ≤ 1 - s by linarith) hs0 (by ring)
  simpa [Real.sin_zero, smul_eq_mul] using h

/-- Latitude leg: d(cen t ψ, cen t ψ') ≤ sin t · |ψ − ψ'|, for |ψ − ψ'| ≤ π. -/
lemma sdist_lat {t ψ ψ' : ℝ} (ht : 0 ≤ t ∧ t ≤ Real.pi) (hd : |ψ - ψ'| ≤ Real.pi) :
    sdist (cen t ψ) (cen t ψ') ≤ Real.sin t * |ψ - ψ'| := by
  set s := Real.sin t
  set D := |ψ - ψ'|
  have s0 : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  have s1 : s ≤ 1 := Real.sin_le_one t
  have D0 : 0 ≤ D := abs_nonneg _
  have key := mul_sin_le_sin_mul s0 s1 (by linarith : 0 ≤ D / 2) (by linarith : D / 2 ≤ Real.pi)
  have sx0 : 0 ≤ Real.sin (D / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have sq : (s * Real.sin (D / 2)) ^ 2 ≤ Real.sin (s * (D / 2)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg s0 sx0) key 2
  have c1 : Real.cos D = 1 - 2 * Real.sin (D / 2) ^ 2 := by
    have := Real.cos_two_mul (D / 2)
    rw [show 2 * (D / 2) = D by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (D / 2)]
  have c2 : Real.cos (s * D) = 1 - 2 * Real.sin (s * (D / 2)) ^ 2 := by
    have := Real.cos_two_mul (s * (D / 2))
    rw [show 2 * (s * (D / 2)) = s * D by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (s * (D / 2))]
  have hdot : dot (cen t ψ) (cen t ψ') = 1 - s ^ 2 * (1 - Real.cos D) := by
    rw [dot_cen, ← Real.cos_abs (ψ - ψ')]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have ge : Real.cos (s * D) ≤ dot (cen t ψ) (cen t ψ') := by rw [hdot, c1, c2]; nlinarith
  have u := (dot_mem (cen_unit t ψ) (cen_unit t ψ')).2
  have sD : s * D ≤ Real.pi := by nlinarith
  calc sdist (cen t ψ) (cen t ψ') ≤ Real.arccos (Real.cos (s * D)) :=
        arccos_anti (Real.neg_one_le_cos _) ge u
    _ = s * D := Real.arccos_cos (mul_nonneg s0 D0) sD

/-- Meridian leg: d(cen t ψ, cen t' ψ) = |t − t'| for t, t' ∈ [0,π]. -/
lemma sdist_mer {t t' ψ : ℝ} (ht : 0 ≤ t ∧ t ≤ Real.pi) (ht' : 0 ≤ t' ∧ t' ≤ Real.pi) :
    sdist (cen t ψ) (cen t' ψ) = |t - t'| := by
  have : dot (cen t ψ) (cen t' ψ) = Real.cos |t - t'| := by
    rw [dot_cen, sub_self, Real.cos_zero, Real.cos_abs, Real.cos_sub]; ring
  rw [sdist, this, Real.arccos_cos (abs_nonneg _) (by rw [abs_le] at *; constructor <;> linarith)]

/-- L¹ branch of `CentreBound`: d(cen t ψ, cen tm ψm) ≤ wt + S·wp. -/
theorem centre_bound_L1 {t ψ tm ψm wt wp S : ℝ} (ht : 0 ≤ t ∧ t ≤ Real.pi)
    (htm : 0 ≤ tm ∧ tm ≤ Real.pi) (hwt : |t - tm| ≤ wt) (hψ : |ψ - ψm| ≤ wp)
    (hwp : wp ≤ Real.pi) (hS : Real.sin t ≤ S) :
    sdist (cen t ψ) (cen tm ψm) ≤ wt + S * wp := by
  have tri := sdist_triangle (cen_unit t ψ) (cen_unit t ψm) (cen_unit tm ψm)
  have l := sdist_lat ht (hψ.trans hwp) (ψ' := ψm)
  have m := sdist_mer ht htm (ψ := ψm)
  have s0 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  have : Real.sin t * |ψ - ψm| ≤ S * wp :=
    mul_le_mul hS hψ (abs_nonneg _) (s0.trans hS)
  linarith

end SphereTriangles.Far
