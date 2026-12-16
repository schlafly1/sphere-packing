/- Vendored from schlafly1/sphere-packing lean/SphereTriangles/N5Collar.lean at commit 7cac3e1
   (ported from Lean v4.35.0-rc2 with the module system to v4.36.0 without it: removed
   'module', 'public meta import' and '@[expose] public section'; 'public import' -> 'import';
   imports renamed SphereTriangles.* -> N6.SphereTriangles.*). Otherwise unchanged. -/
/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  N = 5 `hRed` support: the analytic polar-spin collar lemma (manuscript §4, "cos b · cos c = cos δ
  ⇒ max(|b|,|c|) ≤ δ"). For a polar triangle at colatitude offset δ, the two tilt spins are
  bounded by δ. The N = 5 proof uses it in `N5Pilot.AC.Bridge3`. `GlobalToLocalReduction` itself is
  proved, modulo `native_decide`, as `N5Native.FullR1.n5_hRed` (see `VERIFY.md` and `n5native/README.md`).
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic



namespace SphereTriangles

open Real

theorem collar_spin_bound {b c δ : ℝ} (hb : |b| ≤ π / 2) (hc : |c| ≤ π / 2)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ π) (h : cos b * cos c = cos δ) : |b| ≤ δ ∧ |c| ≤ δ := by
  have cb0 : 0 ≤ cos b := by
    rw [← Real.cos_abs]; exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg b, pi_pos], hb⟩
  have cc0 : 0 ≤ cos c := by
    rw [← Real.cos_abs]; exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg c, pi_pos], hc⟩
  have cb1 := Real.cos_le_one b
  have cc1 := Real.cos_le_one c
  have key : ∀ x : ℝ, |x| ≤ π / 2 → cos δ ≤ cos x → |x| ≤ δ := by
    intro x hx hcx
    by_contra hlt; push_neg at hlt
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hδ0 (by linarith [pi_pos]) hlt
    rw [Real.cos_abs] at this; linarith
  exact ⟨key b hb (by nlinarith), key c hc (by nlinarith)⟩

end SphereTriangles
