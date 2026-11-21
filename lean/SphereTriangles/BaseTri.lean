/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  The θ* base triangle `T0star` (vertices `tv`, circumradius 60°) as a `SphericalTriangle`,
  its horizontal-radius bound `hT` (x₀²+x₁² = 3/4), and 1-D rational coverage of the d-range
  with certified rational endpoints (r = arcsin √(3/7) lower bound, 2π/3 upper bound).
-/
module

public import SphereTriangles.AtomGlue
public meta import SphereTriangles.AtomGlue
public import Mathlib.Analysis.Real.Pi.Bounds
public meta import Mathlib.Analysis.Real.Pi.Bounds


@[expose] public section

namespace SphereTriangles.AtomGlue
open IV

lemma tv_det : det3 (tv 0) (tv 1) (tv 2) > 0 := by
  have e : det3 (tv 0) (tv 1) (tv 2) =
      (0 * (1 / 2) - (1 / 2) * (3 / 4)) * ((-1 / 4 : ℝ) * Real.sqrt 3) +
      ((1 / 2) * ((-1 / 4 : ℝ) * Real.sqrt 3) - ((1 / 2 : ℝ) * Real.sqrt 3) * (1 / 2)) * (-3 / 4) +
      (((1 / 2 : ℝ) * Real.sqrt 3) * (3 / 4) - 0 * ((-1 / 4 : ℝ) * Real.sqrt 3)) * (1 / 2) := rfl
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rw [e]; nlinarith

/-- The θ* base triangle. -/
noncomputable def T0star : SphericalTriangle := ⟨tv, tv_unit, tv_det⟩

lemma T0star_hT {S : ℝ} (hS : 3 / 4 ≤ S ^ 2) : ∀ k, (T0star.v k) 0 ^ 2 + (T0star.v k) 1 ^ 2 ≤ S ^ 2 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  intro k; fin_cases k
  · have e : (T0star.v 0) 0 ^ 2 + (T0star.v 0) 1 ^ 2 = ((1 / 2 : ℝ) * Real.sqrt 3) ^ 2 + 0 ^ 2 := rfl
    refine e.trans_le ?_; nlinarith
  · have e : (T0star.v 1) 0 ^ 2 + (T0star.v 1) 1 ^ 2 = ((-1 / 4 : ℝ) * Real.sqrt 3) ^ 2 + (3 / 4) ^ 2 := rfl
    refine e.trans_le ?_; nlinarith
  · have e : (T0star.v 2) 0 ^ 2 + (T0star.v 2) 1 ^ 2 = ((-1 / 4 : ℝ) * Real.sqrt 3) ^ 2 + (-3 / 4) ^ 2 := rfl
    refine e.trans_le ?_; nlinarith

lemma T0star_X : ∀ k i, mem (T0star.v k i) (tvI k i) := mem_tv

/-! ### 1-D coverage -/

/-- Centres `cs` (in order) with half-width `h` cover `[lo, hi]`. -/
def coverOK (h hi : ℚ) : ℚ → List ℚ → Bool
  | lo, [] => decide (hi < lo)
  | lo, c :: cs => decide (c - h ≤ lo) && coverOK h hi (c + h) cs

theorem coverOK_sound (h hi : ℚ) : ∀ (lo : ℚ) (cs : List ℚ), coverOK h hi lo cs = true →
    ∀ x : ℝ, (lo : ℝ) ≤ x → x ≤ hi → ∃ c ∈ cs, |x - c| ≤ h
  | lo, [], hc, x, h1, h2 => by
    simp only [coverOK, decide_eq_true_eq] at hc
    have : (hi : ℝ) < lo := by exact_mod_cast hc
    linarith
  | lo, c :: cs, hc, x, h1, h2 => by
    simp only [coverOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hc1 : (c : ℝ) - h ≤ lo := by exact_mod_cast hc.1
    by_cases hx : x ≤ (c : ℝ) + h
    · exact ⟨c, List.mem_cons_self .., abs_le.2 ⟨by linarith, by linarith⟩⟩
    · obtain ⟨c', hm, hc'⟩ := coverOK_sound h hi (c + h) cs hc.2 x (by push_cast; linarith) h2
      exact ⟨c', List.mem_cons_of_mem _ hm, hc'⟩

/-- Certified lower bound on the inradius r = arcsin √(3/7) of the θ* triangle. -/
lemma le_inradius (k : ℕ) (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (hhi : 0 ≤ (csK k q).1.hi)
    (hsq : (csK k q).1.hi ^ 2 ≤ 3 / 7) : (q : ℝ) ≤ Real.arcsin (Real.sqrt (3 / 7)) := by
  have hq : |q| ≤ 2 ^ k := by rw [abs_of_nonneg h0]; exact h1.trans (one_le_pow₀ (by norm_num))
  have hs := (csK_mem k q hq).1.2
  have hhi' : (0 : ℝ) ≤ (csK k q).1.hi := by exact_mod_cast hhi
  have hsq' : ((csK k q).1.hi : ℝ) ^ 2 ≤ 3 / 7 := by
    have := (Rat.cast_le (K := ℝ)).2 hsq; push_cast at this; linarith
  have hle : ((csK k q).1.hi : ℝ) ≤ Real.sqrt (3 / 7) := by
    have := Real.sqrt_le_sqrt hsq'; rwa [Real.sqrt_sq hhi'] at this
  have hp := Real.pi_gt_three
  have hq1 : (q : ℝ) ≤ 1 := by exact_mod_cast h1
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast h0
  calc (q : ℝ) = Real.arcsin (Real.sin q) := (Real.arcsin_sin (by linarith) (by linarith)).symm
    _ ≤ _ := Real.monotone_arcsin (hs.trans hle)

/-- Certified upper bound: 2π/3 ≤ q once 2·3.14159265358979323847/3 ≤ q. -/
lemma two_pi_div_three_le (q : ℚ) (h : (2 * 3.14159265358979323847 / 3 : ℚ) ≤ q) :
    2 * Real.pi / 3 ≤ q := by
  have hp := Real.pi_lt_d20
  have h' : ((2 * 3.14159265358979323847 / 3 : ℚ) : ℝ) ≤ q := by exact_mod_cast h
  push_cast at h'; linarith

end SphereTriangles.AtomGlue
