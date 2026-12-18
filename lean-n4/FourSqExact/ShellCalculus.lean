/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.RodriguesTaylor
import FourSqExact.LocalModel
import Mathlib.Analysis.Calculus.MeanValue

/-! # Four squares, exact optimality: exact SO(3) Rodrigues calculus for shell verification

Exact first- and second-order calculus bounds for `rodMat` and the 24 contact functions of `n4LocalModel`,
matching the exact constants `1` (wedge Lipschitz) and `1/2` (Taylor remainder) of `n4shell_check.c`:

* `rodA`, `rodB`, `rodC`: smooth functions of `s = ‖w‖₂²` giving `rodMat w = I + A W + B W²` and the
  left Jacobian `leftJac w = I + B W + C W²`, with 5-term alternating series enclosures on `0 ≤ s ≤ 1`.
* Exact first derivative `d/dt (rodMat (c + t•d) *ᵥ v) = hat (leftJac w *ᵥ d) *ᵥ (rodMat w *ᵥ v)`
  (`hasDerivAt_rodMat_mulVec`) and exact Lipschitz bound `‖rodMat (c + d) *ᵥ v − rodMat c *ᵥ v‖₂ ≤ ‖d‖₂ ‖v‖₂`
  (`vnorm_rodMat_sub_le`), yielding `contact_wedge_of_center`.
* Exact second derivative `d²/dt² (rodMat (c + t•d) *ᵥ v) = (hat a + hat u * hat u) *ᵥ (rodMat w *ᵥ v)` and
  purely algebraic norm bound `‖(hat a + hat u²) x‖₂² ≤ (‖u‖₂⁴ + 2‖a‖₂²) ‖x‖₂² ≤ ‖d‖₂⁴ ‖x‖₂²` for `‖w‖₂ ≤ 1`
  (`vnorm_rodMat_d2_le`), yielding `contact_taylor_bound` with exact constant `1/2`. -/

namespace FourSqExact

open Real SphereTriangles SquaresN3 FourSquares Matrix

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hnn : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    ∀ t, 0 ≤ t → 0 ≤ f t := by
  intro t ht
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd x).deriv]; exact hnn x (le_of_lt (by simpa using hx)))
  have hle := hmono ((by simp : (0 : ℝ) ∈ Set.Ici 0)) ht ht
  linarith [hf0]

/-! ### Higher-degree sin/cos Taylor bounds (extending RodriguesTaylor) -/

lemma taylor6_le_cos {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ cos t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
    (f' := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - sin x)
    (by simp)
    (fun x => by
      have h1 := (hasDerivAt_cos x).sub
        ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720))
      convert h1 using 1; norm_num; ring)
    (fun x hx => by linarith [sin_le_taylor5 hx]) t ht
  linarith

lemma taylor7_le_sin {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ sin t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
    (f' := fun x => cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
    (by simp)
    (fun x => by
      have h1 := (hasDerivAt_sin x).sub
        ((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040))
      convert h1 using 1; norm_num; ring)
    (fun x hx => by linarith [taylor6_le_cos hx]) t ht
  linarith

lemma cos_le_taylor8 {t : ℝ} (ht : 0 ≤ t) :
    cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - cos x)
    (f' := fun x => sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
    (by simp)
    (fun x => by
      have h1 := (((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
        ((hasDerivAt_pow 8 x).div_const 40320)).sub (hasDerivAt_cos x)
      convert h1 using 1; norm_num; ring)
    (fun x hx => by linarith [taylor7_le_sin hx]) t ht
  linarith

lemma sin_le_taylor9 {t : ℝ} (ht : 0 ≤ t) :
    sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - sin x)
    (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - cos x)
    (by simp)
    (fun x => by
      have h1 := (((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add
        ((hasDerivAt_pow 9 x).div_const 362880)).sub (hasDerivAt_sin x)
      convert h1 using 1; norm_num; ring)
    (fun x hx => by linarith [cos_le_taylor8 hx]) t ht
  linarith

lemma taylor10_le_cos {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 ≤ cos t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800))
    (f' := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - sin x)
    (by simp)
    (fun x => by
      have h1 := (hasDerivAt_cos x).sub
        ((((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
          ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800))
      convert h1 using 1; norm_num; ring)
    (fun x hx => by linarith [sin_le_taylor9 hx]) t ht
  linarith

lemma taylor11_le_sin {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 ≤ sin t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800))
    (f' := fun x => cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800))
    (by simp)
    (fun x => by
      have h1 := (hasDerivAt_sin x).sub
        ((((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add
          ((hasDerivAt_pow 9 x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const 39916800))
      convert h1 using 1; norm_num; ring)
    (fun x hx => by linarith [taylor10_le_cos hx]) t ht
  linarith

lemma cos_le_taylor12 {t : ℝ} (ht : 0 ≤ t) :
    cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
      t ^ 10 / 3628800 + t ^ 12 / 479001600 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800 + x ^ 12 / 479001600) - cos x)
    (f' := fun x => sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800))
    (by simp)
    (fun x => by
      have h1 := (((((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
        ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800)).add
        ((hasDerivAt_pow 12 x).div_const 479001600)).sub (hasDerivAt_cos x)
      convert h1 using 1; norm_num; ring)
    (fun x hx => by linarith [taylor11_le_sin hx]) t ht
  linarith

lemma sin_le_taylor13 {t : ℝ} (ht : 0 ≤ t) :
    sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
      t ^ 11 / 39916800 + t ^ 13 / 6227020800 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
      x ^ 11 / 39916800 + x ^ 13 / 6227020800) - sin x)
    (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800 + x ^ 12 / 479001600) - cos x)
    (by simp)
    (fun x => by
      have h1 := (((((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add
        ((hasDerivAt_pow 9 x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const 39916800)).add
        ((hasDerivAt_pow 13 x).div_const 6227020800)).sub (hasDerivAt_sin x)
      convert h1 using 1; norm_num; ring)
    (fun x hx => by linarith [cos_le_taylor12 hx]) t ht
  linarith

/-! ### Rodrigues scalar functions `rodA`, `rodB`, `rodC` and left Jacobian -/

/-- `sin(√s) / √s` (with value `1` at `s ≤ 0`). -/
noncomputable def rodA (s : ℝ) : ℝ := if s ≤ 0 then 1 else sin (√s) / √s

/-- `(1 − cos(√s)) / s` (with value `1/2` at `s ≤ 0`). -/
noncomputable def rodB (s : ℝ) : ℝ := if s ≤ 0 then 1 / 2 else (1 - cos (√s)) / s

/-- `(√s − sin(√s)) / (s √s)` (with value `1/6` at `s ≤ 0`). -/
noncomputable def rodC (s : ℝ) : ℝ := if s ≤ 0 then 1 / 6 else (√s - sin (√s)) / (s * √s)

/-- Left Jacobian `J_l(w) = I + B(‖w‖²) [w]× + C(‖w‖²) [w]×²` of `SO(3)`. -/
noncomputable def leftJac (w : Vec3) : M3 :=
  1 + rodB (dot w w) • hat w + rodC (dot w w) • (hat w * hat w)

lemma rodMat_eq_rodAB (w : Vec3) :
    rodMat w = 1 + rodA (dot w w) • hat w + rodB (dot w w) • (hat w * hat w) := by
  unfold rodMat rodA rodB
  have hnn : 0 ≤ dot w w := dot_nonneg w
  by_cases h0 : dot w w = 0
  · have hw : w = 0 := (dot_eq_zero_iff w).1 h0
    subst hw
    have hh : hat 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [hat]
    simp [dot, hh]
  · have hpos : 0 < dot w w := lt_of_le_of_ne hnn (Ne.symm h0)
    have hns : ¬ dot w w ≤ 0 := not_le.2 hpos
    have hsq : √(dot w w) ≠ 0 := (sqrt_pos.2 hpos).ne'
    simp only [hns, ↓reduceIte, hsq, sq_sqrt hnn]

/-! ### 5-term alternating series bounds for `rodA`, `rodB`, `rodC` -/

lemma rodA_bounds {s : ℝ} (hs : 0 ≤ s) :
    1 - s / 6 + s ^ 2 / 120 - s ^ 3 / 5040 + s ^ 4 / 362880 - s ^ 5 / 39916800 ≤ rodA s ∧
    rodA s ≤ 1 - s / 6 + s ^ 2 / 120 - s ^ 3 / 5040 + s ^ 4 / 362880 := by
  unfold rodA
  by_cases h0 : s ≤ 0
  · have hs0 : s = 0 := le_antisymm h0 hs
    subst hs0; simp
  · push Not at h0
    simp only [not_le.2 h0, ↓reduceIte]
    set t := √s
    have ht : 0 < t := sqrt_pos.2 h0
    have ht2 : t ^ 2 = s := sq_sqrt hs
    have hlo := taylor11_le_sin ht.le
    have hhi := sin_le_taylor9 ht.le
    constructor
    · rw [le_div_iff₀ ht]
      have : (1 - s / 6 + s ^ 2 / 120 - s ^ 3 / 5040 + s ^ 4 / 362880 - s ^ 5 / 39916800) * t =
          t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 := by
        rw [← ht2]; ring
      linarith
    · rw [div_le_iff₀ ht]
      have : (1 - s / 6 + s ^ 2 / 120 - s ^ 3 / 5040 + s ^ 4 / 362880) * t =
          t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
        rw [← ht2]; ring
      linarith

lemma rodB_bounds {s : ℝ} (hs : 0 ≤ s) :
    1 / 2 - s / 24 + s ^ 2 / 720 - s ^ 3 / 40320 + s ^ 4 / 3628800 - s ^ 5 / 479001600 ≤ rodB s ∧
    rodB s ≤ 1 / 2 - s / 24 + s ^ 2 / 720 - s ^ 3 / 40320 + s ^ 4 / 3628800 := by
  unfold rodB
  by_cases h0 : s ≤ 0
  · have hs0 : s = 0 := le_antisymm h0 hs
    subst hs0; simp
  · push Not at h0
    simp only [not_le.2 h0, ↓reduceIte]
    set t := √s
    have ht : 0 < t := sqrt_pos.2 h0
    have ht2 : t ^ 2 = s := sq_sqrt hs
    have hlo := cos_le_taylor12 ht.le
    have hhi := taylor10_le_cos ht.le
    constructor
    · rw [le_div_iff₀ h0]
      have : (1 / 2 - s / 24 + s ^ 2 / 720 - s ^ 3 / 40320 + s ^ 4 / 3628800 - s ^ 5 / 479001600) * s =
          t ^ 2 / 2 - t ^ 4 / 24 + t ^ 6 / 720 - t ^ 8 / 40320 + t ^ 10 / 3628800 - t ^ 12 / 479001600 := by
        rw [← ht2]; ring
      linarith
    · rw [div_le_iff₀ h0]
      have : (1 / 2 - s / 24 + s ^ 2 / 720 - s ^ 3 / 40320 + s ^ 4 / 3628800) * s =
          t ^ 2 / 2 - t ^ 4 / 24 + t ^ 6 / 720 - t ^ 8 / 40320 + t ^ 10 / 3628800 := by
        rw [← ht2]; ring
      linarith

lemma rodC_bounds {s : ℝ} (hs : 0 ≤ s) :
    1 / 6 - s / 120 + s ^ 2 / 5040 - s ^ 3 / 362880 + s ^ 4 / 39916800 - s ^ 5 / 6227020800 ≤ rodC s ∧
    rodC s ≤ 1 / 6 - s / 120 + s ^ 2 / 5040 - s ^ 3 / 362880 + s ^ 4 / 39916800 := by
  unfold rodC
  by_cases h0 : s ≤ 0
  · have hs0 : s = 0 := le_antisymm h0 hs
    subst hs0; simp
  · push Not at h0
    simp only [not_le.2 h0, ↓reduceIte]
    set t := √s
    have ht : 0 < t := sqrt_pos.2 h0
    have ht2 : t ^ 2 = s := sq_sqrt hs
    have hden : 0 < s * t := mul_pos h0 ht
    have hlo := sin_le_taylor13 ht.le
    have hhi := taylor11_le_sin ht.le
    constructor
    · rw [le_div_iff₀ hden]
      have : (1 / 6 - s / 120 + s ^ 2 / 5040 - s ^ 3 / 362880 + s ^ 4 / 39916800 - s ^ 5 / 6227020800) * (s * t) =
          t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040 - t ^ 9 / 362880 + t ^ 11 / 39916800 - t ^ 13 / 6227020800 := by
        rw [← ht2]; ring
      linarith
    · rw [div_le_iff₀ hden]
      have : (1 / 6 - s / 120 + s ^ 2 / 5040 - s ^ 3 / 362880 + s ^ 4 / 39916800) * (s * t) =
          t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040 - t ^ 9 / 362880 + t ^ 11 / 39916800 := by
        rw [← ht2]; ring
      linarith

/-! ### Derivatives of `rodA`, `rodB`, `rodC` along a line `w(t) = c + t • d` -/

noncomputable def rodA' (s : ℝ) : ℝ :=
  if s ≤ 0 then -(1 / 6) else (cos (√s) - sin (√s) / √s) / (2 * s)

noncomputable def rodB' (s : ℝ) : ℝ :=
  if s ≤ 0 then -(1 / 24) else (sin (√s) / √s - 2 * (1 - cos (√s)) / s) / (2 * s)

noncomputable def rodC' (s : ℝ) : ℝ :=
  if s ≤ 0 then -(1 / 120) else ((1 - cos (√s)) / s - 3 * (√s - sin (√s)) / (s * √s)) / (2 * s)

private lemma hasDerivAt_comp_sq_at {f : ℝ → ℝ} {c C α : ℝ} (t : ℝ) (hα : 0 ≤ α) (_hC : 0 ≤ C)
    (hf0 : f 0 = c) (hb : ∀ s ≥ 0, |f s - c| ≤ C * s) :
    HasDerivAt (fun u => f ((u - t) ^ 2 * α)) 0 t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [add_sub_cancel_left, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_mul, hf0]
  refine squeeze_zero_norm' (a := fun h : ℝ => C * α * |h|) ?_ ?_
  · rw [Filter.Eventually, nhdsWithin]
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self ({(0 : ℝ)}ᶜ))] with h hh
    have hne : h ≠ 0 := Set.mem_compl_singleton_iff.1 hh
    rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv]
    have h1 := hb (h ^ 2 * α) (mul_nonneg (sq_nonneg h) hα)
    have hha : 0 < |h| := abs_pos.2 hne
    calc |h|⁻¹ * |f (h ^ 2 * α) - c|
        ≤ |h|⁻¹ * (C * (h ^ 2 * α)) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hha.le)
      _ = C * α * |h| := by rw [← sq_abs h]; field_simp [hha.ne']
  · have htend : Filter.Tendsto (fun h : ℝ => C * α * |h|) (nhds 0) (nhds (C * α * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).continuousAt.tendsto
    simp only [abs_zero, mul_zero] at htend
    exact htend.mono_left nhdsWithin_le_nhds

private lemma abs_rodA_sub_one {s : ℝ} (hs : 0 ≤ s) : |rodA s - 1| ≤ s / 6 := by
  unfold rodA
  by_cases h0 : s ≤ 0
  · have := le_antisymm h0 hs; subst this; simp
  · push Not at h0
    simp only [not_le.2 h0, ↓reduceIte]
    set t := √s; have ht : 0 < t := sqrt_pos.2 h0; have ht2 : t ^ 2 = s := sq_sqrt hs
    rw [abs_le]
    constructor
    · have := taylor3_le_sin ht.le; rw [le_sub_iff_add_le, le_div_iff₀ ht]; nlinarith [ht2]
    · have := sin_le_self_nonneg ht.le; rw [sub_le_iff_le_add, div_le_iff₀ ht]; nlinarith [ht2]

private lemma abs_rodB_sub_half {s : ℝ} (hs : 0 ≤ s) : |rodB s - 1 / 2| ≤ s / 24 := by
  unfold rodB
  by_cases h0 : s ≤ 0
  · have := le_antisymm h0 hs; subst this; simp
  · push Not at h0
    simp only [not_le.2 h0, ↓reduceIte]
    set t := √s; have ht : 0 < t := sqrt_pos.2 h0; have ht2 : t ^ 2 = s := sq_sqrt hs
    rw [abs_le]
    constructor
    · have := cos_le_taylor4 ht.le; rw [le_sub_iff_add_le, le_div_iff₀ h0]; nlinarith [ht2]
    · have := one_sub_sq_div_two_le_cos ht.le; rw [sub_le_iff_le_add, div_le_iff₀ h0]; nlinarith [ht2]

private lemma abs_rodC_sub_sixth {s : ℝ} (hs : 0 ≤ s) : |rodC s - 1 / 6| ≤ s / 120 := by
  unfold rodC
  by_cases h0 : s ≤ 0
  · have := le_antisymm h0 hs; subst this; simp
  · push Not at h0
    simp only [not_le.2 h0, ↓reduceIte]
    set t := √s; have ht : 0 < t := sqrt_pos.2 h0; have ht2 : t ^ 2 = s := sq_sqrt hs
    have hden : 0 < s * t := mul_pos h0 ht
    rw [abs_le]
    constructor
    · have := sin_le_taylor5 ht.le; rw [le_sub_iff_add_le, le_div_iff₀ hden]
      have : (-(s / 120) + 1 / 6) * (s * t) = t ^ 3 / 6 - t ^ 5 / 120 := by rw [← ht2]; ring
      linarith
    · have := taylor3_le_sin ht.le; rw [sub_le_iff_le_add, div_le_iff₀ hden]
      have : (s / 120 + 1 / 6) * (s * t) = t ^ 3 / 6 + t ^ 5 / 120 := by rw [← ht2]; ring
      nlinarith [pow_nonneg ht.le 5]

private lemma hasDerivAt_rodA_pos {s : ℝ} (hs : 0 < s) : HasDerivAt rodA (rodA' s) s := by
  have heq : rodA =ᶠ[nhds s] fun x => sin (√x) / √x := by
    filter_upwards [eventually_gt_nhds hs] with x hx; simp [rodA, not_le.2 hx]
  have hsq : HasDerivAt Real.sqrt (1 / (2 * √s)) s := by simpa [one_div] using Real.hasDerivAt_sqrt hs.ne'
  have hsin : HasDerivAt (fun x => sin (√x)) (cos (√s) * (1 / (2 * √s))) s := (hasDerivAt_sin (√s)).comp s hsq
  have hd : HasDerivAt (fun x => sin (√x) / √x) (rodA' s) s := by
    convert hsin.fun_div hsq (sqrt_pos.2 hs).ne' using 1
    unfold rodA'; simp only [not_le.2 hs, ↓reduceIte]
    have hrt : √s ≠ 0 := (sqrt_pos.2 hs).ne'; have hsq2 : √s ^ 2 = s := sq_sqrt hs.le
    field_simp [hs.ne', hrt]; rw [hsq2]; ring
  exact hd.congr_of_eventuallyEq heq

private lemma hasDerivAt_rodB_pos {s : ℝ} (hs : 0 < s) : HasDerivAt rodB (rodB' s) s := by
  have heq : rodB =ᶠ[nhds s] fun x => (1 - cos (√x)) / x := by
    filter_upwards [eventually_gt_nhds hs] with x hx; simp [rodB, not_le.2 hx]
  have hsq : HasDerivAt Real.sqrt (1 / (2 * √s)) s := by simpa [one_div] using Real.hasDerivAt_sqrt hs.ne'
  have hnum : HasDerivAt (fun x => 1 - cos (√x)) (sin (√s) * (1 / (2 * √s))) s := by
    have hcos : HasDerivAt (fun x => cos (√x)) (-sin (√s) * (1 / (2 * √s))) s :=
      (hasDerivAt_cos (√s)).comp s hsq
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub hcos
  have hd : HasDerivAt (fun x => (1 - cos (√x)) / x) (rodB' s) s := by
    refine (hnum.fun_div (hasDerivAt_id' s) hs.ne').congr_deriv ?_
    unfold rodB'; simp only [not_le.2 hs, ↓reduceIte]
    have hrt : √s ≠ 0 := (sqrt_pos.2 hs).ne'
    field_simp [hs.ne', hrt]
  exact hd.congr_of_eventuallyEq heq

private lemma hasDerivAt_rodC_pos {s : ℝ} (hs : 0 < s) : HasDerivAt rodC (rodC' s) s := by
  have heq : rodC =ᶠ[nhds s] fun x => (√x - sin (√x)) / (x * √x) := by
    filter_upwards [eventually_gt_nhds hs] with x hx; simp [rodC, not_le.2 hx]
  have hsq : HasDerivAt Real.sqrt (1 / (2 * √s)) s := by simpa [one_div] using Real.hasDerivAt_sqrt hs.ne'
  have hnum : HasDerivAt (fun x => √x - sin (√x)) ((1 - cos (√s)) * (1 / (2 * √s))) s := by
    have hsin : HasDerivAt (fun x => sin (√x)) (cos (√s) * (1 / (2 * √s))) s :=
      (hasDerivAt_sin (√s)).comp s hsq
    refine (hsq.fun_sub hsin).congr_deriv ?_; ring
  have hden : HasDerivAt (fun x => x * √x) (1 * √s + s * (1 / (2 * √s))) s := (hasDerivAt_id' s).fun_mul hsq
  have hrt : √s ≠ 0 := (sqrt_pos.2 hs).ne'
  have hd : HasDerivAt (fun x => (√x - sin (√x)) / (x * √x)) (rodC' s) s := by
    refine (hnum.fun_div hden (mul_ne_zero hs.ne' hrt)).congr_deriv ?_
    unfold rodC'; simp only [not_le.2 hs, ↓reduceIte]
    have hsq2 : √s ^ 2 = s := sq_sqrt hs.le
    field_simp [hs.ne', hrt]; rw [hsq2]; ring
  exact hd.congr_of_eventuallyEq heq

/-- Line `w(t) = c + t • d` in `ℝ³`. -/
def line3 (c d : Vec3) (t : ℝ) : Vec3 := c + t • d

lemma hasDerivAt_dot_line (c d : Vec3) (t : ℝ) :
    HasDerivAt (fun u => dot (line3 c d u) (line3 c d u)) (2 * dot (line3 c d t) d) t := by
  have heq : (fun u => dot (line3 c d u) (line3 c d u)) =
      fun u => dot c c + 2 * dot c d * u + dot d d * u ^ 2 := by
    funext u; simp [line3, dot, Pi.add_apply, Pi.smul_apply]; ring
  rw [heq]
  have h := ((hasDerivAt_const t (dot c c)).fun_add
    ((hasDerivAt_id' t).const_mul (2 * dot c d))).fun_add ((hasDerivAt_pow 2 t).const_mul (dot d d))
  refine h.congr_deriv ?_
  simp [line3, dot, Pi.add_apply, Pi.smul_apply]; ring

private lemma dot_line_of_zero {c d : Vec3} {t : ℝ} (hw : line3 c d t = 0) (u : ℝ) :
    dot (line3 c d u) (line3 c d u) = (u - t) ^ 2 * dot d d := by
  have h1 : line3 c d u = (u - t) • d := by
    funext i
    have hi := congrFun hw i
    simp only [line3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linarith
  rw [h1]; simp [dot, Pi.smul_apply]; ring

lemma hasDerivAt_rodA_line (c d : Vec3) (t : ℝ) :
    HasDerivAt (fun u => rodA (dot (line3 c d u) (line3 c d u)))
      (rodA' (dot (line3 c d t) (line3 c d t)) * (2 * dot (line3 c d t) d)) t := by
  set w := line3 c d t
  by_cases h0 : dot w w = 0
  · have hw0 : w = 0 := (dot_eq_zero_iff w).1 h0
    have hwd : dot w d = 0 := by simp [hw0, dot]
    rw [hwd, mul_zero, mul_zero]
    have heq : (fun u => rodA (dot (line3 c d u) (line3 c d u))) =
        fun u => rodA ((u - t) ^ 2 * dot d d) := by
      funext u; rw [dot_line_of_zero hw0 u]
    rw [heq]
    exact hasDerivAt_comp_sq_at (f := rodA) (c := 1) (C := 1 / 6) t (dot_nonneg d) (by norm_num)
      (by simp [rodA]) (fun s hs => by linarith [abs_rodA_sub_one hs])
  · have hpos : 0 < dot (line3 c d t) (line3 c d t) := lt_of_le_of_ne (dot_nonneg w) (Ne.symm h0)
    exact HasDerivAt.comp (h := fun u => dot (line3 c d u) (line3 c d u)) t (hasDerivAt_rodA_pos hpos) (hasDerivAt_dot_line c d t)

lemma hasDerivAt_rodB_line (c d : Vec3) (t : ℝ) :
    HasDerivAt (fun u => rodB (dot (line3 c d u) (line3 c d u)))
      (rodB' (dot (line3 c d t) (line3 c d t)) * (2 * dot (line3 c d t) d)) t := by
  set w := line3 c d t
  by_cases h0 : dot w w = 0
  · have hw0 : w = 0 := (dot_eq_zero_iff w).1 h0
    have hwd : dot w d = 0 := by simp [hw0, dot]
    rw [hwd, mul_zero, mul_zero]
    have heq : (fun u => rodB (dot (line3 c d u) (line3 c d u))) =
        fun u => rodB ((u - t) ^ 2 * dot d d) := by
      funext u; rw [dot_line_of_zero hw0 u]
    rw [heq]
    exact hasDerivAt_comp_sq_at (f := rodB) (c := 1 / 2) (C := 1 / 24) t (dot_nonneg d) (by norm_num)
      (by simp [rodB]) (fun s hs => by linarith [abs_rodB_sub_half hs])
  · have hpos : 0 < dot (line3 c d t) (line3 c d t) := lt_of_le_of_ne (dot_nonneg w) (Ne.symm h0)
    exact HasDerivAt.comp (h := fun u => dot (line3 c d u) (line3 c d u)) t (hasDerivAt_rodB_pos hpos) (hasDerivAt_dot_line c d t)

lemma hasDerivAt_rodC_line (c d : Vec3) (t : ℝ) :
    HasDerivAt (fun u => rodC (dot (line3 c d u) (line3 c d u)))
      (rodC' (dot (line3 c d t) (line3 c d t)) * (2 * dot (line3 c d t) d)) t := by
  set w := line3 c d t
  by_cases h0 : dot w w = 0
  · have hw0 : w = 0 := (dot_eq_zero_iff w).1 h0
    have hwd : dot w d = 0 := by simp [hw0, dot]
    rw [hwd, mul_zero, mul_zero]
    have heq : (fun u => rodC (dot (line3 c d u) (line3 c d u))) =
        fun u => rodC ((u - t) ^ 2 * dot d d) := by
      funext u; rw [dot_line_of_zero hw0 u]
    rw [heq]
    exact hasDerivAt_comp_sq_at (f := rodC) (c := 1 / 6) (C := 1 / 120) t (dot_nonneg d) (by norm_num)
      (by simp [rodC]) (fun s hs => by linarith [abs_rodC_sub_sixth hs])
  · have hpos : 0 < dot (line3 c d t) (line3 c d t) := lt_of_le_of_ne (dot_nonneg w) (Ne.symm h0)
    exact HasDerivAt.comp (h := fun u => dot (line3 c d u) (line3 c d u)) t (hasDerivAt_rodC_pos hpos) (hasDerivAt_dot_line c d t)

/-! ### Coordinate-free Lie-algebra identities for `hat` -/

lemma hat_add (u v : Vec3) : hat (u + v) = hat u + hat v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hat] <;> ring

lemma hat_mulVec_hat (w d : Vec3) : hat ((hat w).mulVec d) = hat w * hat d - hat d * hat w := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

lemma hat_sq_mulVec_hat (w d : Vec3) :
    hat ((hat w * hat w).mulVec d) = (dot w d) • hat w - (dot w w) • hat d := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hat, dot, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

lemma hat_mul_hat_mul_hat (w d : Vec3) : hat w * hat d * hat w = -(dot w d) • hat w := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hat, dot, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma hat_sq_mul_hat_mul_hat_sq (w d : Vec3) :
    (hat w * hat w) * hat d * (hat w * hat w) = (dot w d * dot w w) • hat w := by
  calc (hat w * hat w) * hat d * (hat w * hat w)
      = hat w * (hat w * hat d * hat w) * hat w := by simp [Matrix.mul_assoc]
    _ = hat w * (-(dot w d) • hat w) * hat w := by rw [hat_mul_hat_mul_hat]
    _ = -(dot w d) • (hat w * hat w * hat w) := by simp [Matrix.mul_assoc]
    _ = -(dot w d) • (-(dot w w) • hat w) := by rw [hat_cube]
    _ = (dot w d * dot w w) • hat w := by rw [smul_smul]; congr 1; ring

/-- Pure algebraic identity: the raw derivative of `rodMat (c + t • d)` equals `hat (leftJac w *ᵥ d) * rodMat w`. -/
lemma rodMat_deriv_alg (w d : Vec3) :
    (rodA' (dot w w) * (2 * dot w d)) • hat w + rodA (dot w w) • hat d +
    (rodB' (dot w w) * (2 * dot w d)) • (hat w * hat w) +
    rodB (dot w w) • (hat d * hat w + hat w * hat d) =
    hat ((leftJac w).mulVec d) * rodMat w := by
  rw [rodMat_eq_rodAB w]
  by_cases h0 : dot w w = 0
  · have hw0 : w = 0 := (dot_eq_zero_iff w).1 h0
    subst hw0
    have hh0 : hat 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [hat]
    simp [dot, rodA, rodB, rodC, leftJac, hh0]
  · have hpos : 0 < dot w w := lt_of_le_of_ne (dot_nonneg w) (Ne.symm h0)
    have hns : ¬ dot w w ≤ 0 := not_le.2 hpos
    set s := dot w w; set p := dot w d; set r := √s
    set W := hat w; set D := hat d
    have hr : r ≠ 0 := (sqrt_pos.2 hpos).ne'
    have hr2 : r ^ 2 = s := sq_sqrt hpos.le
    have hsc : sin r ^ 2 + cos r ^ 2 = 1 := sin_sq_add_cos_sq r
    set A := rodA s; set B := rodB s; set C := rodC s
    set A' := rodA' s; set B' := rodB' s
    have hA : A = sin r / r := by simp [A, rodA, hns, r]
    have hB : B = (1 - cos r) / s := by simp [B, rodB, hns, r]
    have hC : C = (r - sin r) / (s * r) := by simp [C, rodC, hns, r]
    have hA' : A' = (cos r - sin r / r) / (2 * s) := by simp [A', rodA', hns, r]
    have hB' : B' = (sin r / r - 2 * (1 - cos r) / s) / (2 * s) := by simp [B', rodB', hns, r]
    have hhatJl : hat ((leftJac w).mulVec d) =
        (1 - s * C) • D + (p * C) • W + B • (W * D - D * W) := by
      unfold leftJac
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, hat_add, hat_add,
        show hat (rodB s • (hat w).mulVec d) = rodB s • hat ((hat w).mulVec d) from hat_smul _ _,
        show hat (rodC s • (hat w * hat w).mulVec d) = rodC s • hat ((hat w * hat w).mulVec d) from hat_smul _ _,
        hat_mulVec_hat, hat_sq_mulVec_hat]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, W, D, p, s, B, C]
      ring
    -- Reduce all products of W, D using W³ = -s W, W D W = -p W
    have hW3 : W * W * W = -s • W := hat_cube w
    have hW4 : W * (W * W * W) = -s • (W * W) := by rw [hW3, Matrix.mul_smul]
    have hWDW : W * D * W = -p • W := hat_mul_hat_mul_hat w d
    have hWDW2 : W * D * (W * W) = -p • (W * W) := by
      calc W * D * (W * W) = (W * D * W) * W := by simp [Matrix.mul_assoc]
        _ = (-p • W) * W := by rw [hWDW]
        _ = -p • (W * W) := by simp
    have hDW3 : D * (W * W * W) = -s • (D * W) := by rw [hW3, Matrix.mul_smul]
    have hWW_W : (W * W) * W = -s • W := hW3
    have hWW_WW : (W * W) * (W * W) = -s • (W * W) := by
      calc (W * W) * (W * W) = W * (W * W * W) := by simp [Matrix.mul_assoc]
        _ = -s • (W * W) := hW4
    -- Scalar coefficient identities
    have hc1 : 1 - s * C = A := by rw [hA, hC, ← hr2]; field_simp [hr]; ring
    have hc2 : B * (1 - A - s * C) = 0 := by linear_combination B * hc1
    have hc3 : -p * A * B + p * C - p * s * B * C = A' * (2 * p) := by
      rw [hA, hB, hC, hA', ← hr2]; field_simp [hr]; ring
    have hc4 : -p * B ^ 2 + p * A * C = B' * (2 * p) := by
      rw [hA, hB, hC, hB', ← hr2]; field_simp [hr]; linear_combination -p * hsc
    have hc5 : A - B + s * B ^ 2 - s * A * C = B := by
      rw [hA, hB, hC, ← hr2]; field_simp [hr]; linear_combination hsc
    -- Expand RHS and collect in {W, D, W², D*W, W*D, D*W²}
    rw [hhatJl]
    have hexp :
        ((1 - s * C) • D + (p * C) • W + B • (W * D - D * W)) * (1 + A • W + B • (W * W)) =
        (-p * A * B + p * C - p * s * B * C) • W +
        (1 - s * C) • D +
        (-p * B ^ 2 + p * A * C) • (W * W) +
        (A - B + s * B ^ 2 - s * A * C) • (D * W) +
        B • (W * D) +
        (B * (1 - A - s * C)) • (D * (W * W)) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sub_mul, smul_sub, smul_add, smul_smul]
      rw [show W * D * W = -p • W from hWDW,
        show W * D * (W * W) = -p • (W * W) from hWDW2,
        show D * W * W = D * (W * W) by simp [Matrix.mul_assoc],
        show D * W * (W * W) = -s • (D * W) by rw [show D * W * (W * W) = D * (W * W * W) by simp [Matrix.mul_assoc], hDW3],
        show W * (W * W) = -s • W by rw [← Matrix.mul_assoc, hW3]]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp, hc1, hc2, hc3, hc4, hc5, zero_smul, add_zero]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Componentwise exact first derivative of `t ↦ rodMat (c + t • d) *ᵥ v`. -/
lemma hasDerivAt_rodMat_mulVec (c d v : Vec3) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun u => (rodMat (line3 c d u)).mulVec v i)
      (((hat ((leftJac (line3 c d t)).mulVec d)).mulVec ((rodMat (line3 c d t)).mulVec v)) i) t := by
  have heq : (fun u => (rodMat (line3 c d u)).mulVec v i) =
      fun u => ∑ j : Fin 3, (rodMat (line3 c d u)) i j * v j := by
    funext u; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  have hmat : ∀ j : Fin 3,
      HasDerivAt (fun u => rodMat (line3 c d u) i j)
        ((hat ((leftJac (line3 c d t)).mulVec d) * rodMat (line3 c d t)) i j) t := by
    intro j
    have hre : (fun u => rodMat (line3 c d u) i j) =
        fun u => (1 : M3) i j + rodA (dot (line3 c d u) (line3 c d u)) * hat (line3 c d u) i j +
          rodB (dot (line3 c d u) (line3 c d u)) * (hat (line3 c d u) * hat (line3 c d u)) i j := by
      funext u; rw [rodMat_eq_rodAB]; simp
    rw [hre, ← rodMat_deriv_alg (line3 c d t) d]
    have hW : ∀ a b : Fin 3, HasDerivAt (fun u => hat (line3 c d u) a b) (hat d a b) t := by
      intro a b
      have hlin : ∀ k : Fin 3, HasDerivAt (fun u => line3 c d u k) (d k) t := by
        intro k
        refine ((hasDerivAt_const t (c k)).fun_add ((hasDerivAt_id' t).mul_const (d k))).congr_deriv ?_
        simp
      fin_cases a <;> fin_cases b <;> simp only [hat, Matrix.of_apply]
      · exact hasDerivAt_const t 0
      · exact (hlin 2).fun_neg
      · exact hlin 1
      · exact hlin 2
      · exact hasDerivAt_const t 0
      · exact (hlin 0).fun_neg
      · exact (hlin 1).fun_neg
      · exact hlin 0
      · exact hasDerivAt_const t 0
    have hW2 : HasDerivAt (fun u => (hat (line3 c d u) * hat (line3 c d u)) i j)
        ((hat d * hat (line3 c d t) + hat (line3 c d t) * hat d) i j) t := by
      have hsum : (fun u => (hat (line3 c d u) * hat (line3 c d u)) i j) =
          fun u => ∑ k : Fin 3, hat (line3 c d u) i k * hat (line3 c d u) k j := by
        funext u; simp [Matrix.mul_apply]
      rw [hsum]
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hW i k).fun_mul (hW k j)
      convert hd using 1
      simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
    have h1 := ((hasDerivAt_const t ((1 : M3) i j)).fun_add
      ((hasDerivAt_rodA_line c d t).fun_mul (hW i j))).fun_add
      ((hasDerivAt_rodB_line c d t).fun_mul hW2)
    refine h1.congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hmat j).mul_const (v j)
  refine hd.congr_deriv ?_
  change ((hat ((leftJac (line3 c d t)).mulVec d) * rodMat (line3 c d t)).mulVec v) i = _
  rw [Matrix.mulVec_mulVec]

/-! ### Exact first-order norm bound: `‖leftJac w *ᵥ d‖ ≤ ‖d‖` and Lipschitz constant `1` -/

lemma dot_leftJac_mulVec (w d : Vec3) :
    dot ((leftJac w).mulVec d) ((leftJac w).mulVec d) =
      dot d d - (if dot w w ≤ 0 then 0 else (1 - 2 * rodB (dot w w)) / dot w w) *
        dot (cross w d) (cross w d) := by
  by_cases h0 : dot w w = 0
  · have hw0 : w = 0 := (dot_eq_zero_iff w).1 h0
    subst hw0
    have hh0 : hat 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [hat]
    simp [leftJac, hh0, cross, dot]
  · have hpos : 0 < dot w w := lt_of_le_of_ne (dot_nonneg w) (Ne.symm h0)
    have hns : ¬ dot w w ≤ 0 := not_le.2 hpos
    simp only [hns, ↓reduceIte]
    set s := dot w w; set r := √s
    have hr : r ≠ 0 := (sqrt_pos.2 hpos).ne'
    have hr2 : r ^ 2 = s := sq_sqrt hpos.le
    have hsc : sin r ^ 2 + cos r ^ 2 = 1 := sin_sq_add_cos_sq r
    have hB : rodB s = (1 - cos r) / s := by simp [rodB, hns, r]
    have hC : rodC s = (r - sin r) / (s * r) := by simp [rodC, hns, r]
    -- Expand leftJac w *ᵥ d = d + B (w × d) + C (w × (w × d))
    have hlj : (leftJac w).mulVec d =
        d + rodB s • cross w d + rodC s • cross w (cross w d) := by
      unfold leftJac
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hat_mulVec, hat_mulVec]
    have h1 : dot ((leftJac w).mulVec d) ((leftJac w).mulVec d) =
        dot d d + (rodB s ^ 2 + s * rodC s ^ 2 - 2 * rodC s) * dot (cross w d) (cross w d) := by
      rw [hlj]
      have hsdef : s = dot w w := rfl
      rw [hsdef]
      simp only [cross, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]; ring
    rw [h1]
    have hcoeff : rodB s ^ 2 + s * rodC s ^ 2 - 2 * rodC s = -((1 - 2 * rodB s) / s) := by
      rw [hB, hC, ← hr2]; field_simp [hr]; linear_combination hsc
    rw [hcoeff]; ring

lemma vnorm_leftJac_mulVec_le (w d : Vec3) : vnorm ((leftJac w).mulVec d) ≤ vnorm d := by
  unfold vnorm; apply sqrt_le_sqrt
  rw [dot_leftJac_mulVec]
  by_cases h0 : dot w w ≤ 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    push Not at h0
    have hB : 2 * rodB (dot w w) ≤ 1 := by
      have h1 := one_sub_sq_div_two_le_cos (sqrt_nonneg (dot w w))
      rw [sq_sqrt h0.le] at h1
      unfold rodB; simp only [not_le.2 h0, ↓reduceIte]
      rw [mul_div_assoc', div_le_one h0]; linarith
    have hnn : 0 ≤ (1 - 2 * rodB (dot w w)) / dot w w * dot (cross w d) (cross w d) :=
      mul_nonneg (div_nonneg (by linarith) h0.le) (dot_nonneg _)
    linarith

/-- **Exact Lipschitz bound on `SO(3)` (constant `1`):** `‖rodMat (c + d) *ᵥ v − rodMat c *ᵥ v‖₂ ≤ ‖d‖₂ ‖v‖₂`. -/
theorem vnorm_rodMat_sub_le (c d v : Vec3) :
    vnorm ((rodMat (c + d)).mulVec v - (rodMat c).mulVec v) ≤ vnorm d * vnorm v := by
  set δ := (rodMat (c + d)).mulVec v - (rodMat c).mulVec v
  by_cases hδ : vnorm δ = 0
  · rw [hδ]; exact mul_nonneg (vnorm_nonneg d) (vnorm_nonneg v)
  · have hδpos : 0 < vnorm δ := lt_of_le_of_ne (vnorm_nonneg δ) (Ne.symm hδ)
    -- Apply MVT to g(t) = dot δ (rodMat (c + t • d) *ᵥ v) on [0, 1]
    set g : ℝ → ℝ := fun t => dot δ ((rodMat (line3 c d t)).mulVec v)
    have hgd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt g (dot δ ((hat ((leftJac (line3 c d t)).mulVec d)).mulVec
          ((rodMat (line3 c d t)).mulVec v))) t := by
      intro t _
      have h0 := (hasDerivAt_rodMat_mulVec c d v t 0).const_mul (δ 0)
      have h1 := (hasDerivAt_rodMat_mulVec c d v t 1).const_mul (δ 1)
      have h2 := (hasDerivAt_rodMat_mulVec c d v t 2).const_mul (δ 2)
      simpa [g, dot] using (h0.fun_add h1).fun_add h2
    have hcont : ContinuousOn g (Set.Icc 0 1) :=
      fun t ht => (hgd t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (Set.Ioo 0 1) :=
      fun t ht => (hgd t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope g
      (fun t => dot δ ((hat ((leftJac (line3 c d t)).mulVec d)).mulVec ((rodMat (line3 c d t)).mulVec v)))
      (by norm_num : (0 : ℝ) < 1) hcont (fun t ht => hgd t (Set.Ioo_subset_Icc_self ht))
    have hg10 : g 1 - g 0 = vnorm δ ^ 2 := by
      rw [vnorm_sq]
      have hl1 : line3 c d 1 = c + d := by simp [line3]
      have hl0 : line3 c d 0 = c := by simp [line3]
      simp only [g, hl1, hl0, δ, dot, Pi.sub_apply]; ring
    rw [hg10, sub_zero, div_one] at hmv
    have hbound : vnorm δ ^ 2 ≤ vnorm δ * (vnorm d * vnorm v) := by
      rw [← hmv]
      calc dot δ ((hat ((leftJac (line3 c d ξ)).mulVec d)).mulVec ((rodMat (line3 c d ξ)).mulVec v))
          ≤ |dot δ ((hat ((leftJac (line3 c d ξ)).mulVec d)).mulVec ((rodMat (line3 c d ξ)).mulVec v))| :=
            le_abs_self _
        _ ≤ vnorm δ * vnorm ((hat ((leftJac (line3 c d ξ)).mulVec d)).mulVec ((rodMat (line3 c d ξ)).mulVec v)) :=
            abs_dot_le_vnorm _ _
        _ ≤ vnorm δ * (vnorm ((leftJac (line3 c d ξ)).mulVec d) * vnorm ((rodMat (line3 c d ξ)).mulVec v)) :=
            mul_le_mul_of_nonneg_left (vnorm_hat_mulVec_le _ _) (vnorm_nonneg δ)
        _ = vnorm δ * (vnorm ((leftJac (line3 c d ξ)).mulVec d) * vnorm v) := by
            rw [vnorm_orth_mulVec (rodMat_so3 _).1]
        _ ≤ vnorm δ * (vnorm d * vnorm v) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (vnorm_leftJac_mulVec_le _ _) (vnorm_nonneg v))
              (vnorm_nonneg δ)
    nlinarith

/-! ### Exact second derivative of `rodMat (c + t • d) *ᵥ v` and algebraic norm bound `≤ ‖d‖² ‖v‖` -/

/-- `a(w, d) = d/dt (leftJac (c + t • d) *ᵥ d)`. -/
noncomputable def leftJacDeriv (w d : Vec3) : Vec3 :=
  (rodB' (dot w w) * (2 * dot w d)) • cross w d +
  (rodC' (dot w w) * (2 * dot w d)) • ((dot w d) • w - (dot w w) • d) +
  rodC (dot w w) • ((dot d d) • w - (dot w d) • d)

lemma hasDerivAt_leftJac_mulVec (c d : Vec3) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun u => ((leftJac (line3 c d u)).mulVec d) i) (leftJacDeriv (line3 c d t) d i) t := by
  have heq : (fun u => ((leftJac (line3 c d u)).mulVec d) i) =
      fun u => d i + rodB (dot (line3 c d u) (line3 c d u)) * cross (line3 c d u) d i +
        rodC (dot (line3 c d u) (line3 c d u)) *
          (dot (line3 c d u) d * line3 c d u i - dot (line3 c d u) (line3 c d u) * d i) := by
    funext u
    fin_cases i <;>
      simp [leftJac, hat, cross, dot, line3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      ring
  rw [heq]
  have hcr : (fun u => cross (line3 c d u) d i) = fun _ => cross c d i := by
    funext u; fin_cases i <;> simp [line3, cross] <;> ring
  have hcr_eq : cross (line3 c d t) d i = cross c d i := congrFun hcr t
  have hlin : HasDerivAt (fun u => line3 c d u i) (d i) t := by
    refine ((hasDerivAt_const t (c i)).fun_add ((hasDerivAt_id' t).mul_const (d i))).congr_deriv ?_
    simp
  have hwd : HasDerivAt (fun u => dot (line3 c d u) d) (dot d d) t := by
    have : (fun u => dot (line3 c d u) d) = fun u => dot c d + dot d d * u := by
      funext u; simp [line3, dot, Pi.add_apply, Pi.smul_apply]; ring
    rw [this]
    refine ((hasDerivAt_const t (dot c d)).fun_add ((hasDerivAt_id' t).const_mul (dot d d))).congr_deriv ?_
    simp
  have hterm3 : HasDerivAt
      (fun u => dot (line3 c d u) d * line3 c d u i - dot (line3 c d u) (line3 c d u) * d i)
      (dot d d * line3 c d t i - dot (line3 c d t) d * d i) t := by
    refine ((hwd.fun_mul hlin).fun_sub ((hasDerivAt_dot_line c d t).mul_const (d i))).congr_deriv ?_
    ring
  have hterm2 : HasDerivAt (fun u => rodB (dot (line3 c d u) (line3 c d u)) * cross (line3 c d u) d i)
      (rodB' (dot (line3 c d t) (line3 c d t)) * (2 * dot (line3 c d t) d) * cross c d i) t := by
    have h2eq : (fun u => rodB (dot (line3 c d u) (line3 c d u)) * cross (line3 c d u) d i) =
        fun u => rodB (dot (line3 c d u) (line3 c d u)) * cross c d i := by
      funext u; rw [congrFun hcr u]
    rw [h2eq]; exact (hasDerivAt_rodB_line c d t).mul_const (cross c d i)
  have h1 := ((hasDerivAt_const t (d i)).fun_add hterm2).fun_add
    ((hasDerivAt_rodC_line c d t).fun_mul hterm3)
  refine h1.congr_deriv ?_
  simp only [leftJacDeriv, hcr_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Componentwise exact second derivative of `t ↦ rodMat (c + t • d) *ᵥ v`. -/
lemma hasDerivAt_rodMat_mulVec_d2 (c d v : Vec3) (t : ℝ) (i : Fin 3) :
    HasDerivAt
      (fun u => ((hat ((leftJac (line3 c d u)).mulVec d)).mulVec ((rodMat (line3 c d u)).mulVec v)) i)
      (((hat (leftJacDeriv (line3 c d t) d)).mulVec ((rodMat (line3 c d t)).mulVec v) +
        (hat ((leftJac (line3 c d t)).mulVec d)).mulVec
          ((hat ((leftJac (line3 c d t)).mulVec d)).mulVec ((rodMat (line3 c d t)).mulVec v))) i) t := by
  have hu := hasDerivAt_leftJac_mulVec c d t
  have hx := hasDerivAt_rodMat_mulVec c d v t
  have hcr : ∀ u, ((hat ((leftJac (line3 c d u)).mulVec d)).mulVec ((rodMat (line3 c d u)).mulVec v)) i =
      cross ((leftJac (line3 c d u)).mulVec d) ((rodMat (line3 c d u)).mulVec v) i := fun u => by rw [hat_mulVec]
  simp_rw [hcr]
  match i with
  | 0 =>
    have h := ((hu 1).fun_mul (hx 2)).fun_sub ((hu 2).fun_mul (hx 1))
    refine h.congr_deriv ?_
    simp only [Pi.add_apply, hat_mulVec, cross, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]; ring
  | 1 =>
    have h := ((hu 2).fun_mul (hx 0)).fun_sub ((hu 0).fun_mul (hx 2))
    refine h.congr_deriv ?_
    simp only [Pi.add_apply, hat_mulVec, cross, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]; ring
  | 2 =>
    have h := ((hu 0).fun_mul (hx 1)).fun_sub ((hu 1).fun_mul (hx 0))
    refine h.congr_deriv ?_
    simp only [Pi.add_apply, hat_mulVec, cross, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]; ring

/-- Purely algebraic 3D norm bound: `‖a × x + u × (u × x)‖² ≤ (‖u‖⁴ + 2‖a‖²) ‖x‖²`. -/
lemma dot_hat_add_hat_sq_le (a u x : Vec3) :
    dot (cross a x + cross u (cross u x)) (cross a x + cross u (cross u x)) ≤
      (dot u u ^ 2 + 2 * dot a a) * dot x x := by
  have hid : dot (cross a x + cross u (cross u x)) (cross a x + cross u (cross u x)) =
      dot (cross a x) (cross a x) + dot u u * dot (cross u x) (cross u x) -
      2 * dot u x * dot (cross a u) x := by
    simp [dot, cross, Pi.add_apply]; ring
  rw [hid]
  have h1 : dot (cross a x) (cross a x) ≤ dot a a * dot x x := by
    have := gram_cross a x; nlinarith [sq_nonneg (dot a x)]
  have h2 : dot (cross u x) (cross u x) = dot u u * dot x x - dot u x ^ 2 := by
    have := gram_cross u x; linarith
  have h3 : dot (cross a u) x ^ 2 ≤ dot (cross a u) (cross a u) * dot x x := by
    have := gram_cross (cross a u) x; nlinarith [dot_nonneg (cross (cross a u) x)]
  have h4 : dot (cross a u) (cross a u) ≤ dot a a * dot u u := by
    have := gram_cross a u; nlinarith [sq_nonneg (dot a u)]
  have h5 : -(2 * dot u x * dot (cross a u) x) ≤
      dot u u * dot u x ^ 2 + dot a a * dot x x := by
    have hsq : dot (cross a u) x ^ 2 ≤ (dot a a * dot u u) * dot x x :=
      h3.trans (mul_le_mul_of_nonneg_right h4 (dot_nonneg x))
    have hdu : 0 ≤ dot u u := dot_nonneg u
    have hda : 0 ≤ dot a a := dot_nonneg a
    have hdx : 0 ≤ dot x x := dot_nonneg x
    have ham : 0 ≤ (√(dot u u) * dot u x + √(dot a a * dot x x)) ^ 2 := sq_nonneg _
    have hcs : |dot (cross a u) x| ≤ √(dot u u) * √(dot a a * dot x x) := by
      rw [← sqrt_sq_eq_abs, ← sqrt_mul hdu]
      exact sqrt_le_sqrt (by linarith)
    have hcs2 := (abs_le.1 hcs).1
    have hcs3 := (abs_le.1 hcs).2
    have h1' : -(dot u x * dot (cross a u) x) ≤ |dot u x| * (√(dot u u) * √(dot a a * dot x x)) := by
      have : |dot u x * dot (cross a u) x| ≤ |dot u x| * (√(dot u u) * √(dot a a * dot x x)) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
      linarith [(abs_le.1 this).1]
    have ham2 : 2 * (|dot u x| * (√(dot u u) * √(dot a a * dot x x))) ≤
        dot u u * dot u x ^ 2 + dot a a * dot x x := by
      have := sq_nonneg (√(dot u u) * |dot u x| - √(dot a a * dot x x))
      have hsq1 : (√(dot u u) * |dot u x|) ^ 2 = dot u u * dot u x ^ 2 := by
        rw [mul_pow, sq_sqrt hdu, sq_abs]
      have hsq2 : √(dot a a * dot x x) ^ 2 = dot a a * dot x x := sq_sqrt (mul_nonneg hda hdx)
      nlinarith
    linarith
  rw [h2]
  nlinarith [dot_nonneg u]

/-- Scalar bounds on `rodB`, `rodC`, `rodB'` for `0 ≤ s ≤ 1`. -/
private lemma rod_scalar_bounds_unit {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (0 ≤ rodC s ∧ rodC s ≤ 1 / 6) ∧
    (0 ≤ rodB s - 2 * rodC s ∧ rodB s - 2 * rodC s ≤ 1 / 6) ∧
    (|rodB' s| ≤ 1 / 24) ∧
    (1 / 2 - s / 24 ≤ rodB s ∧ rodB s ≤ 1 / 2 - s / 24 + s ^ 2 / 720) := by
  have hB := rodB_bounds hs0
  have hC := rodC_bounds hs0
  have hs2 : s ^ 2 ≤ s := by nlinarith
  have hs3 : s ^ 3 ≤ s ^ 2 := by nlinarith
  have hs4 : s ^ 4 ≤ s ^ 3 := by nlinarith
  have hs5 : s ^ 5 ≤ s ^ 4 := by nlinarith
  have hC0 : 0 ≤ rodC s := by linarith [hC.1, sq_nonneg s, pow_nonneg hs0 3, pow_nonneg hs0 4, pow_nonneg hs0 5]
  have hC1 : rodC s ≤ 1 / 6 := by nlinarith [hC.2, sq_nonneg s, pow_nonneg hs0 3, pow_nonneg hs0 4]
  have hBC0 : 0 ≤ rodB s - 2 * rodC s := by nlinarith [hB.1, hC.2]
  have hBC1 : rodB s - 2 * rodC s ≤ 1 / 6 := by nlinarith [hB.2, hC.1]
  have hBlo : 1 / 2 - s / 24 ≤ rodB s := by nlinarith [hB.1]
  have hBhi : rodB s ≤ 1 / 2 - s / 24 + s ^ 2 / 720 := by nlinarith [hB.2]
  have hBp : |rodB' s| ≤ 1 / 24 := by
    unfold rodB'
    by_cases h0 : s ≤ 0
    · simp [h0]
    · push Not at h0
      simp only [not_le.2 h0, ↓reduceIte]
      have hA := rodA_bounds hs0
      have hAeq : sin (√s) / √s = rodA s := by simp [rodA, not_le.2 h0]
      have hBeq : (1 - cos (√s)) / s = rodB s := by simp [rodB, not_le.2 h0]
      rw [hAeq, mul_div_assoc, hBeq, abs_le]
      constructor
      · rw [le_div_iff₀ (by linarith : 0 < 2 * s)]
        nlinarith [hA.1, hB.2]
      · rw [div_le_iff₀ (by linarith : 0 < 2 * s)]
        nlinarith [hA.2, hB.1]
  exact ⟨⟨hC0, hC1⟩, ⟨hBC0, hBC1⟩, hBp, ⟨hBlo, hBhi⟩⟩

/-- Norm squared of `leftJacDeriv w d`: `‖a(w, d)‖² ≤ (5 / 144) ‖d‖² ‖w × d‖²` for `‖w‖² ≤ 1`. -/
lemma dot_leftJacDeriv_le {w d : Vec3} (hw : dot w w ≤ 1) :
    dot (leftJacDeriv w d) (leftJacDeriv w d) ≤ (5 / 144 : ℝ) * dot d d * dot (cross w d) (cross w d) := by
  by_cases h0 : dot w w = 0
  · have hw0 : w = 0 := (dot_eq_zero_iff w).1 h0
    subst hw0
    simp [leftJacDeriv, cross, dot]
  · have hpos : 0 < dot w w := lt_of_le_of_ne (dot_nonneg w) (Ne.symm h0)
    have hns : ¬ dot w w ≤ 0 := not_le.2 hpos
    set s := dot w w; set p := dot w d; set n := dot d d; set q2 := dot (cross w d) (cross w d)
    have hgram : q2 = s * n - p ^ 2 := by have := gram_cross w d; linarith
    have hq2 : 0 ≤ q2 := dot_nonneg _
    have hsc := rod_scalar_bounds_unit hpos.le hw
    have h2sCp : 2 * s * rodC' s + rodC s = rodB s - 2 * rodC s := by
      unfold rodC' rodB rodC
      simp only [hns, ↓reduceIte]
      field_simp [hpos.ne']; ring
    -- Exact orthogonal decomposition of leftJacDeriv w d:
    -- component along (w × d) + component in span(w, d)
    have hdecomp : s * dot (leftJacDeriv w d) (leftJacDeriv w d) =
        s * (2 * p * rodB' s) ^ 2 * q2 +
        (q2 * rodC s) ^ 2 +
        p ^ 2 * (2 * s * rodC' s + rodC s) ^ 2 * q2 := by
      simp only [leftJacDeriv, dot, cross, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
        s, p, q2]
      ring
    rw [h2sCp] at hdecomp
    have hC2 : rodC s ^ 2 ≤ 1 / 36 := by nlinarith [hsc.1.1, hsc.1.2]
    have hBC2 : (rodB s - 2 * rodC s) ^ 2 ≤ 1 / 36 := by nlinarith [hsc.2.1.1, hsc.2.1.2]
    have hBp2 : (2 * rodB' s) ^ 2 ≤ 1 / 144 := by
      have := abs_le.1 hsc.2.2.1; nlinarith
    have hbound : s * dot (leftJacDeriv w d) (leftJacDeriv w d) ≤
        s * ((5 / 144 : ℝ) * n * q2) := by
      rw [hdecomp]
      have h1 : s * (2 * p * rodB' s) ^ 2 * q2 ≤ (1 / 144 : ℝ) * p ^ 2 * q2 := by
        have : s * (2 * p * rodB' s) ^ 2 * q2 = (s * (2 * rodB' s) ^ 2) * (p ^ 2 * q2) := by ring
        rw [this]
        have hsbp : s * (2 * rodB' s) ^ 2 ≤ 1 / 144 := by nlinarith [hBp2, sq_nonneg (2 * rodB' s)]
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hsbp (mul_nonneg (sq_nonneg p) hq2)
      have h2 : (q2 * rodC s) ^ 2 ≤ (1 / 36 : ℝ) * q2 * q2 := by
        have : (q2 * rodC s) ^ 2 = rodC s ^ 2 * (q2 * q2) := by ring
        rw [this]; simpa [mul_assoc] using mul_le_mul_of_nonneg_right hC2 (mul_nonneg hq2 hq2)
      have h3 : p ^ 2 * (rodB s - 2 * rodC s) ^ 2 * q2 ≤ (1 / 36 : ℝ) * p ^ 2 * q2 := by
        have : p ^ 2 * (rodB s - 2 * rodC s) ^ 2 * q2 = (rodB s - 2 * rodC s) ^ 2 * (p ^ 2 * q2) := by ring
        rw [this]; simpa [mul_assoc] using mul_le_mul_of_nonneg_right hBC2 (mul_nonneg (sq_nonneg p) hq2)
      nlinarith [hgram, hq2, sq_nonneg p]
    exact le_of_mul_le_mul_left hbound hpos

/-- **Exact second-order norm bound on `SO(3)` (constant `1`):** for `‖w‖₂ ≤ 1`,
    `‖(hat a + hat u²) x‖₂ ≤ ‖d‖₂² ‖x‖₂`. -/
theorem vnorm_rodMat_d2_le {w d x : Vec3} (hw : dot w w ≤ 1) :
    vnorm ((hat (leftJacDeriv w d)).mulVec x +
      (hat ((leftJac w).mulVec d)).mulVec ((hat ((leftJac w).mulVec d)).mulVec x)) ≤
      vnorm d ^ 2 * vnorm x := by
  rw [hat_mulVec, hat_mulVec, hat_mulVec]
  set u := (leftJac w).mulVec d
  set a := leftJacDeriv w d
  have h1 := dot_hat_add_hat_sq_le a u x
  have h2 : dot u u ^ 2 + 2 * dot a a ≤ dot d d ^ 2 := by
    have ha := dot_leftJacDeriv_le (d := d) hw
    have hu := dot_leftJac_mulVec w d
    by_cases h0 : dot w w ≤ 0
    · simp only [h0, ↓reduceIte, zero_mul, sub_zero] at hu
      have hw0 : w = 0 := (dot_eq_zero_iff w).1 (le_antisymm h0 (dot_nonneg w))
      subst hw0
      have ha0 : dot a a = 0 := by simp [a, leftJacDeriv, cross, dot]
      rw [hu, ha0]; linarith
    · push Not at h0
      simp only [not_le.2 h0, ↓reduceIte] at hu
      set s := dot w w; set n := dot d d; set q2 := dot (cross w d) (cross w d)
      have hsc := rod_scalar_bounds_unit h0.le hw
      set α := (1 - 2 * rodB s) / s
      have hα_lo : 29 / 360 ≤ α := by
        rw [le_div_iff₀ h0]; nlinarith [hsc.2.2.2.2]
      have hα_hi : α ≤ 1 / 12 := by
        rw [div_le_iff₀ h0]; linarith [hsc.2.2.2.1]
      have hq2_le : q2 ≤ s * n := by have := gram_cross w d; nlinarith [sq_nonneg (dot w d)]
      have hq2_le_n : q2 ≤ n := by nlinarith [dot_nonneg d]
      have hq2_nn : 0 ≤ q2 := dot_nonneg _
      have hu2 : dot u u ^ 2 ≤ n ^ 2 - (2 * α - α ^ 2) * n * q2 := by
        rw [hu]
        have : (n - α * q2) ^ 2 = n ^ 2 - 2 * α * n * q2 + α ^ 2 * q2 ^ 2 := by ring
        rw [this]
        have : α ^ 2 * q2 ^ 2 ≤ α ^ 2 * (n * q2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [hq2_le_n, hq2_nn]) (sq_nonneg α)
        linarith
      have hcoef : (5 / 72 : ℝ) ≤ 2 * α - α ^ 2 := by nlinarith [hα_lo, hα_hi]
      nlinarith [mul_nonneg (dot_nonneg d) hq2_nn]
  have hsq : dot (cross a x + cross u (cross u x)) (cross a x + cross u (cross u x)) ≤
      (vnorm d ^ 2 * vnorm x) ^ 2 := by
    calc dot (cross a x + cross u (cross u x)) (cross a x + cross u (cross u x))
        ≤ (dot u u ^ 2 + 2 * dot a a) * dot x x := h1
      _ ≤ dot d d ^ 2 * dot x x := mul_le_mul_of_nonneg_right h2 (dot_nonneg x)
      _ = (vnorm d ^ 2 * vnorm x) ^ 2 := by rw [← vnorm_sq d, ← vnorm_sq x]; ring
  rw [← sqrt_sq (mul_nonneg (sq_nonneg (vnorm d)) (vnorm_nonneg x))]
  exact sqrt_le_sqrt hsq

/-! ### Contact-function wedge and second-order Taylor bounds for `n4LocalModel` -/

/-- Exact wedge soundness from box center (constant `1`): if for each `o : Fin 3`,
    `dot (E_j(c) O_{m,o}) (E_i(c) P_m) > ‖O_{m,o}‖ ‖P_m‖ (r_i + r_j)`, then `n4LocalModel.wedge B m`. -/
theorem contact_wedge_of_center (B : Box) (c : Fin 9 → ℝ) (m : Fin 24)
    (r : Fin 4 → ℝ) (hr : ∀ ω, B.Mem ω → ∀ q : Fin 4, vnorm (omegaBlock (fun a => ω a - c a) q) ≤ r q)
    (hpos : ∀ o : Fin 3,
      vnorm (contactO m o) * vnorm (contactP m) * (r (contactSpecs m).i + r (contactSpecs m).j) <
        dot ((localE c (contactSpecs m).j).mulVec (contactO m o))
            ((localE c (contactSpecs m).i).mulVec (contactP m))) :
    n4LocalModel.wedge B m := by
  intro ω hω o
  set i := (contactSpecs m).i
  set j := (contactSpecs m).j
  set P := contactP m
  set O := contactO m o
  set d : Fin 9 → ℝ := fun a => ω a - c a
  have hω_eq : ∀ q : Fin 4, omegaBlock ω q = omegaBlock c q + omegaBlock d q := by
    intro q; fin_cases q <;> (funext k; fin_cases k <;> simp [omegaBlock, d])
  have hdiff_any : ∀ (q : Fin 4) (v : Vec3),
      vnorm ((localE ω q).mulVec v - (localE c q).mulVec v) ≤ r q * vnorm v := by
    intro q v
    simp only [localE, hω_eq q]
    exact (vnorm_rodMat_sub_le _ _ _).trans (mul_le_mul_of_nonneg_right (hr ω hω q) (vnorm_nonneg v))
  have hdiff_i := hdiff_any i P
  have hdiff_j := hdiff_any j O
  have horth_i : vnorm ((localE ω i).mulVec P) = vnorm P := vnorm_orth_mulVec (localE_so3 ω i).1 P
  have horth_j : vnorm ((localE c j).mulVec O) = vnorm O := vnorm_orth_mulVec (localE_so3 c j).1 O
  have hsplit :
      dot ((localE c j).mulVec O) ((localE c i).mulVec P) -
        dot ((localE ω j).mulVec O) ((localE ω i).mulVec P) =
      -dot ((localE ω j).mulVec O - (localE c j).mulVec O) ((localE ω i).mulVec P) -
       dot ((localE c j).mulVec O) ((localE ω i).mulVec P - (localE c i).mulVec P) := by
    simp [dot, Pi.sub_apply]; ring
  have hb1 : |dot ((localE ω j).mulVec O - (localE c j).mulVec O) ((localE ω i).mulVec P)| ≤
      r j * vnorm O * vnorm P := by
    calc |dot _ _| ≤ vnorm ((localE ω j).mulVec O - (localE c j).mulVec O) * vnorm ((localE ω i).mulVec P) :=
          abs_dot_le_vnorm _ _
      _ = vnorm ((localE ω j).mulVec O - (localE c j).mulVec O) * vnorm P := by rw [horth_i]
      _ ≤ r j * vnorm O * vnorm P := mul_le_mul_of_nonneg_right hdiff_j (vnorm_nonneg P)
  have hb2 : |dot ((localE c j).mulVec O) ((localE ω i).mulVec P - (localE c i).mulVec P)| ≤
      vnorm O * (r i * vnorm P) := by
    calc |dot _ _| ≤ vnorm ((localE c j).mulVec O) * vnorm ((localE ω i).mulVec P - (localE c i).mulVec P) :=
          abs_dot_le_vnorm _ _
      _ = vnorm O * vnorm ((localE ω i).mulVec P - (localE c i).mulVec P) := by rw [horth_j]
      _ ≤ vnorm O * (r i * vnorm P) := mul_le_mul_of_nonneg_left hdiff_i (vnorm_nonneg O)
  have := (abs_le.1 hb1).1; have := (abs_le.1 hb2).1
  linarith [hpos o]

/-- Exact gradient of contact `m` at center `c` (matches `n4shell_check.c`). -/
noncomputable def contactGrad (m : Fin 24) (c : Fin 9 → ℝ) : Fin 9 → ℝ :=
  let i := (contactSpecs m).i
  let j := (contactSpecs m).j
  let Pw := (localE c i).mulVec (contactP m)
  let nw := (localE c j).mulVec (contactN m)
  let gi : Vec3 := -((leftJac (omegaBlock c i))ᵀ.mulVec (cross Pw nw))
  let gj : Vec3 := -((leftJac (omegaBlock c j))ᵀ.mulVec (cross nw Pw))
  fun a =>
    let q : Fin 4 := ⟨a.val / 3 + 1, by omega⟩
    let k : Fin 3 := ⟨a.val % 3, by omega⟩
    (if i = q then gi k else 0) + (if j = q then gj k else 0)

/-- Second-order Taylor bound for a scalar `C²` function on `[0, 1]`:
    if `|f''(t)| ≤ M` on `[0, 1]`, then `|f(1) − f(0) − f'(0)| ≤ M / 2`. -/
private lemma taylor2_bound_unit {f f' f'' : ℝ → ℝ} {M : ℝ}
    (hf' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf'' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f'' t| ≤ M) :
    |f 1 - f 0 - f' 0| ≤ M / 2 := by
  have haux : ∀ sgn : ℝ, |sgn| ≤ 1 →
      sgn * (f 1 - f 0 - f' 0) ≤ M / 2 := by
    intro sgn hsgn
    set g : ℝ → ℝ := fun t => M / 2 * t ^ 2 - sgn * (f t - f 0 - f' 0 * t)
    set g' : ℝ → ℝ := fun t => M * t - sgn * (f' t - f' 0)
    have hg0 : g 0 = 0 := by simp [g]
    have hg'0 : g' 0 = 0 := by simp [g']
    have hg'd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (M - sgn * f'' t) t := by
      intro t ht
      refine (((hasDerivAt_id' t).const_mul M).fun_sub (((hf'' t ht).sub_const (f' 0)).const_mul sgn)).congr_deriv ?_
      ring
    have hg'_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g' t := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; linarith [hg'0]
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hcont : ContinuousOn g' (Set.Icc 0 t) :=
          fun u hu => (hg'd u ⟨hu.1, hu.2.trans ht.2⟩).continuousAt.continuousWithinAt
        obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope g' (fun u => M - sgn * f'' u) htpos hcont
          (fun u hu => hg'd u ⟨hu.1.le, hu.2.le.trans ht.2⟩)
        have hξ' : ξ ∈ Set.Icc (0 : ℝ) 1 := ⟨hξ.1.le, hξ.2.le.trans ht.2⟩
        have hpos : 0 ≤ M - sgn * f'' ξ := by
          have := hM ξ hξ'
          have hmul : |sgn * f'' ξ| ≤ M := by
            rw [abs_mul]; calc |sgn| * |f'' ξ| ≤ 1 * M := mul_le_mul hsgn this (abs_nonneg _) (by norm_num)
              _ = M := one_mul M
          linarith [(abs_le.1 hmul).2]
        rw [hg'0, sub_zero] at hmv
        have : g' t = (M - sgn * f'' ξ) * t := by field_simp [htpos.ne'] at hmv ⊢; linarith
        rw [this]; exact mul_nonneg hpos ht.1
    have hgd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
      intro t ht
      refine (((hasDerivAt_pow 2 t).const_mul (M / 2)).fun_sub
        ((((hf' t ht).sub_const (f 0)).fun_sub ((hasDerivAt_id' t).const_mul (f' 0))).const_mul sgn)).congr_deriv ?_
      simp only [g']; ring
    have hcont : ContinuousOn g (Set.Icc 0 1) :=
      fun u hu => (hgd u hu).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num : (0 : ℝ) < 1) hcont
      (fun u hu => hgd u (Set.Ioo_subset_Icc_self hu))
    rw [hg0, sub_zero, sub_zero, div_one] at hmv
    have hg1 : 0 ≤ g 1 := by rw [← hmv]; exact hg'_nn ξ (Set.Ioo_subset_Icc_self hξ)
    simp only [g, one_pow, mul_one] at hg1
    linarith
  rw [abs_le]
  constructor
  · have := haux (-1) (by norm_num); linarith
  · have := haux 1 (by norm_num); linarith

private lemma contact_taylor_bound_aux (i j : Fin 4) (P N : Vec3) (c d : Fin 9 → ℝ)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q : Fin 4,
      dot (line3 (omegaBlock c q) (omegaBlock d q) t) (line3 (omegaBlock c q) (omegaBlock d q) t) ≤ 1) :
    |-dot ((localE (fun a => c a + d a) j).mulVec N) ((localE (fun a => c a + d a) i).mulVec P) -
      (-dot ((localE c j).mulVec N) ((localE c i).mulVec P)) -
      (dot (omegaBlock d i) (-((leftJac (omegaBlock c i))ᵀ.mulVec (cross ((localE c i).mulVec P) ((localE c j).mulVec N)))) +
       dot (omegaBlock d j) (-((leftJac (omegaBlock c j))ᵀ.mulVec (cross ((localE c j).mulVec N) ((localE c i).mulVec P)))))| ≤
      (1 / 2 : ℝ) * vnorm N * vnorm P *
        (vnorm (omegaBlock d i) + vnorm (omegaBlock d j)) ^ 2 := by
  have hline : ∀ (q : Fin 4) (t : ℝ),
      omegaBlock (fun a => c a + t * d a) q = line3 (omegaBlock c q) (omegaBlock d q) t := by
    intro q t; fin_cases q <;> (funext k; fin_cases k <;> simp [omegaBlock, line3])
  set xP : ℝ → Vec3 := fun t => (rodMat (line3 (omegaBlock c i) (omegaBlock d i) t)).mulVec P
  set xN : ℝ → Vec3 := fun t => (rodMat (line3 (omegaBlock c j) (omegaBlock d j) t)).mulVec N
  set uP : ℝ → Vec3 := fun t => (leftJac (line3 (omegaBlock c i) (omegaBlock d i) t)).mulVec (omegaBlock d i)
  set uN : ℝ → Vec3 := fun t => (leftJac (line3 (omegaBlock c j) (omegaBlock d j) t)).mulVec (omegaBlock d j)
  set aP : ℝ → Vec3 := fun t => leftJacDeriv (line3 (omegaBlock c i) (omegaBlock d i) t) (omegaBlock d i)
  set aN : ℝ → Vec3 := fun t => leftJacDeriv (line3 (omegaBlock c j) (omegaBlock d j) t) (omegaBlock d j)
  set xP' : ℝ → Vec3 := fun t => (hat (uP t)).mulVec (xP t)
  set xN' : ℝ → Vec3 := fun t => (hat (uN t)).mulVec (xN t)
  set xP'' : ℝ → Vec3 := fun t => (hat (aP t)).mulVec (xP t) + (hat (uP t)).mulVec (xP' t)
  set xN'' : ℝ → Vec3 := fun t => (hat (aN t)).mulVec (xN t) + (hat (uN t)).mulVec (xN' t)
  have hdP : ∀ t k, HasDerivAt (fun u => xP u k) (xP' t k) t := fun t k => hasDerivAt_rodMat_mulVec _ _ _ t k
  have hdN : ∀ t k, HasDerivAt (fun u => xN u k) (xN' t k) t := fun t k => hasDerivAt_rodMat_mulVec _ _ _ t k
  have hdP2 : ∀ t k, HasDerivAt (fun u => xP' u k) (xP'' t k) t := fun t k => hasDerivAt_rodMat_mulVec_d2 _ _ _ t k
  have hdN2 : ∀ t k, HasDerivAt (fun u => xN' u k) (xN'' t k) t := fun t k => hasDerivAt_rodMat_mulVec_d2 _ _ _ t k
  set f : ℝ → ℝ := fun t => -dot (xN t) (xP t)
  set f' : ℝ → ℝ := fun t => -(dot (xN' t) (xP t) + dot (xN t) (xP' t))
  set f'' : ℝ → ℝ := fun t => -(dot (xN'' t) (xP t) + 2 * dot (xN' t) (xP' t) + dot (xN t) (xP'' t))
  have hf' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t _
    have h0 := (hdN t 0).fun_mul (hdP t 0)
    have h1 := (hdN t 1).fun_mul (hdP t 1)
    have h2 := (hdN t 2).fun_mul (hdP t 2)
    refine (((h0.fun_add h1).fun_add h2).fun_neg).congr_deriv ?_
    simp [f', dot]; ring
  have hf'' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t := by
    intro t _
    have hA := (((hdN2 t 0).fun_mul (hdP t 0)).fun_add ((hdN2 t 1).fun_mul (hdP t 1))).fun_add ((hdN2 t 2).fun_mul (hdP t 2))
    have hB := (((hdN t 0).fun_mul (hdP2 t 0)).fun_add ((hdN t 1).fun_mul (hdP2 t 1))).fun_add ((hdN t 2).fun_mul (hdP2 t 2))
    refine ((hA.fun_add hB).fun_neg).congr_deriv ?_
    simp [f'', dot]; ring
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |f'' t| ≤ vnorm N * vnorm P * (vnorm (omegaBlock d i) + vnorm (omegaBlock d j)) ^ 2 := by
    intro t ht
    have hnP : vnorm (xP t) = vnorm P := vnorm_orth_mulVec (rodMat_so3 _).1 P
    have hnN : vnorm (xN t) = vnorm N := vnorm_orth_mulVec (rodMat_so3 _).1 N
    have hnP' : vnorm (xP' t) ≤ vnorm (omegaBlock d i) * vnorm P := by
      calc vnorm (xP' t) ≤ vnorm (uP t) * vnorm (xP t) := vnorm_hat_mulVec_le _ _
        _ = vnorm (uP t) * vnorm P := by rw [hnP]
        _ ≤ vnorm (omegaBlock d i) * vnorm P :=
            mul_le_mul_of_nonneg_right (vnorm_leftJac_mulVec_le _ _) (vnorm_nonneg P)
    have hnN' : vnorm (xN' t) ≤ vnorm (omegaBlock d j) * vnorm N := by
      calc vnorm (xN' t) ≤ vnorm (uN t) * vnorm (xN t) := vnorm_hat_mulVec_le _ _
        _ = vnorm (uN t) * vnorm N := by rw [hnN]
        _ ≤ vnorm (omegaBlock d j) * vnorm N :=
            mul_le_mul_of_nonneg_right (vnorm_leftJac_mulVec_le _ _) (vnorm_nonneg N)
    have hnP'' : vnorm (xP'' t) ≤ vnorm (omegaBlock d i) ^ 2 * vnorm P := by
      calc vnorm (xP'' t) ≤ vnorm (omegaBlock d i) ^ 2 * vnorm (xP t) := vnorm_rodMat_d2_le (hb t ht i)
        _ = vnorm (omegaBlock d i) ^ 2 * vnorm P := by rw [hnP]
    have hnN'' : vnorm (xN'' t) ≤ vnorm (omegaBlock d j) ^ 2 * vnorm N := by
      calc vnorm (xN'' t) ≤ vnorm (omegaBlock d j) ^ 2 * vnorm (xN t) := vnorm_rodMat_d2_le (hb t ht j)
        _ = vnorm (omegaBlock d j) ^ 2 * vnorm N := by rw [hnN]
    have hb1 : |dot (xN'' t) (xP t)| ≤ vnorm (omegaBlock d j) ^ 2 * vnorm N * vnorm P := by
      calc |dot (xN'' t) (xP t)| ≤ vnorm (xN'' t) * vnorm (xP t) := abs_dot_le_vnorm _ _
        _ = vnorm (xN'' t) * vnorm P := by rw [hnP]
        _ ≤ vnorm (omegaBlock d j) ^ 2 * vnorm N * vnorm P := mul_le_mul_of_nonneg_right hnN'' (vnorm_nonneg P)
    have hb2 : |dot (xN' t) (xP' t)| ≤ vnorm (omegaBlock d j) * vnorm N * (vnorm (omegaBlock d i) * vnorm P) := by
      calc |dot (xN' t) (xP' t)| ≤ vnorm (xN' t) * vnorm (xP' t) := abs_dot_le_vnorm _ _
        _ ≤ vnorm (omegaBlock d j) * vnorm N * (vnorm (omegaBlock d i) * vnorm P) :=
            mul_le_mul hnN' hnP' (vnorm_nonneg _) (mul_nonneg (vnorm_nonneg _) (vnorm_nonneg _))
    have hb3 : |dot (xN t) (xP'' t)| ≤ vnorm N * (vnorm (omegaBlock d i) ^ 2 * vnorm P) := by
      calc |dot (xN t) (xP'' t)| ≤ vnorm (xN t) * vnorm (xP'' t) := abs_dot_le_vnorm _ _
        _ = vnorm N * vnorm (xP'' t) := by rw [hnN]
        _ ≤ vnorm N * (vnorm (omegaBlock d i) ^ 2 * vnorm P) := mul_le_mul_of_nonneg_left hnP'' (vnorm_nonneg N)
    calc |f'' t| = |dot (xN'' t) (xP t) + 2 * dot (xN' t) (xP' t) + dot (xN t) (xP'' t)| := by
          simp only [f'']; rw [abs_neg]
      _ ≤ |dot (xN'' t) (xP t) + 2 * dot (xN' t) (xP' t)| + |dot (xN t) (xP'' t)| := abs_add_le _ _
      _ ≤ |dot (xN'' t) (xP t)| + |2 * dot (xN' t) (xP' t)| + |dot (xN t) (xP'' t)| := by
          linarith [abs_add_le (dot (xN'' t) (xP t)) (2 * dot (xN' t) (xP' t))]
      _ = |dot (xN'' t) (xP t)| + 2 * |dot (xN' t) (xP' t)| + |dot (xN t) (xP'' t)| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ vnorm N * vnorm P * (vnorm (omegaBlock d i) + vnorm (omegaBlock d j)) ^ 2 := by nlinarith
  have htay := taylor2_bound_unit hf' hf'' hM
  have hf1 : f 1 = -dot ((localE (fun a => c a + d a) j).mulVec N) ((localE (fun a => c a + d a) i).mulVec P) := by
    have h1i : line3 (omegaBlock c i) (omegaBlock d i) 1 = omegaBlock (fun a => c a + d a) i := by
      have := (hline i 1).symm; simp only [one_mul] at this; exact this
    have h1j : line3 (omegaBlock c j) (omegaBlock d j) 1 = omegaBlock (fun a => c a + d a) j := by
      have := (hline j 1).symm; simp only [one_mul] at this; exact this
    simp only [f, xN, xP, localE, h1i, h1j]
  have hf0 : f 0 = -dot ((localE c j).mulVec N) ((localE c i).mulVec P) := by
    simp [f, xN, xP, localE, line3]
  have htr : ∀ (M : M3) (u v : Vec3), dot (M.mulVec u) v = dot u (Mᵀ.mulVec v) := by
    intro M u v; simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hbox : ∀ (u a b : Vec3), dot (cross u a) b = dot u (cross a b) := by
    intro u a b; simp [dot, cross]; ring
  have hf'0 : f' 0 =
      dot (omegaBlock d i) (-((leftJac (omegaBlock c i))ᵀ.mulVec (cross ((localE c i).mulVec P) ((localE c j).mulVec N)))) +
      dot (omegaBlock d j) (-((leftJac (omegaBlock c j))ᵀ.mulVec (cross ((localE c j).mulVec N) ((localE c i).mulVec P)))) := by
    have h1 : dot (xN 0) (xP' 0) =
        dot (omegaBlock d i) ((leftJac (omegaBlock c i))ᵀ.mulVec (cross (xP 0) (xN 0))) := by
      have hcomm : dot (xN 0) (xP' 0) = dot (xP' 0) (xN 0) := by simp [dot]; ring
      rw [hcomm]
      change dot ((hat ((leftJac (line3 (omegaBlock c i) (omegaBlock d i) 0)).mulVec (omegaBlock d i))).mulVec (xP 0)) (xN 0) = _
      simp only [line3, zero_smul, add_zero, hat_mulVec]
      rw [hbox, htr]
    have h2 : dot (xN' 0) (xP 0) =
        dot (omegaBlock d j) ((leftJac (omegaBlock c j))ᵀ.mulVec (cross (xN 0) (xP 0))) := by
      change dot ((hat ((leftJac (line3 (omegaBlock c j) (omegaBlock d j) 0)).mulVec (omegaBlock d j))).mulVec (xN 0)) (xP 0) = _
      simp only [line3, zero_smul, add_zero, hat_mulVec]
      rw [hbox, htr]
    have hxP0 : xP 0 = (localE c i).mulVec P := by simp [xP, localE, line3]
    have hxN0 : xN 0 = (localE c j).mulVec N := by simp [xN, localE, line3]
    change -(dot (xN' 0) (xP 0) + dot (xN 0) (xP' 0)) = _
    rw [h1, h2, hxP0, hxN0]
    simp [dot]; ring
  rw [hf1, hf0, hf'0] at htay
  linarith

/-- **Exact second-order Taylor bound for `n4LocalModel.h m` (constant `1/2`):**
    if `‖c_q + t • d_q‖₂² ≤ 1` on `t ∈ [0, 1]` for all `q`, then
    `|h_m(c + d) − h_m(c) − ∑_a grad_m(c)_a d_a| ≤ (1/2) ‖N_m‖ ‖P_m‖ (‖d_i‖ + ‖d_j‖)²`. -/
theorem contact_taylor_bound (m : Fin 24) (c d : Fin 9 → ℝ)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q : Fin 4,
      dot (line3 (omegaBlock c q) (omegaBlock d q) t) (line3 (omegaBlock c q) (omegaBlock d q) t) ≤ 1) :
    |n4LocalModel.h m (fun a => c a + d a) - n4LocalModel.h m c -
        ∑ a : Fin 9, contactGrad m c a * d a| ≤
      (1 / 2 : ℝ) * vnorm (contactN m) * vnorm (contactP m) *
        (vnorm (omegaBlock d (contactSpecs m).i) + vnorm (omegaBlock d (contactSpecs m).j)) ^ 2 := by
  have hblock_sum : ∀ (q : Fin 4) (g : Vec3),
      (∑ a : Fin 9, (if q = ⟨a.val / 3 + 1, by omega⟩ then g ⟨a.val % 3, by omega⟩ else 0) * d a) =
      dot (omegaBlock d q) g := by
    intro q g
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    fin_cases q <;> simp [omegaBlock, dot] <;> ring
  have hgrad_eq : (∑ a : Fin 9, contactGrad m c a * d a) =
      dot (omegaBlock d (contactSpecs m).i)
        (-((leftJac (omegaBlock c (contactSpecs m).i))ᵀ.mulVec
          (cross ((localE c (contactSpecs m).i).mulVec (contactP m))
                 ((localE c (contactSpecs m).j).mulVec (contactN m))))) +
      dot (omegaBlock d (contactSpecs m).j)
        (-((leftJac (omegaBlock c (contactSpecs m).j))ᵀ.mulVec
          (cross ((localE c (contactSpecs m).j).mulVec (contactN m))
                 ((localE c (contactSpecs m).i).mulVec (contactP m))))) := by
    simp only [contactGrad, add_mul, Finset.sum_add_distrib]
    rw [hblock_sum (contactSpecs m).i _, hblock_sum (contactSpecs m).j _]
  rw [hgrad_eq]
  exact contact_taylor_bound_aux (contactSpecs m).i (contactSpecs m).j (contactP m) (contactN m) c d hb

end FourSqExact
