/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Verified interval enclosures for cos / sin / arccos on rationals, from Mathlib's Taylor bounds
  `Real.cos_bound`, `Real.sin_bound` (valid for |x| ≤ 1). All bounds are rational expressions,
  so a box-replay checker can evaluate them exactly (or by `decide` on ℚ).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public meta import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public meta import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Real.Pi.Bounds
public meta import Mathlib.Analysis.Real.Pi.Bounds


@[expose] public section

namespace SphereTriangles.IntervalTrig

/-- Rational lower/upper bounds for cos and sin, valid for `|q| ≤ 1`. -/
def cosLo (q : ℚ) : ℚ := 1 - q ^ 2 / 2 - q ^ 4 * (5 / 96)
def cosHi (q : ℚ) : ℚ := 1 - q ^ 2 / 2 + q ^ 4 * (5 / 96)
def sinLo (q : ℚ) : ℚ := q - q ^ 3 / 6 - q ^ 4 * (5 / 96)
def sinHi (q : ℚ) : ℚ := q - q ^ 3 / 6 + q ^ 4 * (5 / 96)

theorem cos_mem (q : ℚ) (hq : |q| ≤ 1) :
    (cosLo q : ℝ) ≤ Real.cos q ∧ Real.cos q ≤ (cosHi q : ℝ) := by
  have hq' : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
  have h := Real.cos_bound hq'
  have e : |(q : ℝ)| ^ 4 = (q : ℝ) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  rw [e] at h
  constructor <;> simp only [cosLo, cosHi] <;> push_cast <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]

theorem sin_mem (q : ℚ) (hq : |q| ≤ 1) :
    (sinLo q : ℝ) ≤ Real.sin q ∧ Real.sin q ≤ (sinHi q : ℝ) := by
  have hq' : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
  have h := Real.sin_bound hq'
  -- Mathlib's bound is `|sin x - (x - x³/6)| ≤ |x|⁵/100`. For `|x| ≤ 1` this is at most
  -- `|x|⁴ · 5/96`, which is the rational enclosure used by `sinLo`/`sinHi`.
  have h4 : |(q : ℝ)| ^ 4 = (q : ℝ) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  have hloose : |(q : ℝ)| ^ 5 / 100 ≤ (q : ℝ) ^ 4 * (5 / 96) := by
    rw [show |(q : ℝ)| ^ 5 = |(q : ℝ)| ^ 4 * |(q : ℝ)| by ring, h4]
    have hnonneg : (0 : ℝ) ≤ (q : ℝ) ^ 4 := by positivity
    have hcoeff : |(q : ℝ)| / 100 ≤ 5 / 96 := by linarith [hq']
    calc
      (q : ℝ) ^ 4 * |(q : ℝ)| / 100 = (q : ℝ) ^ 4 * (|(q : ℝ)| / 100) := by ring
      _ ≤ (q : ℝ) ^ 4 * (5 / 96) := mul_le_mul_of_nonneg_left hcoeff hnonneg
  have herr : |Real.sin (q : ℝ) - ((q : ℝ) - (q : ℝ) ^ 3 / 6)| ≤ (q : ℝ) ^ 4 * (5 / 96) :=
    h.trans hloose
  constructor <;> simp only [sinLo, sinHi] <;> push_cast <;>
    linarith [(abs_le.mp herr).1, (abs_le.mp herr).2]

/-- Interval cos on `[a, b] ⊆ [0, 1]`: cos is antitone on `[0, π]`. -/
theorem cos_interval {a b : ℚ} {x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hax : (a : ℝ) ≤ x)
    (hxb : x ≤ b) : (cosLo b : ℝ) ≤ Real.cos x ∧ Real.cos x ≤ (cosHi a : ℝ) := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hab : |a| ≤ 1 := abs_le.2 ⟨by linarith, by
    have : (a : ℝ) ≤ 1 := by linarith
    exact_mod_cast this⟩
  have hbb : |b| ≤ 1 := abs_le.2 ⟨by
    have : (-1 : ℝ) ≤ b := by linarith
    exact_mod_cast this, hb⟩
  constructor
  · exact (cos_mem b hbb).1.trans
      (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hxb)
  · exact (Real.cos_le_cos_of_nonneg_of_le_pi ha' (by linarith) hax).trans (cos_mem a hab).2

/-- Interval arccos upper bound: `arccos y ≤ t` for rational `t ∈ [0,1]` when `cosHi t ≤ y`. -/
theorem arccos_le {t : ℚ} {y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy1 : y ≤ 1)
    (hy : (cosHi t : ℝ) ≤ y) : Real.arccos y ≤ t := by
  have ht0' : (0 : ℝ) ≤ t := by exact_mod_cast ht0
  have ht1' : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hc := (cos_mem t (abs_le.2 ⟨by linarith, ht1⟩)).2
  have hct : Real.cos (t : ℝ) ≤ y := hc.trans hy
  calc Real.arccos y ≤ Real.arccos (Real.cos t) :=
        Real.strictAntiOn_arccos.antitoneOn ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
          ⟨by linarith [Real.neg_one_le_cos (t : ℝ)], hy1⟩ hct
    _ = t := Real.arccos_cos ht0' (by linarith)

/-- Lower bound: `t ≤ arccos y` when `y ≤ cosLo t`, for rational `t ∈ [0,1]`. -/
theorem le_arccos {t : ℚ} {y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy0 : -1 ≤ y)
    (hy : y ≤ (cosLo t : ℝ)) : (t : ℝ) ≤ Real.arccos y := by
  have ht0' : (0 : ℝ) ≤ t := by exact_mod_cast ht0
  have ht1' : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hc := (cos_mem t (abs_le.2 ⟨by linarith, ht1⟩)).1
  have hct : y ≤ Real.cos (t : ℝ) := hy.trans hc
  calc (t : ℝ) = Real.arccos (Real.cos t) := (Real.arccos_cos ht0' (by linarith)).symm
    _ ≤ Real.arccos y :=
        Real.strictAntiOn_arccos.antitoneOn ⟨hy0, by linarith [Real.cos_le_one (t : ℝ)]⟩
          ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ hct

end SphereTriangles.IntervalTrig
