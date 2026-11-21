/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 12 (gap 1): the rational s₀ bound and reference data for `boxCoverMod_of`.
  `sin_d_lower`: on the far d-range [1.3·arcsin √(3/7), 2π/3], sin d ≥ 2/3.
  `pair_data`: box-near poses plus rational approximants of the reference angles give the
  β/σ hypotheses of `boxCoverMod_of`, with errors π(wᵢ+wⱼ)/s₀ + δ.
-/
module

public import SphereTriangles.FarBoxEps
public meta import SphereTriangles.FarBoxEps
public import SphereTriangles.FarPairCover
public meta import SphereTriangles.FarPairCover


@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.Far

lemma arcsin_ge_self {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : y ≤ Real.arcsin y := by
  have := Real.sin_le (Real.arcsin_nonneg.2 h0)
  rwa [Real.sin_arcsin (by linarith) h1] at this

theorem sin_d_lower {d : ℝ} (hd1 : 1.3 * Real.arcsin (Real.sqrt (3 / 7)) ≤ d)
    (hd2 : d ≤ 2 * Real.pi / 3) : (2 / 3 : ℝ) ≤ Real.sin d := by
  have hs : (0.654 : ℝ) ≤ Real.sqrt (3 / 7) := by
    rw [show (0.654 : ℝ) = Real.sqrt (0.654 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs1 : Real.sqrt (3 / 7) ≤ 1 := by
    rw [Real.sqrt_le_one]; norm_num
  have ha := arcsin_ge_self (by linarith) hs1
  have hd : (0.85 : ℝ) ≤ d := by linarith
  have pi3 := Real.pi_gt_three; have pi4 := Real.pi_lt_d2
  have s85 : (2 / 3 : ℝ) ≤ Real.sin 0.85 := by
    have := Real.sin_gt_sub_cube (x := 0.85) (by norm_num)
    norm_num at this ⊢
    linarith
  have mono := Real.strictMonoOn_sin.monotoneOn
  by_cases h : d ≤ Real.pi / 2
  · have := mono ⟨by linarith, by linarith⟩ ⟨by linarith, h⟩ hd
    linarith
  · push_neg at h
    rw [← Real.sin_pi_sub]
    have := mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (show (0.85 : ℝ) ≤ Real.pi - d by linarith)
    linarith

variable {Cfg : Type} {n : ℕ}

theorem pair_data (S S₀ : Poses Cfg n) (c c₀ : Cfg) (i j : Fin n) (wi wj s₀ δb δs qb qs : ℝ)
    (mb ms : ℤ) (hi : BoxNear (S.P c i) (S₀.P c₀ i) wi) (hj : BoxNear (S.P c j) (S₀.P c₀ j) wj)
    (hs0 : 0 < s₀) (hs : s₀ ≤ Real.sin (S.ang c i j).2.1)
    (hqb : |-(S₀.ang c₀ i j).1 - (qb + mb * (2 * Real.pi / 3))| ≤ δb)
    (hqs : |(S₀.ang c₀ i j).2.2 - (qs + ms * (2 * Real.pi / 3))| ≤ δs) :
    (∃ m : ℤ, |-(S.ang c i j).1 - (qb + m * (2 * Real.pi / 3))| ≤
      Real.pi * (wi + wj) / s₀ + δb) ∧
    ∃ m : ℤ, |(S.ang c i j).2.2 - (qs + m * (2 * Real.pi / 3))| ≤
      Real.pi * (wi + wj) / s₀ + δs := by
  obtain ⟨k, hk⟩ := beta_mod S S₀ c c₀ i j wi wj s₀ hi hj hs0 hs
  obtain ⟨l, hl⟩ := sigma_mod S S₀ c c₀ i j wi wj s₀ hi hj hs0 hs
  refine ⟨⟨k + mb, ?_⟩, ⟨l + ms, ?_⟩⟩
  · rw [abs_le] at hk hqb ⊢; push_cast; constructor <;> nlinarith [hk.1, hk.2, hqb.1, hqb.2]
  · rw [abs_le] at hl hqs ⊢; push_cast; constructor <;> nlinarith [hl.1, hl.2, hqs.1, hqs.2]

end SphereTriangles.Far.G1
