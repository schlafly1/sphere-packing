/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 9 (item 3): wrap splitting. If y and x₀' both lie in [L, L + p), and
  |y − (x₀' + j p)| ≤ e for some integer j with e < p, then the shift is j ∈ {−1, 0, 1}; so y lies
  in [x₀' − e, x₀' + e] ∪ [x₀' + p − e, x₀' + p + e] ∪ [x₀' − p − e, x₀' − p + e] (clipped to
  the fundamental interval), i.e. at most three QBox pieces per coordinate.
-/
module

public import Mathlib
public meta import Mathlib


@[expose] public section

namespace SphereTriangles.Far

theorem wrap_shift {y x L p e : ℝ} {j : ℤ} (hp : 0 < p) (he : e < p)
    (hy0 : L ≤ y) (hy1 : y < L + p) (hx0 : L ≤ x) (hx1 : x < L + p)
    (h : |y - (x + j * p)| ≤ e) :
    |y - x| ≤ e ∨ |y - (x + p)| ≤ e ∨ |y - (x - p)| ≤ e := by
  rw [abs_le] at h
  have hj1 : (j : ℝ) < 2 := by
    by_contra hc; push_neg at hc; nlinarith
  have hj2 : (-2 : ℝ) < j := by
    by_contra hc; push_neg at hc; nlinarith
  have a : j < 2 := by exact_mod_cast hj1
  have b : -2 < j := by exact_mod_cast hj2
  have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl | rfl
  · right; right; rw [abs_le]; push_cast at h; constructor <;> linarith
  · left; rw [abs_le]; push_cast at h; constructor <;> linarith
  · right; left; rw [abs_le]; push_cast at h; constructor <;> linarith

/-- Rational containment for one coordinate: a reduced value near a reference lands in one of
  three rational intervals when those enclose the three shifted reference windows. -/
theorem wrap_mem {y x L p e : ℝ} {j : ℤ} (hp : 0 < p) (he : e < p)
    (hy0 : L ≤ y) (hy1 : y < L + p) (hx0 : L ≤ x) (hx1 : x < L + p)
    (h : |y - (x + j * p)| ≤ e) (l₀ h₀ l₁ h₁ l₂ h₂ : ℝ)
    (c₀ : l₀ ≤ x - e ∧ x + e ≤ h₀) (c₁ : l₁ ≤ x + p - e ∧ x + p + e ≤ h₁)
    (c₂ : l₂ ≤ x - p - e ∧ x - p + e ≤ h₂) :
    (l₀ ≤ y ∧ y ≤ h₀) ∨ (l₁ ≤ y ∧ y ≤ h₁) ∨ (l₂ ≤ y ∧ y ≤ h₂) := by
  rcases wrap_shift hp he hy0 hy1 hx0 hx1 h with k | k | k <;> rw [abs_le] at k
  · left; constructor <;> linarith [c₀.1, c₀.2]
  · right; left; constructor <;> linarith [c₁.1, c₁.2]
  · right; right; constructor <;> linarith [c₂.1, c₂.2]

end SphereTriangles.Far
