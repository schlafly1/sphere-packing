/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  High-precision interval sin/cos: K argument halvings, then K double-angle steps, with outward
  dyadic rounding (2^-P) after each step to keep denominators bounded.
  `csK_mem : |q| ≤ 2^K → sin q ∈ (csK K q).1 ∧ cos q ∈ (csK K q).2`.
-/
module

public import SphereTriangles.IntervalArith
public meta import SphereTriangles.IntervalArith


@[expose] public section

namespace SphereTriangles.IV
open IntervalTrig

/-- Precision of outward rounding. -/
def P : ℕ := 80

/-- Outward rounding of an interval to multiples of 2^-P. -/
def rnd (a : I) : I :=
  ⟨(⌊a.lo * 2 ^ P⌋ : ℚ) / 2 ^ P, (⌈a.hi * 2 ^ P⌉ : ℚ) / 2 ^ P⟩

lemma mem_rnd {x : ℝ} {a : I} (h : mem x a) : mem x (rnd a) := by
  have h1 : ((⌊a.lo * 2 ^ P⌋ : ℚ) / 2 ^ P) ≤ a.lo := by
    rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _
  have h2 : a.hi ≤ ((⌈a.hi * 2 ^ P⌉ : ℚ) / 2 ^ P) := by
    rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _
  have h1' : (((⌊a.lo * 2 ^ P⌋ : ℚ) / 2 ^ P : ℚ) : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast h1
  have h2' : (a.hi : ℝ) ≤ (((⌈a.hi * 2 ^ P⌉ : ℚ) / 2 ^ P : ℚ) : ℝ) := by exact_mod_cast h2
  exact ⟨h1'.trans h.1, h.2.trans h2'⟩

/-- (sin, cos) enclosures after `k` halvings. -/
def csK : ℕ → ℚ → I × I
  | 0, q => (sin1 q, cos1 q)
  | k + 1, q =>
    let sc := csK k (q / 2)
    (rnd (mul (const 2) (mul sc.1 sc.2)), rnd (dbl sc.2))

theorem csK_mem : ∀ (k : ℕ) (q : ℚ), |q| ≤ 2 ^ k →
    mem (Real.sin q) (csK k q).1 ∧ mem (Real.cos q) (csK k q).2
  | 0, q, hq => by
    simp only [pow_zero] at hq
    exact ⟨sin_mem q hq, cos_mem q hq⟩
  | k + 1, q, hq => by
    have hq2 : |q / 2| ≤ 2 ^ k := by
      rw [abs_div]; norm_num; rw [pow_succ] at hq; linarith
    obtain ⟨hs, hc⟩ := csK_mem k (q / 2) hq2
    have e : (q : ℝ) = 2 * ((q / 2 : ℚ) : ℝ) := by push_cast; ring
    refine ⟨?_, ?_⟩
    · show mem _ (rnd _)
      apply mem_rnd
      rw [e, Real.sin_two_mul, mul_assoc]
      exact mem_mul (mem_const 2) (mem_mul hs hc)
    · show mem _ (rnd _)
      apply mem_rnd
      rw [e]; exact mem_dbl hc

end SphereTriangles.IV
