/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSquares.RealfpMain
import RealFPMathlib

/-! # The numerical facts: the two box facts of `FourSquares.RealfpFacts`, and `hRT`

Proved with realfp's `interval` tactic (Interval64 enclosures checked by `decide +kernel`;
standard axioms, no `native_decide`). -/

/-- `1.83207489 ≤ 2 r_T` (`2 r_T = 1.8320748900903958…`). -/
theorem two_rT_ge : (1832074890 / 1000000000 : ℝ) ≤ 2 * FourSquares.rT := by
  unfold FourSquares.rT FourSquares.RT
  interval

/-- `arccos(−1/3) ≤ 1.910633237` (`arccos(−1/3) = 1.9106332362490185…`). -/
theorem arccos_le : Real.arccos (-1 / 3) ≤ (1910633237 / 1000000000 : ℝ) := by
  interval

/-- `hRT`: `R_T ≤ R₀ + 1/100` with `R₀ = arctan √(1 + √5)` (margin about `3.55 × 10⁻¹⁶`,
    so it needs 128-bit endpoints). -/
theorem RT_le_R0_add : FourSquares.RT ≤ FourSquares.R0 + 1 / 100 := by
  unfold FourSquares.RT FourSquares.R0
  interval (precision := 128)
