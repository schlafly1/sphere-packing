/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqRealfp.Cover
import FourSqRealfp.Numeric

/-! # Four squares: `R_opt(4) < R_T`, modulo the gauge lemma

Every hypothesis of `FourSquares.RealfpFacts` except the paper gauge lemma is discharged here:
`cover` by realfp's campaign (`native_decide`), `two_rT` and `arccos_le` by `interval`. -/

namespace FourSqRealfp

open SphereTriangles SquaresN3 FourSquares

theorem realfpFacts (hgauge : GaugeLemma) : RealfpFacts :=
  ⟨hgauge, atomCover, two_rT_ge, arccos_le⟩

/-- **Four squares, realfp form.** Given the gauge lemma, every packing of four congruent regular
    spherical squares has circumradius `< R_T = 4834344090189339 / 2^52`. -/
theorem circumradius_lt_RT (hgauge : GaugeLemma) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hst : s ^ 2 + t ^ 2 = 1) (Q : Fin 4 → RegSquare) (hQ : IsPacking4 s t Q) :
    circumradius s t < RT :=
  circumradius_lt_RT_realfp (realfpFacts hgauge) hs ht hst Q hQ

/-- With the interval fact `hRT : R_T ≤ R₀ + 1/100`: circumradius `< R₀ + 1/100`. -/
theorem circumradius_lt_R0_add (hgauge : GaugeLemma) (hRT : RT ≤ R0 + 1 / 100) {s t : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1) (Q : Fin 4 → RegSquare)
    (hQ : IsPacking4 s t Q) : circumradius s t < R0 + 1 / 100 :=
  circumradius_lt_R0_add_realfp (realfpFacts hgauge) hRT hs ht hst Q hQ

/-- **Four squares, near-maximal bound.** Given the gauge lemma, every packing of four
    congruent regular spherical squares has circumradius `< R₀ + 1/100`, `R₀ = arctan √(1 + √5)`
    (`hRT` proved by `interval`). -/
theorem circumradius_lt_R0_add' (hgauge : GaugeLemma) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hst : s ^ 2 + t ^ 2 = 1) (Q : Fin 4 → RegSquare) (hQ : IsPacking4 s t Q) :
    circumradius s t < R0 + 1 / 100 :=
  circumradius_lt_R0_add hgauge RT_le_R0_add hs ht hst Q hQ

end FourSqRealfp
