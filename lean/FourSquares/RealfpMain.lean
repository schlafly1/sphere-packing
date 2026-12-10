/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Four squares, part 7: the bound `R_opt(4) < R_T ≤ R₀ + 1/100` from realfp's campaign.

  This replaces the five computer-checked fields of `CertificateFacts` (`root`,
  `root_contains`, `certified`, with the 5040 `N4CERT01` files replayed in Python) by realfp's
  Lean theorem about 59 overlap atoms (`AtomCover`), plus two numerical facts about the box.
  The facts are the fields of `RealfpFacts`:

  * `gauge` (**paper**): the gauge lemma, the same statement as `CertificateFacts.gauge`;
  * `cover` (**realfp, Lean 4.36 + `native_decide`**): `AtomCover`, the verbatim statement of
    realfp's `grid/pilot/foursq/FourSqWidest.lean` (7920c89), proved in realfp from the
    format-4c campaign `w2` by 11 `native_decide` checks of the C leaf checker;
  * `two_rT`, `arccos_le` (**numerical**): `1.83207489 ≤ 2 r_T` (margin `9.0 × 10⁻¹¹`) and
    `arccos(−1/3) ≤ 1.910633237` (margin `7.5 × 10⁻¹⁰`), so that the true domain lies in realfp's
    rational box.  They are proved with realfp's `interval` tactic (`decide +kernel`, standard
    axioms) in `lean-realfp/`.

  `lean-realfp/` (Lean 4.36, with realfp) builds this file again and discharges `cover`,
  `two_rT`, and `arccos_le`, leaving only the gauge lemma (and `hRT` for the `R₀ + 1/100` form).
  Here (Lean 4.35, no realfp, no `native_decide`) they stay hypotheses.
-/
module

public import FourSquares.RealfpAtoms
public meta import FourSquares.RealfpAtoms


@[expose] public section

namespace FourSquares

open SphereTriangles SquaresN3

/-- The gauge lemma (**paper**): every packing at `(s_T, t_T)` can be moved into gauge
    coordinates in the true domain, with `(0, 1)` a closest pair (`CertificateFacts.gauge`). -/
def GaugeLemma : Prop :=
  ∀ Q : Fin 4 → RegSquare, IsPacking4 sT tT Q → ∃ x, trueDomain.Mem x ∧ Admissible sT tT x

/-- The facts behind the realfp form of the four-squares bound. -/
structure RealfpFacts : Prop where
  gauge : GaugeLemma
  cover : AtomCover
  two_rT : (1832074890 / 1000000000 : ℝ) ≤ 2 * rT
  arccos_le : Real.arccos (-1 / 3) ≤ 1910633237 / 1000000000

/-- The true domain lies in realfp's rational box, given the two numerical facts
    (`π` from Mathlib's `Real.pi_lt_d20`). -/
theorem trueDomain_sub_atomBox (h1 : (1832074890 / 1000000000 : ℝ) ≤ 2 * rT)
    (h2 : Real.arccos (-1 / 3) ≤ 1910633237 / 1000000000) {x : Fin 9 → ℝ}
    (hx : trueDomain.Mem x) : InAtomBox x := by
  have hp := Real.pi_lt_d20
  have m0 : 2 * rT ≤ x 0 ∧ x 0 ≤ Real.arccos (-1 / 3) := hx 0
  have m1 : 0 ≤ x 1 ∧ x 1 ≤ Real.pi / 2 := hx 1
  have m2 : 0 ≤ x 2 ∧ x 2 ≤ Real.pi / 2 := hx 2
  have m3 : 2 * rT ≤ x 3 ∧ x 3 ≤ Real.pi := hx 3
  have m4 : 0 ≤ x 4 ∧ x 4 ≤ Real.pi := hx 4
  have m5 : 0 ≤ x 5 ∧ x 5 ≤ Real.pi / 2 := hx 5
  have m6 : 2 * rT ≤ x 6 ∧ x 6 ≤ Real.pi := hx 6
  have m7 : 0 ≤ x 7 ∧ x 7 ≤ 2 * Real.pi := hx 7
  have m8 : 0 ≤ x 8 ∧ x 8 ≤ Real.pi / 2 := hx 8
  norm_num at hp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩⟩ <;> linarith [m0.1, m0.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1,
      m5.2, m6.1, m6.2, m7.1, m7.2, m8.1, m8.2]

/-- **No packing at the test radius**, from the realfp facts. -/
theorem no_packing_at_RT_realfp (H : RealfpFacts) (Q : Fin 4 → RegSquare) :
    ¬ IsPacking4 sT tT Q := by
  intro hQ
  obtain ⟨x, hx, hadm⟩ := H.gauge Q hQ
  exact not_admissible_of_atomCover H.cover (trueDomain_sub_atomBox H.two_rT H.arccos_le hx) hadm

/-- **Upper bound at the test radius (realfp form).** Every packing of four congruent regular
    spherical squares has circumradius `< R_T`. -/
theorem circumradius_lt_RT_realfp (H : RealfpFacts) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hst : s ^ 2 + t ^ 2 = 1) (Q : Fin 4 → RegSquare) (hQ : IsPacking4 s t Q) :
    circumradius s t < RT :=
  circumradius_lt_RT_of (no_packing_at_RT_realfp H) hs ht hst Q hQ

/-- **Near-maximal bound (realfp form)**, with the interval fact `hRT : R_T ≤ R₀ + 1/100`
    (checked outside Lean, margin `≈ 3.55 × 10⁻¹⁶`). -/
theorem circumradius_lt_R0_add_realfp (H : RealfpFacts) (hRT : RT ≤ R0 + 1 / 100) {s t : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1) (Q : Fin 4 → RegSquare)
    (hQ : IsPacking4 s t Q) : circumradius s t < R0 + 1 / 100 :=
  lt_of_lt_of_le (circumradius_lt_RT_realfp H hs ht hst Q hQ) hRT

end FourSquares
