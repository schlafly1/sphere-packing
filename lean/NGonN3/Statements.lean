/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Headline statements for three regular spherical `n`-gons, in the form compared by Palomar's
Comparator (`ChallengeNGon.lean`, `comparator_ngon.json`). The optimal circumradius is written
out explicitly, and the classification is stated without the explicit model packings
`modelA`, `modelB`: "any two optimal packings are congruent" (even `n`) and "there are two
non-congruent optimal packings, and every optimal packing is congruent to one of them" (odd `n`).
-/
module

public import NGonN3.Main
public meta import NGonN3.Main

@[expose] public section

namespace NGonN3

open Real

/-- The optimal circumradius `R*(n)`, written out (as in `ChallengeNGon`). -/
local notation "Rstar(" n ")" =>
  Real.arctan (√(1 - 2 * Real.cos (2 * Real.pi * ((n / 2 : ℕ) : ℝ) / (n : ℝ))) /
    Real.cos (Real.pi / (n : ℝ)))

lemma Rstar_explicit (n : ℕ) : Rstar n = Rstar(n) := rfl

/-- **Bound.** Three congruent regular spherical `n`-gons (`n ≥ 3`) of circumradius
`R ∈ (0, π/2)` with pairwise disjoint interiors have `R ≤ R*(n)`. -/
theorem ngon_bound {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (pk : ThreeNGonPacking n R) : R ≤ Rstar(n) :=
  n3_circumradius_le hn hR0 hR1 pk

/-- **Attainment.** A packing of circumradius `R*(n)` exists. -/
theorem ngon_attained {n : ℕ} (hn : 3 ≤ n) : Nonempty (ThreeNGonPacking n Rstar(n)) :=
  n3_packing_exists hn

/-- **Even `n`: uniqueness.** Any two optimal packings are congruent. -/
theorem ngon_even_unique {n : ℕ} (hn : 3 ≤ n) (he : Even n)
    (P Q : ThreeNGonPacking n Rstar(n)) : P.Congruent Q :=
  (n3_even_unique hn he P).trans (n3_even_unique hn he Q).symm

/-- **Odd `n`: exactly two classes.** There are two optimal packings that are not congruent,
and every optimal packing is congruent to one of them. -/
theorem ngon_odd_two_classes {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) :
    ∃ A B : ThreeNGonPacking n Rstar(n), ¬ A.Congruent B ∧
      ∀ P : ThreeNGonPacking n Rstar(n), P.Congruent A ∨ P.Congruent B :=
  ⟨modelA hn, modelB hn, n3_odd_A_not_congr_B hn ho, fun P => n3_classes hn P⟩

/-- **Pentagons.** `R*(5) = arctan 2`. -/
theorem ngon_Rstar_five : Rstar(5) = Real.arctan 2 := Rstar_five

end NGonN3
