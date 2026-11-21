/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The main theorem, bundled.
-/
module

public import NGonN3.Special
public meta import NGonN3.Special

@[expose] public section

namespace NGonN3

open Real

/-- **Optimal packings of three congruent regular spherical `n`-gons** (`n ≥ 3`).

1. (Bound) Every packing of circumradius `R ∈ (0, π/2)` has `R ≤ R*(n)`, where
   `tan R* = √(1 - 2 cos(2π⌊n/2⌋/n)) / cos(π/n)`.
2. (Attainment) A packing of circumradius `R*(n)` exists (the lune packing).
3. (Even `n`) Every optimal packing is congruent to the lune packing `A`.
4. (Odd `n`) Every optimal packing is congruent to `A` or to `B`, and `A`, `B` are not
   congruent. -/
theorem n3_ngon_packing_theorem {n : ℕ} (hn : 3 ≤ n) :
    tan (Rstar n) = √(1 - 2 * cos (2 * π * (n / 2 : ℕ) / n)) / cos (π / n) ∧
    (∀ R : ℝ, 0 < R → R < π / 2 → ThreeNGonPacking n R → R ≤ Rstar n) ∧
    Nonempty (ThreeNGonPacking n (Rstar n)) ∧
    (Even n → ∀ pk : ThreeNGonPacking n (Rstar n), pk.Congruent (modelA hn)) ∧
    (Odd n → (∀ pk : ThreeNGonPacking n (Rstar n),
        pk.Congruent (modelA hn) ∨ pk.Congruent (modelB hn)) ∧
      ¬ (modelA hn).Congruent (modelB hn)) :=
  ⟨tan_Rstar n, fun _ h0 h1 pk => n3_circumradius_le hn h0 h1 pk, n3_packing_exists hn,
    fun he pk => n3_even_unique hn he pk,
    fun ho => ⟨n3_classes hn, n3_odd_A_not_congr_B hn ho⟩⟩

end NGonN3
