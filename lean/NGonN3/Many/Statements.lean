/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Packings of `N = 2, 4, 5, 6` congruent regular spherical `n`-gons: the statements compared by
Palomar's Comparator (`ChallengeNGon.lean`, `comparator_ngon.json`).

* `N = 2`, every `n ≥ 3`: at circumradius `π/2` the `n`-gon is the open hemisphere; two packed
  `n`-gons have antipodal centers; a packing exists.
* `N = 4`, every `n`: `R ≤ arctan(√2 / cos(π/n))`; for `3 ∣ n` equality is attained (tetrahedron)
  and the optimal packing is unique up to congruence; the optimal centers always form a regular
  tetrahedron.
* `N = 5, 6`, every `n`: `R ≤ arctan(1 / cos(π/n))`; for `4 ∣ n` equality is attained (cube, or
  five faces of it), and for `N = 6` the optimal packing is unique; the optimal six centers are
  `±` an orthonormal frame.

The theorems are proved in `NGonN3.Many.*` under these names; this module collects them.
-/
module

public import NGonN3.Many.N2
public meta import NGonN3.Many.N2
public import NGonN3.Many.Unique
public meta import NGonN3.Many.Unique

@[expose] public section
