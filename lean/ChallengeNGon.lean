/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public meta import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Real.Sqrt
public meta import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Equiv.Basic
public meta import Mathlib.Logic.Equiv.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public meta import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Packing three congruent regular spherical `n`-gons

A regular spherical `n`-gon of circumradius `R` is given by an orthonormal, positively oriented
frame `(a, b, c)`: its center is `c` and its vertices are
`v_k = cos R · c + sin R · (cos(2πk/n) · a + sin(2πk/n) · b)`, `k ∈ ℤ` (indices mod `n`). Its
open interior is the set of unit vectors strictly on the inner side of every edge plane
`span(v_k, v_{k+1})`. Three such `n`-gons pack when their open interiors are pairwise disjoint.
Two packings are congruent when a rotation in `SO(3)` maps one onto the other, after
relabeling the three `n`-gons and cyclically relabeling the vertices of each.

The optimal circumradius is `R*(n) = arctan(√(1 - 2 cos(2π⌊n/2⌋/n)) / cos(π/n))`. For even `n`
the optimal packing is unique up to congruence; for odd `n` there are exactly two classes.
The bound is stated for `0 < R < π/2`. For `n = 5`, `R*(5) = arctan 2`.

The second part treats `N = 2, 4, 5, 6` congruent regular `n`-gons (`NGonPacking`). For `N = 2`
the optimum is the hemisphere (`R = π/2`) with antipodal centers. For `N = 4` the bound is
`R ≤ arctan(√2 / cos(π/n))`; it is attained, uniquely up to congruence, when `3 ∣ n` (faces of the
regular tetrahedron). For `N = 5, 6` the bound is `R ≤ arctan(1 / cos(π/n))`; it is attained when
`4 ∣ n` (faces of the cube), uniquely for `N = 6`.
-/

@[expose] public section

namespace NGonN3

/-- A point of Euclidean 3-space. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Standard Euclidean dot product on ℝ³. -/
def dot (u v : Vec3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard cross product `u × v`. -/
def cross (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Scalar triple product `det(u, v, w) = ⟨u × v, w⟩`. -/
def det3 (u v w : Vec3) : ℝ := dot (cross u v) w

/-- The unit sphere `S² ⊂ ℝ³`. -/
def UnitSphere : Set Vec3 := {x | dot x x = 1}

/-- The vector `x a + y b + z c`. -/
def comb (x y z : ℝ) (a b c : Vec3) : Vec3 := fun i => x * a i + y * b i + z * c i

/-- An orthonormal, positively oriented frame `(a, b, c)` of ℝ³. -/
structure Frame where
  a : Vec3
  b : Vec3
  c : Vec3
  aa : dot a a = 1
  bb : dot b b = 1
  cc : dot c c = 1
  ab : dot a b = 0
  bc : dot b c = 0
  ac : dot a c = 0
  pos : det3 a b c = 1

noncomputable section

open Real

/-- The rotation `x ↦ x₀ a + x₁ b + x₂ c` given by the frame `G = (a, b, c)`. -/
def Frame.act (G : Frame) (x : Vec3) : Vec3 := comb (x 0) (x 1) (x 2) G.a G.b G.c

/-- The angle `θ_k = 2πk/n` of vertex `k`. -/
def theta (n : ℕ) (k : ℤ) : ℝ := 2 * π * k / n

/-- The vertex `k` of the standard regular `n`-gon (center the north pole `e_z`). -/
def stdVertex (n : ℕ) (R : ℝ) (k : ℤ) : Vec3 :=
  ![sin R * cos (theta n k), sin R * sin (theta n k), cos R]

/-- A regular spherical `n`-gon of circumradius `R`, given by its frame `(a, b, c)`. -/
structure RegularNGon (n : ℕ) (R : ℝ) where
  frame : Frame

/-- The center `c`. -/
def RegularNGon.center {n : ℕ} {R : ℝ} (P : RegularNGon n R) : Vec3 := P.frame.c

/-- The vertex `v_k = cos R · c + sin R · (cos θ_k · a + sin θ_k · b)`. -/
def RegularNGon.vertex {n : ℕ} {R : ℝ} (P : RegularNGon n R) (k : ℤ) : Vec3 :=
  P.frame.act (stdVertex n R k)

/-- The raw inward normal `N_k = v_k × v_{k+1}` of edge `k`. -/
def RegularNGon.normal {n : ℕ} {R : ℝ} (P : RegularNGon n R) (k : ℤ) : Vec3 :=
  cross (P.vertex k) (P.vertex (k + 1))

/-- The open spherical `n`-gon (its interior on `S²`). -/
def RegularNGon.openInterior {n : ℕ} {R : ℝ} (P : RegularNGon n R) : Set Vec3 :=
  {x | x ∈ UnitSphere ∧ ∀ k, 0 < dot (P.normal k) x}

/-- Two `n`-gons have disjoint interiors. -/
def DisjointInteriors {n : ℕ} {R : ℝ} (P Q : RegularNGon n R) : Prop :=
  Disjoint P.openInterior Q.openInterior

/-- A packing of three congruent regular spherical `n`-gons of circumradius `R`: their open
interiors are pairwise disjoint. -/
structure ThreeNGonPacking (n : ℕ) (R : ℝ) where
  poly : Fin 3 → RegularNGon n R
  disjoint : ∀ i j, i ≠ j → DisjointInteriors (poly i) (poly j)

/-- `Q` is the image of `P` under the rotation `G`, after relabeling the `n`-gons by `σ` and
cyclically relabeling the vertices of `n`-gon `i` by `s i`. -/
def ThreeNGonPacking.IsImage {n : ℕ} {R : ℝ} (Q P : ThreeNGonPacking n R) (G : Frame)
    (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ) : Prop :=
  ∀ i k, (Q.poly i).vertex (k + s i) = G.act ((P.poly (σ i)).vertex k)

/-- `Q` is congruent to `P`: the image of `P` under a rotation in `SO(3)`, up to relabeling the
three `n`-gons and cyclically relabeling vertices. -/
def ThreeNGonPacking.Congruent {n : ℕ} {R : ℝ} (Q P : ThreeNGonPacking n R) : Prop :=
  ∃ (G : Frame) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ), Q.IsImage P G σ s

/-- The optimal circumradius `R*(n) = arctan(√(1 - 2 cos(2π⌊n/2⌋/n)) / cos(π/n))`, written out
(`⌊n/2⌋` is natural-number division). -/
local notation "Rstar(" n ")" =>
  Real.arctan (√(1 - 2 * Real.cos (2 * Real.pi * ((n / 2 : ℕ) : ℝ) / (n : ℝ))) /
    Real.cos (Real.pi / (n : ℝ)))

/-- **Bound.** Three congruent regular spherical `n`-gons (`n ≥ 3`) of circumradius
`R ∈ (0, π/2)` with pairwise disjoint interiors have `R ≤ R*(n)`. -/
theorem ngon_bound {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (pk : ThreeNGonPacking n R) : R ≤ Rstar(n) := by sorry

/-- **Attainment.** A packing of circumradius `R*(n)` exists. -/
theorem ngon_attained {n : ℕ} (hn : 3 ≤ n) : Nonempty (ThreeNGonPacking n Rstar(n)) := by
  sorry

/-- **Even `n`: uniqueness.** Any two optimal packings are congruent. -/
theorem ngon_even_unique {n : ℕ} (hn : 3 ≤ n) (he : Even n)
    (P Q : ThreeNGonPacking n Rstar(n)) : P.Congruent Q := by sorry

/-- **Odd `n`: exactly two classes.** There are two optimal packings that are not congruent,
and every optimal packing is congruent to one of them. -/
theorem ngon_odd_two_classes {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) :
    ∃ A B : ThreeNGonPacking n Rstar(n), ¬ A.Congruent B ∧
      ∀ P : ThreeNGonPacking n Rstar(n), P.Congruent A ∨ P.Congruent B := by sorry

/-- **Pentagons.** `R*(5) = arctan 2`. -/
theorem ngon_Rstar_five : Rstar(5) = Real.arctan 2 := by sorry

/-! ### Packings of `N = 2, 4, 5, 6` congruent regular `n`-gons -/

/-- A packing of `N` congruent regular spherical `n`-gons of circumradius `R`: their open
interiors are pairwise disjoint. -/
structure NGonPacking (n N : ℕ) (R : ℝ) where
  poly : Fin N → RegularNGon n R
  disjoint : ∀ i j, i ≠ j → DisjointInteriors (poly i) (poly j)

/-- `Q` is the image of `P` under the rotation `G`, after relabeling the `n`-gons by `σ` and
cyclically relabeling the vertices of `n`-gon `i` by `s i`. -/
def NGonPacking.IsImage {n : ℕ} {R : ℝ} {N : ℕ} (Q P : NGonPacking n N R) (G : Frame)
    (σ : Equiv.Perm (Fin N)) (s : Fin N → ℤ) : Prop :=
  ∀ i k, (Q.poly i).vertex (k + s i) = G.act ((P.poly (σ i)).vertex k)

/-- `Q` is congruent to `P`: the image of `P` under a rotation in `SO(3)`, up to relabeling the
`n`-gons and cyclically relabeling vertices. -/
def NGonPacking.Congruent {n : ℕ} {R : ℝ} {N : ℕ} (Q P : NGonPacking n N R) : Prop :=
  ∃ (G : Frame) (σ : Equiv.Perm (Fin N)) (s : Fin N → ℤ), Q.IsImage P G σ s

/-- **Two `n`-gons: hemisphere.** At circumradius `π/2` the open `n`-gon is the open hemisphere
about its center. -/
theorem two_ngon_hemisphere {n : ℕ} (hn : 3 ≤ n) (P : RegularNGon n (π / 2)) :
    P.openInterior = {x | x ∈ UnitSphere ∧ 0 < dot P.center x} := by sorry

/-- **Two `n`-gons: antipodal.** Two `n`-gons of circumradius `π/2` with disjoint interiors have
antipodal centers. -/
theorem two_ngon_antipodal {n : ℕ} (hn : 3 ≤ n) {P Q : RegularNGon n (π / 2)}
    (h : DisjointInteriors P Q) : Q.center = -P.center := by sorry

/-- **Two `n`-gons: attainment.** -/
theorem two_ngon_attained {n : ℕ} (hn : 3 ≤ n) : Nonempty (NGonPacking n 2 (π / 2)) := by sorry

/-- **Four `n`-gons: bound** (every `n ≥ 3`). -/
theorem four_ngon_bound {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (pk : NGonPacking n 4 R) : R ≤ Real.arctan (√2 / Real.cos (π / n)) := by sorry

/-- **Four `n`-gons, `3 ∣ n`: attainment** (the faces of the regular tetrahedron). -/
theorem four_ngon_attained {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    Nonempty (NGonPacking n 4 (Real.arctan (√2 / Real.cos (π / n)))) := by sorry

/-- **Four `n`-gons: optimal centers.** At the bound the centers form a regular tetrahedron. -/
theorem four_ngon_optimal_centers {n : ℕ} (hn : 3 ≤ n)
    (pk : NGonPacking n 4 (Real.arctan (√2 / Real.cos (π / n)))) :
    ∀ i j, i ≠ j → dot (pk.poly i).center (pk.poly j).center = -1 / 3 := by sorry

/-- **Four `n`-gons, `3 ∣ n`: uniqueness.** Any two optimal packings are congruent. -/
theorem four_ngon_unique {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n)
    (P Q : NGonPacking n 4 (Real.arctan (√2 / Real.cos (π / n)))) : P.Congruent Q := by sorry

/-- **Five `n`-gons: bound** (every `n ≥ 3`). -/
theorem five_ngon_bound {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (pk : NGonPacking n 5 R) : R ≤ Real.arctan (1 / Real.cos (π / n)) := by sorry

/-- **Five `n`-gons, `4 ∣ n`: attainment** (five faces of the cube). -/
theorem five_ngon_attained {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n) :
    Nonempty (NGonPacking n 5 (Real.arctan (1 / Real.cos (π / n)))) := by sorry

/-- **Six `n`-gons: bound** (every `n ≥ 3`). -/
theorem six_ngon_bound {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (pk : NGonPacking n 6 R) : R ≤ Real.arctan (1 / Real.cos (π / n)) := by sorry

/-- **Six `n`-gons, `4 ∣ n`: attainment** (the faces of the cube). -/
theorem six_ngon_attained {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n) :
    Nonempty (NGonPacking n 6 (Real.arctan (1 / Real.cos (π / n)))) := by sorry

/-- **Six `n`-gons: optimal centers.** At the bound the centers are `±` an orthonormal frame. -/
theorem six_ngon_optimal_centers {n : ℕ} (hn : 3 ≤ n)
    (pk : NGonPacking n 6 (Real.arctan (1 / Real.cos (π / n)))) :
    ∀ i j, i ≠ j → dot (pk.poly i).center (pk.poly j).center = 0 ∨
      dot (pk.poly i).center (pk.poly j).center = -1 := by sorry

/-- **Six `n`-gons, `4 ∣ n`: uniqueness.** Any two optimal packings are congruent. -/
theorem six_ngon_unique {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n)
    (P Q : NGonPacking n 6 (Real.arctan (1 / Real.cos (π / n)))) : P.Congruent Q := by sorry

end

end NGonN3
