/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Packings of regular spherical `n`-gons of different sizes.

A *mixed* packing (`MixedNGonPacking n N`) consists of `N` regular spherical `n`-gons, polygon `i`
having its own circumradius `radius i`, with pairwise disjoint open interiors. The congruent
problem (`NGonPacking n N R`) is the special case of equal radii.

* `RegularNGon.openInterior_resize_subset`: shrinking a regular `n`-gon about its center, keeping
  its frame (center and orientation), gives a subset: for `0 < R' ≤ R < π/2` the open `n`-gon of
  circumradius `R'` lies inside the one of circumradius `R`.
* `MixedNGonPacking.shrink`: hence shrinking every polygon of a mixed packing to the smallest
  circumradius `r` gives a packing of `N` congruent `n`-gons of circumradius `r`, with the same
  frames.
* `congruent_radii_eq_mixed_min_radii`: the circumradii `R ∈ (0, π/2)` of congruent packings are
  exactly the smallest circumradii of mixed packings (all radii in `(0, π/2)`). So maximizing the
  common circumradius of congruent `n`-gons is the same problem as maximizing the smallest
  circumradius of `n`-gons of arbitrary sizes: same supremum, and a maximum of either problem
  gives one of the other (`mixed_bound_iff`, `MixedNGonPacking.shrink`).
* Examples: the bounds for `N = 3, 4, 5, 6` transfer to the smallest polygon of a mixed packing,
  and the equality cases for the centers (`N = 4`: regular tetrahedron; `N = 6`: `±` an orthonormal
  frame) transfer to mixed packings whose polygons all have circumradius at least the bound.
  Uniqueness statements transfer only up to the sizes of the polygons: the shrunken packing is
  determined up to congruence, but a polygon that is not of minimal size need not be.
-/
module

public import NGonN3.Main
public meta import NGonN3.Main
public import NGonN3.Many.Centers
public meta import NGonN3.Many.Centers

@[expose] public section

namespace NGonN3

noncomputable section

open Real

variable {n : ℕ}

/-! ### Shrinking a regular `n`-gon about its center -/

namespace RegularNGon

variable {R : ℝ} (P : RegularNGon n R)

/-- The concentric regular `n`-gon of circumradius `R'` with the same frame (center and
orientation) as `P`. -/
def resize (R' : ℝ) : RegularNGon n R' := ⟨P.frame⟩

@[simp] lemma resize_frame (R' : ℝ) : (P.resize R').frame = P.frame := rfl

@[simp] lemma resize_center (R' : ℝ) : (P.resize R').center = P.center := rfl

lemma dot_act (G : Frame) (v x : Vec3) :
    dot (G.act v) x = v 0 * dot G.a x + v 1 * dot G.b x + v 2 * dot G.c x := by
  simp only [Frame.act, comb, dot]; ring

/-- The edge inequalities in frame coordinates:
`⟨N_k, x⟩ = λ (sin R cos(π/n) ⟨c, x⟩ - cos R (cos φ_k ⟨a, x⟩ + sin φ_k ⟨b, x⟩))`. -/
lemma dot_normal (k : ℤ) (x : Vec3) :
    dot (P.normal k) x = lam n R * (sin R * cn n * dot P.center x -
      cos R * (cos (phi n k) * dot P.frame.a x + sin (phi n k) * dot P.frame.b x)) := by
  rw [P.normal_eq, dot_smul_left, dot_act]
  simp only [nvec, center, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- Telescoping: `2 sin(π/n) (cos φ_k A + sin φ_k B) = g(k+1) - g(k)` with
`g(k) = sin θ_k A - cos θ_k B`. -/
lemma two_sn_mul_edge (A B : ℝ) (k : ℤ) :
    2 * sn n * (cos (phi n k) * A + sin (phi n k) * B) =
      (sin (theta n (k + 1)) * A - cos (theta n (k + 1)) * B) -
        (sin (theta n k) * A - cos (theta n k) * B) := by
  rw [theta_succ, theta_eq_phi n k, sin_add, cos_add, sin_sub, cos_sub]
  unfold sn; ring

/-- The edge-midpoint directions sum to zero: `∑_{k<n} (cos φ_k A + sin φ_k B) = 0`. -/
lemma sum_edge_eq_zero (hn : 3 ≤ n) (A B : ℝ) :
    ∑ k ∈ Finset.range n, (cos (phi n k) * A + sin (phi n k) * B) = 0 := by
  have hs := sn_pos hn
  have htel : 2 * sn n * ∑ k ∈ Finset.range n, (cos (phi n k) * A + sin (phi n k) * B) =
      ∑ k ∈ Finset.range n, ((sin (theta n ((k + 1 : ℕ) : ℤ)) * A -
          cos (theta n ((k + 1 : ℕ) : ℤ)) * B) -
        (sin (theta n (k : ℤ)) * A - cos (theta n (k : ℤ)) * B)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [two_sn_mul_edge]; push_cast; rfl
  rw [Finset.sum_range_sub (fun k : ℕ => sin (theta n (k : ℤ)) * A - cos (theta n (k : ℤ)) * B)]
    at htel
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi : theta n (n : ℤ) = 2 * π := by unfold theta; push_cast; field_simp
  have h0 : theta n ((0 : ℕ) : ℤ) = 0 := by unfold theta; simp
  rw [h2pi, h0, sin_two_pi, cos_two_pi, sin_zero, cos_zero] at htel
  have : 2 * sn n * ∑ k ∈ Finset.range n, (cos (phi n k) * A + sin (phi n k) * B) = 0 := by
    rw [htel]; ring
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (by positivity)
  · exact h

/-- The open `n`-gon (`0 < R < π/2`) lies in the open hemisphere about its center. -/
lemma center_dot_pos_of_mem (hn : 3 ≤ n) (hR0 : 0 < R) (hR1 : R < π / 2) {x : Vec3}
    (hx : x ∈ P.openInterior) : 0 < dot P.center x := by
  obtain ⟨hs, hc⟩ := trig_pos hR0 hR1
  have hl := lam_pos hn hR0 hR1
  have hcn := cn_pos hn
  set A := dot P.frame.a x
  set B := dot P.frame.b x
  set C := dot P.center x
  have hk : ∀ k : ℤ, 0 < sin R * cn n * C - cos R * (cos (phi n k) * A + sin (phi n k) * B) := by
    intro k
    have := hx.2 k
    rw [P.dot_normal] at this
    exact pos_of_mul_pos_right this hl.le
  have hsum : 0 < ∑ k ∈ Finset.range n,
      (sin R * cn n * C - cos R * (cos (phi n k) * A + sin (phi n k) * B)) :=
    Finset.sum_pos (fun k _ => hk k) ⟨0, Finset.mem_range.mpr (by omega)⟩
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, sum_edge_eq_zero hn, mul_zero, sub_zero] at hsum
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_contra hC
  push Not at hC
  have : (n : ℝ) * (sin R * cn n * C) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hn'.le
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hC)
  linarith

/-- **Monotonicity.** For `0 < R' ≤ R < π/2`, the open regular `n`-gon of circumradius `R'` with the
same frame (center and orientation) as `P` lies inside `P`. -/
theorem openInterior_resize_subset (hn : 3 ≤ n) {R' : ℝ} (h0 : 0 < R') (hle : R' ≤ R)
    (h1 : R < π / 2) : (P.resize R').openInterior ⊆ P.openInterior := by
  intro x hx
  have hR'1 : R' < π / 2 := lt_of_le_of_lt hle h1
  have hR0 : 0 < R := lt_of_lt_of_le h0 hle
  obtain ⟨hs', hc'⟩ := trig_pos h0 hR'1
  obtain ⟨hs, hc⟩ := trig_pos hR0 h1
  have hl' := lam_pos hn h0 hR'1
  have hl := lam_pos hn hR0 h1
  have hcn := cn_pos hn
  have hC : 0 < dot P.center x := (P.resize R').center_dot_pos_of_mem hn h0 hR'1 hx
  refine ⟨hx.1, fun k => ?_⟩
  have hk := hx.2 k
  rw [RegularNGon.dot_normal] at hk
  rw [P.dot_normal]
  simp only [resize_center, resize_frame] at hk
  set C := dot P.center x
  set W := cos (phi n k) * dot P.frame.a x + sin (phi n k) * dot P.frame.b x
  have hk' : 0 < sin R' * cn n * C - cos R' * W := pos_of_mul_pos_right hk hl'.le
  -- `sin(R - R') ≥ 0`
  have hsub : 0 ≤ sin R * cos R' - cos R * sin R' := by
    rw [← sin_sub]; exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hA : 0 ≤ (sin R * cos R' - cos R * sin R') * (cn n * C) :=
    mul_nonneg hsub (by positivity)
  have hB : 0 < cos R * (sin R' * cn n * C - cos R' * W) := mul_pos hc hk'
  have hmain : 0 < cos R' * (sin R * cn n * C - cos R * W) := by nlinarith
  exact mul_pos hl (pos_of_mul_pos_right hmain hc'.le)

end RegularNGon

/-! ### Mixed packings -/

/-- A packing of `N` regular spherical `n`-gons of possibly different sizes: `n`-gon `i` has
circumradius `radius i`, and the open interiors are pairwise disjoint. -/
structure MixedNGonPacking (n N : ℕ) where
  radius : Fin N → ℝ
  poly : ∀ i, RegularNGon n (radius i)
  disjoint : ∀ i j, i ≠ j → Disjoint (poly i).openInterior (poly j).openInterior

/-- A packing of congruent `n`-gons is a mixed packing with all radii equal. -/
def NGonPacking.toMixed {N : ℕ} {R : ℝ} (pk : NGonPacking n N R) : MixedNGonPacking n N where
  radius _ := R
  poly := pk.poly
  disjoint := pk.disjoint

@[simp] lemma NGonPacking.toMixed_radius {N : ℕ} {R : ℝ} (pk : NGonPacking n N R) (i : Fin N) :
    pk.toMixed.radius i = R := rfl

namespace MixedNGonPacking

variable {N : ℕ} (m : MixedNGonPacking n N)

/-- **Shrinking.** If `0 < r ≤ radius i < π/2` for all `i`, replacing every `n`-gon by the
concentric one of circumradius `r` with the same frame gives a packing of congruent `n`-gons. -/
def shrink (hn : 3 ≤ n) (r : ℝ) (h0 : 0 < r) (hr : ∀ i, r ≤ m.radius i)
    (h1 : ∀ i, m.radius i < π / 2) : NGonPacking n N r where
  poly i := (m.poly i).resize r
  disjoint i j hij :=
    (m.disjoint i j hij).mono ((m.poly i).openInterior_resize_subset hn h0 (hr i) (h1 i))
      ((m.poly j).openInterior_resize_subset hn h0 (hr j) (h1 j))

@[simp] lemma shrink_frame (hn : 3 ≤ n) (r : ℝ) (h0 : 0 < r) (hr : ∀ i, r ≤ m.radius i)
    (h1 : ∀ i, m.radius i < π / 2) (i : Fin N) :
    ((m.shrink hn r h0 hr h1).poly i).frame = (m.poly i).frame := rfl

@[simp] lemma shrink_center (hn : 3 ≤ n) (r : ℝ) (h0 : 0 < r) (hr : ∀ i, r ≤ m.radius i)
    (h1 : ∀ i, m.radius i < π / 2) (i : Fin N) :
    ((m.shrink hn r h0 hr h1).poly i).center = (m.poly i).center := rfl

/-- Some `n`-gon has the smallest circumradius. -/
lemma exists_min_radius (hN : 0 < N) : ∃ i, ∀ j, m.radius i ≤ m.radius j := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact Finite.exists_min m.radius

end MixedNGonPacking

/-- **Congruent = mixed.** For `n ≥ 3` and `N ≥ 1`, the circumradii `R ∈ (0, π/2)` of packings of
`N` congruent regular `n`-gons are exactly the smallest circumradii of packings of `N` regular
`n`-gons of arbitrary sizes in `(0, π/2)`. In particular the two problems — maximize the common
circumradius, and maximize the smallest circumradius — have the same supremum, and either one
attains it iff the other does. -/
theorem congruent_radii_eq_mixed_min_radii (hn : 3 ≤ n) {N : ℕ} (hN : 0 < N) :
    {R : ℝ | 0 < R ∧ R < π / 2 ∧ Nonempty (NGonPacking n N R)} =
      {r : ℝ | ∃ m : MixedNGonPacking n N, (∀ i, 0 < m.radius i ∧ m.radius i < π / 2) ∧
        (∀ i, r ≤ m.radius i) ∧ ∃ i, m.radius i = r} := by
  ext r
  constructor
  · rintro ⟨h0, h1, ⟨pk⟩⟩
    exact ⟨pk.toMixed, fun _ => ⟨h0, h1⟩, fun _ => le_rfl, ⟨⟨0, hN⟩, rfl⟩⟩
  · rintro ⟨m, hm, hr, i, rfl⟩
    exact ⟨(hm i).1, (hm i).2,
      ⟨m.shrink hn _ (hm i).1 hr (fun j => (hm j).2)⟩⟩

/-- **Bounds transfer.** For `n ≥ 3` and `N ≥ 1`, a bound `B` on the circumradius of packings of
`N` congruent regular `n`-gons is the same as a bound `B` on the smallest circumradius of packings
of `N` regular `n`-gons of arbitrary sizes. -/
theorem mixed_bound_iff (hn : 3 ≤ n) {N : ℕ} (hN : 0 < N) (B : ℝ) :
    (∀ R : ℝ, 0 < R → R < π / 2 → NGonPacking n N R → R ≤ B) ↔
      (∀ m : MixedNGonPacking n N, (∀ i, 0 < m.radius i ∧ m.radius i < π / 2) →
        ∃ i, m.radius i ≤ B) := by
  constructor
  · intro h m hm
    obtain ⟨i, hi⟩ := m.exists_min_radius hN
    exact ⟨i, h _ (hm i).1 (hm i).2 (m.shrink hn _ (hm i).1 hi (fun j => (hm j).2))⟩
  · intro h R h0 h1 pk
    obtain ⟨i, hi⟩ := h pk.toMixed (fun _ => ⟨h0, h1⟩)
    exact hi

/-! ### Examples: the `N = 3, 4, 5, 6` theorems for `n`-gons of different sizes -/

/-- Three `n`-gons as an `NGonPacking`. -/
def ThreeNGonPacking.toNGonPacking {R : ℝ} (pk : ThreeNGonPacking n R) : NGonPacking n 3 R :=
  ⟨pk.poly, pk.disjoint⟩

/-- `N` congruent `n`-gons with `N = 3` as a `ThreeNGonPacking`. -/
def NGonPacking.toThree {R : ℝ} (pk : NGonPacking n 3 R) : ThreeNGonPacking n R :=
  ⟨pk.poly, pk.disjoint⟩

/-- **Three `n`-gons of different sizes.** In any packing of three regular `n`-gons with
circumradii in `(0, π/2)`, the smallest has circumradius at most `R*(n)`; equality is attained
(by the congruent maximal packings). -/
theorem mixed_three_ngon_bound (hn : 3 ≤ n) (m : MixedNGonPacking n 3)
    (hm : ∀ i, 0 < m.radius i ∧ m.radius i < π / 2) : ∃ i, m.radius i ≤ Rstar n :=
  (mixed_bound_iff hn (by norm_num) (Rstar n)).mp
    (fun _ h0 h1 pk => n3_circumradius_le hn h0 h1 pk.toThree) m hm

/-- **Three `n`-gons of different sizes, equality.** If all three circumradii are at least `R*(n)`
(and below `π/2`), shrinking to `R*(n)` gives a maximal congruent packing, which is therefore
congruent to `modelA` (or, for odd `n`, to `modelA` or `modelB`). -/
theorem mixed_three_ngon_equality (hn : 3 ≤ n) (m : MixedNGonPacking n 3)
    (hge : ∀ i, Rstar n ≤ m.radius i) (hlt : ∀ i, m.radius i < π / 2) :
    ∃ pk : ThreeNGonPacking n (Rstar n),
      (∀ i, (pk.poly i).frame = (m.poly i).frame) ∧
      (pk.Congruent (modelA hn) ∨ pk.Congruent (modelB hn)) := by
  set pk : ThreeNGonPacking n (Rstar n) :=
    (m.shrink hn (Rstar n) (Rstar_pos hn) hge hlt).toThree with hpk
  exact ⟨pk, fun _ => rfl, n3_classes hn pk⟩

/-- **Four `n`-gons of different sizes.** The smallest circumradius is at most
`arctan(√2 / cos(π/n))`. -/
theorem mixed_four_ngon_bound (hn : 3 ≤ n) (m : MixedNGonPacking n 4)
    (hm : ∀ i, 0 < m.radius i ∧ m.radius i < π / 2) :
    ∃ i, m.radius i ≤ Real.arctan (√2 / Real.cos (π / n)) :=
  (mixed_bound_iff hn (by norm_num) _).mp (fun _ h0 h1 pk => four_ngon_bound hn h0 h1 pk) m hm

/-- **Five `n`-gons of different sizes.** The smallest circumradius is at most
`arctan(1 / cos(π/n))`. -/
theorem mixed_five_ngon_bound (hn : 3 ≤ n) (m : MixedNGonPacking n 5)
    (hm : ∀ i, 0 < m.radius i ∧ m.radius i < π / 2) :
    ∃ i, m.radius i ≤ Real.arctan (1 / Real.cos (π / n)) :=
  (mixed_bound_iff hn (by norm_num) _).mp (fun _ h0 h1 pk => five_ngon_bound hn h0 h1 pk) m hm

/-- **Six `n`-gons of different sizes.** The smallest circumradius is at most
`arctan(1 / cos(π/n))`. -/
theorem mixed_six_ngon_bound (hn : 3 ≤ n) (m : MixedNGonPacking n 6)
    (hm : ∀ i, 0 < m.radius i ∧ m.radius i < π / 2) :
    ∃ i, m.radius i ≤ Real.arctan (1 / Real.cos (π / n)) :=
  (mixed_bound_iff hn (by norm_num) _).mp (fun _ h0 h1 pk => six_ngon_bound hn h0 h1 pk) m hm

/-- **Four `n`-gons of different sizes, equality.** If every circumradius is at least
`arctan(√2 / cos(π/n))` (and below `π/2`), the four centers form a regular tetrahedron. -/
theorem mixed_four_ngon_centers (hn : 3 ≤ n) (m : MixedNGonPacking n 4)
    (hge : ∀ i, Real.arctan (√2 / Real.cos (π / n)) ≤ m.radius i)
    (hlt : ∀ i, m.radius i < π / 2) :
    ∀ i j, i ≠ j → dot (m.poly i).center (m.poly j).center = -1 / 3 := by
  intro i j hij
  have h := four_ngon_optimal_centers hn (m.shrink hn _ (R4_pos hn) hge hlt) i j hij
  exact h

/-- **Six `n`-gons of different sizes, equality.** If every circumradius is at least
`arctan(1 / cos(π/n))` (and below `π/2`), the six centers are `±` an orthonormal frame. -/
theorem mixed_six_ngon_centers (hn : 3 ≤ n) (m : MixedNGonPacking n 6)
    (hge : ∀ i, Real.arctan (1 / Real.cos (π / n)) ≤ m.radius i)
    (hlt : ∀ i, m.radius i < π / 2) :
    ∀ i j, i ≠ j → dot (m.poly i).center (m.poly j).center = 0 ∨
      dot (m.poly i).center (m.poly j).center = -1 := by
  intro i j hij
  have h := six_ngon_optimal_centers hn (m.shrink hn _ (R6_pos hn) hge hlt) i j hij
  exact h

end

end NGonN3
