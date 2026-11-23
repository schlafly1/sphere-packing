/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The centers of optimal four- and six-`n`-gon packings.

* At circumradius `arctan(√2 / cos(π/n))` the centers of any four packed `n`-gons form a regular
  tetrahedron: every pairwise inner product is `-1/3`.
* At circumradius `arctan(1 / cos(π/n))` the centers of any six packed `n`-gons are `±u₀, ±u₁, ±u₂`
  for an orthonormal frame: every pairwise inner product is `0` or `-1`.

These are the equality cases of the inscribed-cap bounds. (The orientation of each `n`-gon is then
forced by tangency; that step is proved on paper, not here.)
-/
module

public import NGonN3.Many.Attain
public meta import NGonN3.Many.Attain
public import NGonN3.Many.Cube
public meta import NGonN3.Many.Cube
public import SphereTriangles.SquaresN6Unique
public meta import SphereTriangles.SquaresN6Unique

@[expose] public section

namespace NGonN3

noncomputable section

open Real

variable {n : ℕ}

lemma R4_pos (hn : 3 ≤ n) : 0 < R4 n :=
  Real.arctan_pos.mpr (by have := cn_pos hn; unfold cn at this; positivity)

lemma R6_pos (hn : 3 ≤ n) : 0 < R6 n :=
  Real.arctan_pos.mpr (by have := cn_pos hn; unfold cn at this; positivity)

/-- **Four `n`-gons: the optimal centers form a regular tetrahedron.** -/
theorem four_ngon_optimal_centers (hn : 3 ≤ n)
    (pk : NGonPacking n 4 (Real.arctan (√2 / Real.cos (π / n)))) :
    ∀ i j, i ≠ j → dot (pk.poly i).center (pk.poly j).center = -1 / 3 := by
  change NGonPacking n 4 (R4 n) at pk
  obtain ⟨hc, hrel⟩ := R4_trig hn
  have hg : gcap n (R4 n) = 3 * cos (R4 n) ^ 2 := by
    unfold gcap; have h2 := s2
    have : (sin (R4 n) * cn n) ^ 2 = (√2 * cos (R4 n)) ^ 2 := by rw [hrel]
    rw [mul_pow, mul_pow, h2] at this; linarith
  have hc2 : 0 < cos (R4 n) ^ 2 := by positivity
  have hb : ∀ i j, i ≠ j → dot (pk.poly i).center (pk.poly j).center ≤ -1 / 3 := by
    intro i j hij
    have := center_dot_bound hn (R4_pos hn) (Real.arctan_lt_pi_div_two _) (pk.disjoint i j hij)
    rw [hg] at this
    nlinarith
  set c : Fin 4 → Vec3 := fun i => (pk.poly i).center with hcdef
  have hu : ∀ i, dot (c i) (c i) = 1 := fun i => (pk.poly i).center_unit
  have hsum : 0 ≤ dot (c 0 + c 1 + c 2 + c 3) (c 0 + c 1 + c 2 + c 3) := dot_self_nonneg _
  have hexp : dot (c 0 + c 1 + c 2 + c 3) (c 0 + c 1 + c 2 + c 3) =
      dot (c 0) (c 0) + dot (c 1) (c 1) + dot (c 2) (c 2) + dot (c 3) (c 3) +
      2 * (dot (c 0) (c 1) + dot (c 0) (c 2) + dot (c 0) (c 3) + dot (c 1) (c 2) +
        dot (c 1) (c 3) + dot (c 2) (c 3)) := by
    simp only [dot, Pi.add_apply]; ring
  rw [hexp, hu, hu, hu, hu] at hsum
  have hs : ∀ i j, dot (c i) (c j) = dot (c j) (c i) := fun i j => dot_comm _ _
  have h01 := hb 0 1 (by decide); have h02 := hb 0 2 (by decide)
  have h03 := hb 0 3 (by decide); have h12 := hb 1 2 (by decide)
  have h13 := hb 1 3 (by decide); have h23 := hb 2 3 (by decide)
  intro i j hij
  apply le_antisymm (hb i j hij)
  change -1 / 3 ≤ dot (c i) (c j)
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> (try simp only [Fin.isValue,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h01 h02 h03 h12 h13 h23 ⊢) <;>
    first
    | linarith
    | (rw [hs]; linarith)

/-- **Six `n`-gons: the optimal centers are `±` an orthonormal frame.** -/
theorem six_ngon_optimal_centers (hn : 3 ≤ n)
    (pk : NGonPacking n 6 (Real.arctan (1 / Real.cos (π / n)))) :
    ∀ i j, i ≠ j → dot (pk.poly i).center (pk.poly j).center = 0 ∨
      dot (pk.poly i).center (pk.poly j).center = -1 := by
  change NGonPacking n 6 (R6 n) at pk
  obtain ⟨hc, hrel⟩ := R6_trig hn
  have hg : gcap n (R6 n) = 2 * cos (R6 n) ^ 2 := by
    unfold gcap
    have : (sin (R6 n) * cn n) ^ 2 = cos (R6 n) ^ 2 := by rw [hrel]
    rw [mul_pow] at this; linarith
  have hc2 : 0 < cos (R6 n) ^ 2 := by positivity
  set c : Fin 6 → Vec3 := fun i => (pk.poly i).center with hcdef
  have hu : ∀ i, dot (c i) (c i) = 1 := fun i => (pk.poly i).center_unit
  have hb : ∀ i j, i ≠ j → dot (c i) (c j) ≤ 0 := by
    intro i j hij
    have := center_dot_bound hn (R6_pos hn) (Real.arctan_lt_pi_div_two _) (pk.disjoint i j hij)
    rw [hg] at this
    nlinarith
  obtain ⟨u, hon, -, -, hrep⟩ := SphereTriangles.SquaresN6.six_frame c hu hb
  intro i j hij
  obtain ⟨k, β, hk⟩ := hrep i
  obtain ⟨l, γ, hl⟩ := hrep j
  have hval : dot (c i) (c j) = SphereTriangles.SquaresN6.sgn β *
      SphereTriangles.SquaresN6.sgn γ * (if k = l then 1 else 0) := by
    have h := hon k l
    rw [hk, hl]
    simp only [dot, SphereTriangles.dot] at h ⊢
    linear_combination (SphereTriangles.SquaresN6.sgn β *
      SphereTriangles.SquaresN6.sgn γ) * h
  have hle := hb i j hij
  change dot (c i) (c j) = 0 ∨ dot (c i) (c j) = -1
  rw [hval] at hle ⊢
  split_ifs at hle ⊢ <;>
    cases β <;> cases γ <;> simp [SphereTriangles.SquaresN6.sgn] at hle ⊢ <;> norm_num at hle

end

end NGonN3
