/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.Basic

/-! # Four squares, exact optimality: the `D₂` candidate

The optimal configuration (`programs/squares/n4_exact.py`, `n4-exact/center/cand.py`) lives in
`K = ℚ(√2, √τ)`, `τ = (√5 − 1)/2` (so `τ² = 1 − τ`).  With

  `a = τ/√2`, `b = √τ`, `c = √2 (2 − τ)/2`, `d = √2 (2 − 3τ)/2`, `e = (2 − 3τ)/√τ`,

square 0 has the vertices (cyclic order) `(a, b, −a)`, `(−d, −e, −c)`, `(−c, −e, −d)`, `(−a, b, a)`, and
squares 1, 2, 3 are its images under the `D₂` rotations `diag(1,−1,−1)`, `diag(−1,1,−1)`, `diag(−1,−1,1)`.

Proved here (standard axioms only): every candidate vertex is a unit vector, consecutive vertices
of each square have cosine `cos² R* = √5 − 2 = 2τ − 1` and opposite vertices have cosine
`cos 2R* = 2√5 − 5 = 4τ − 3`, i.e. each candidate square is a regular spherical square of circumradius
`R*` (`candVerts_adj`, `candVerts_diag`).

Still to do (`CandidateExists`, a hypothesis of `FourSqExact.Main`): the four candidate squares, as
`RegSquare`s at `(sOf R*, tOf R*)`, have pairwise disjoint interiors.  The plan is exact separation
certificates in `K`: for the full-edge pairs `(0, 2), (1, 3)` (in candidate labels) a shared edge normal
`n_A = −n_B`; for the four sliding pairs a nonnegative combination `−n_{A,k} = Σ β_l n_{B,l}` — the
checks of `programs/squares/n4_upper_exact.py`. -/

namespace FourSqExact
namespace Cand

open Real SphereTriangles SquaresN3

/-- `τ = (√5 − 1)/2`, the golden-ratio conjugate. -/
noncomputable def tau : ℝ := (√5 - 1) / 2

lemma sqrt5_sq : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
lemma sqrt2_sq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)

lemma tau_sq : tau ^ 2 = 1 - tau := by unfold tau; linear_combination (1 / 4) * sqrt5_sq

lemma tau_pos : 0 < tau := by
  unfold tau
  have : (1 : ℝ) < √5 := by
    rw [show (1 : ℝ) = √1 by simp]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma sqrt5_eq : √5 = 2 * tau + 1 := by unfold tau; ring

noncomputable def a : ℝ := tau / √2
noncomputable def b : ℝ := √tau
noncomputable def c : ℝ := √2 * (2 - tau) / 2
noncomputable def d : ℝ := √2 * (2 - 3 * tau) / 2
noncomputable def e : ℝ := (2 - 3 * tau) / √tau

lemma sqrt2_ne : √2 ≠ 0 := (sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
lemma sqrtTau_ne : √tau ≠ 0 := (sqrt_pos.2 tau_pos).ne'
lemma sqrtTau_sq : √tau ^ 2 = tau := sq_sqrt tau_pos.le

lemma a_sq : a ^ 2 = tau ^ 2 / 2 := by unfold a; rw [div_pow, sqrt2_sq]
lemma b_sq : b ^ 2 = tau := sqrtTau_sq
lemma c_sq : c ^ 2 = (2 - tau) ^ 2 / 2 := by
  unfold c; rw [div_pow, mul_pow, sqrt2_sq]; ring
lemma d_sq : d ^ 2 = (2 - 3 * tau) ^ 2 / 2 := by
  unfold d; rw [div_pow, mul_pow, sqrt2_sq]; ring
lemma e_sq : e ^ 2 = (2 - 3 * tau) ^ 2 * (1 + tau) := by
  unfold e; rw [div_pow, sqrtTau_sq, div_eq_iff tau_pos.ne']
  linear_combination (-(2 - 3 * tau) ^ 2) * tau_sq
lemma ac : a * c = tau * (2 - tau) / 2 := by
  unfold a c; field_simp
lemma ad : a * d = tau * (2 - 3 * tau) / 2 := by
  unfold a d; field_simp
lemma be : b * e = 2 - 3 * tau := by
  unfold b e; have := sqrtTau_ne; field_simp
lemma cd : c * d = (2 - tau) * (2 - 3 * tau) / 2 := by
  unfold c d
  have : (√2 * (2 - tau) / 2) * (√2 * (2 - 3 * tau) / 2) = √2 ^ 2 * ((2 - tau) * (2 - 3 * tau)) / 4 := by
    ring
  rw [this, sqrt2_sq]; ring

/-- Square 0 of the candidate (cyclic vertex order). -/
noncomputable def V0 : Fin 4 → Vec3 := ![![a, b, -a], ![-d, -e, -c], ![-c, -e, -d], ![-a, b, a]]

/-- The `D₂` rotations `I, diag(1,−1,−1), diag(−1,1,−1), diag(−1,−1,1)`, as sign vectors. -/
def flip : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

lemma flip_sq (q : Fin 4) (j : Fin 3) : flip q j * flip q j = 1 := by
  fin_cases q <;> fin_cases j <;> norm_num [flip]

lemma dot_V0_00 : dot (V0 0) (V0 0) = 1 := by
  simp [dot, V0]; linear_combination (2) * a_sq + (1) * b_sq + (1) * tau_sq
lemma dot_V0_11 : dot (V0 1) (V0 1) = 1 := by
  simp [dot, V0]; linear_combination c_sq + d_sq + e_sq + (9 * tau - 7) * tau_sq
lemma dot_V0_22 : dot (V0 2) (V0 2) = 1 := by
  simp [dot, V0]; linear_combination c_sq + d_sq + e_sq + (9 * tau - 7) * tau_sq
lemma dot_V0_33 : dot (V0 3) (V0 3) = 1 := by
  simp [dot, V0]; linear_combination (2) * a_sq + (1) * b_sq + (1) * tau_sq
lemma dot_V0_01 : dot (V0 0) (V0 1) = 2 * tau - 1 := by
  simp [dot, V0]; linear_combination ac - ad - be + tau_sq
lemma dot_V0_12 : dot (V0 1) (V0 2) = 2 * tau - 1 := by
  simp [dot, V0]; linear_combination e_sq + 2 * cd + (9 * tau - 9) * tau_sq
lemma dot_V0_23 : dot (V0 2) (V0 3) = 2 * tau - 1 := by
  simp [dot, V0]; linear_combination ac - ad - be + tau_sq
lemma dot_V0_30 : dot (V0 3) (V0 0) = 2 * tau - 1 := by
  simp [dot, V0]; linear_combination (-2) * a_sq + b_sq - tau_sq
lemma dot_V0_02 : dot (V0 0) (V0 2) = 4 * tau - 3 := by
  simp [dot, V0]; linear_combination -ac + ad - be - tau_sq
lemma dot_V0_13 : dot (V0 1) (V0 3) = 4 * tau - 3 := by
  simp [dot, V0]; linear_combination -ac + ad - be - tau_sq

end Cand

open Real SphereTriangles SquaresN3 Cand

/-- The exact candidate: vertex `k` of square `q` (candidate labels). -/
noncomputable def candVerts (q k : Fin 4) : Vec3 := fun j => flip q j * V0 k j

lemma dot_candVerts (q k l : Fin 4) : dot (candVerts q k) (candVerts q l) = dot (V0 k) (V0 l) := by
  unfold dot candVerts
  have h0 := flip_sq q 0; have h1 := flip_sq q 1; have h2 := flip_sq q 2
  linear_combination (V0 k 0 * V0 l 0) * h0 + (V0 k 1 * V0 l 1) * h1 + (V0 k 2 * V0 l 2) * h2

/-- `cos² R* = 2τ − 1`. -/
lemma cos_Rstar_sq_tau : cos Rstar ^ 2 = 2 * tau - 1 := by rw [cos_Rstar_sq, sqrt5_eq]; ring

/-- Every candidate vertex is a unit vector. -/
theorem candVerts_unit (q k : Fin 4) : dot (candVerts q k) (candVerts q k) = 1 := by
  rw [dot_candVerts]
  fin_cases k
  · exact dot_V0_00
  · exact dot_V0_11
  · exact dot_V0_22
  · exact dot_V0_33

/-- Consecutive vertices of each candidate square: cosine `cos² R*` (the side of the regular square
    of circumradius `R*`). -/
theorem candVerts_adj (q : Fin 4) :
    dot (candVerts q 0) (candVerts q 1) = cos Rstar ^ 2 ∧
    dot (candVerts q 1) (candVerts q 2) = cos Rstar ^ 2 ∧
    dot (candVerts q 2) (candVerts q 3) = cos Rstar ^ 2 ∧
    dot (candVerts q 3) (candVerts q 0) = cos Rstar ^ 2 := by
  simp only [dot_candVerts, cos_Rstar_sq_tau]
  exact ⟨dot_V0_01, dot_V0_12, dot_V0_23, dot_V0_30⟩

/-- Opposite vertices of each candidate square: cosine `cos 2R* = 2 cos² R* − 1`. -/
theorem candVerts_diag (q : Fin 4) :
    dot (candVerts q 0) (candVerts q 2) = 2 * cos Rstar ^ 2 - 1 ∧
    dot (candVerts q 1) (candVerts q 3) = 2 * cos Rstar ^ 2 - 1 := by
  simp only [dot_candVerts, cos_Rstar_sq_tau]
  exact ⟨by rw [dot_V0_02]; ring, by rw [dot_V0_13]; ring⟩

/-- **Existence of the candidate packing (to be proved).**  There are four regular squares of
    circumradius `R*` with pairwise disjoint interiors whose vertices are exactly `candVerts`. -/
def CandidateExists : Prop :=
  ∃ Q : Fin 4 → RegSquare, Packing4At Rstar Q ∧
    ∀ i k, vert (sOf Rstar) (tOf Rstar) (Q i) k = candVerts i k

end FourSqExact
