/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSquares.Main

/-! # Four squares, exact optimality: basic definitions

The square model is the one of `../lean` (`SphereTriangles.SquaresN3.RegSquare`, reused unchanged):
a regular spherical square is a centre `c` and an orthonormal tangent frame `e₁, e₂`; with inradius
parameters `s = sin r`, `t = cos r` its open interior is `{x | t |x·eᵢ| < s (x·c)}` and a packing of
four squares is `FourSquares.IsPacking4 s t Q` (pairwise disjoint open interiors).

This file adds:

* `Rstar = arctan √(1 + √5)` (= `FourSquares.R0`) and the test radius `Rd ≈ R* − 10⁻¹⁰` (binary64);
* the inradius parameters `sOf R, tOf R` of the square with circumradius `R`
  (`tan r = tan R / √2`), and `Packing4At R Q`;
* the four vertices `vert s t Q k` (unit vectors, in cyclic order), and congruence of a
  packing to an explicit vertex array (`CongruentToVerts`, the four-squares analog of
  `N6.CongruentToVerts`: an isometry of ℝ³ fixing 0, a relabeling of the squares, and a relabeling
  of each square's vertices).

Everything here is proved (standard axioms only). -/

namespace FourSqExact

open Real SphereTriangles SquaresN3 FourSquares

/-! ### Radii -/

/-- `R* = arctan √(1 + √5)`, the circumradius of the `D₂` packing (`cos² R* = √5 − 2`). -/
noncomputable abbrev Rstar : ℝ := R0

/-- The test radius of the global search: the binary64 number `0x1.103d9afa182bcp+0`
    `= 1.0634400234777521…`, within `10⁻¹⁶` of `R* − 10⁻¹⁰` (`n4-exact/center/cand_frames.py`). -/
noncomputable def Rd : ℝ := 4789308093465276 / 2 ^ 52

lemma Rd_pos : 0 < Rd := by unfold Rd; positivity

lemma Rstar_pos : 0 < Rstar := by
  unfold Rstar R0; rw [arctan_pos]; positivity

lemma Rstar_lt_pi_div_two : Rstar < π / 2 := arctan_lt_pi_div_two _

/-- `cos² R* = √5 − 2`. -/
lemma cos_Rstar_sq : cos Rstar ^ 2 = √5 - 2 := by
  unfold Rstar R0
  have h55 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h1 : √(1 + √5) ^ 2 = 1 + √5 := sq_sqrt (by positivity)
  rw [cos_sq_arctan, h1]
  have hne : (2 : ℝ) + √5 ≠ 0 := by positivity
  rw [show (1 : ℝ) + (1 + √5) = 2 + √5 by ring, div_eq_iff hne]
  nlinarith [h55]

/-! ### Inradius parameters of the square with circumradius `R` -/

/-- The inradius `r` of the regular square with circumradius `R`: `tan r = tan R / √2`. -/
noncomputable def rOf (R : ℝ) : ℝ := arctan (tan R / √2)
/-- `s = sin r`. -/
noncomputable def sOf (R : ℝ) : ℝ := sin (rOf R)
/-- `t = cos r`. -/
noncomputable def tOf (R : ℝ) : ℝ := cos (rOf R)

lemma sOf_sq_add_tOf_sq (R : ℝ) : sOf R ^ 2 + tOf R ^ 2 = 1 := sin_sq_add_cos_sq _

lemma tOf_pos (R : ℝ) : 0 < tOf R := cos_arctan_pos _

lemma sOf_eq (R : ℝ) : sOf R = tOf R * (tan R / √2) := by
  unfold sOf tOf rOf; rw [sin_arctan, cos_arctan]; ring

lemma sOf_pos {R : ℝ} (h0 : 0 < R) (h1 : R < π / 2) : 0 < sOf R := by
  rw [sOf_eq]
  have := tan_pos_of_pos_of_lt_pi_div_two h0 h1
  have : (0 : ℝ) < √2 := sqrt_pos.2 (by norm_num)
  have := tOf_pos R
  positivity

/-- The circumradius of the square with parameters `(sOf R, tOf R)` is `R`. -/
theorem circumradius_sOf_tOf {R : ℝ} (h0 : 0 < R) (h1 : R < π / 2) :
    circumradius (sOf R) (tOf R) = R := by
  unfold circumradius
  set y := tan R / √2 with hy
  have h22 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have ht : tOf R ^ 2 = 1 / (1 + y ^ 2) := by unfold tOf rOf; exact cos_sq_arctan _
  have hs : sOf R ^ 2 = y ^ 2 / (1 + y ^ 2) := by
    rw [sOf_eq, mul_pow, ht]; ring
  have hcos : 0 < cos R := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hq : 0 < √(1 + sOf R ^ 2) := sqrt_pos.2 (by positivity)
  have hqq : √(1 + sOf R ^ 2) ^ 2 = 1 + sOf R ^ 2 := sq_sqrt (by positivity)
  have hA : 0 < tOf R / √(1 + sOf R ^ 2) := div_pos (tOf_pos R) hq
  have hy2 : y ^ 2 = tan R ^ 2 / 2 := by rw [hy, div_pow, h22]
  have htan : (1 + tan R ^ 2)⁻¹ = cos R ^ 2 := inv_one_add_tan_sq hcos.ne'
  have hsq : (tOf R / √(1 + sOf R ^ 2)) ^ 2 = cos R ^ 2 := by
    rw [div_pow, hqq, ← htan, hs, ht, hy2]
    have : (0 : ℝ) < 1 + tan R ^ 2 / 2 := by positivity
    field_simp
    ring
  have heq : tOf R / √(1 + sOf R ^ 2) = cos R := (sq_eq_sq₀ hA.le hcos.le).1 hsq
  rw [heq, arccos_cos h0.le (by linarith [pi_pos])]

/-- A packing of four regular spherical squares of circumradius `R`. -/
def Packing4At (R : ℝ) (Q : Fin 4 → RegSquare) : Prop := IsPacking4 (sOf R) (tOf R) Q

/-! ### Vertices and congruence -/

/-- Signs of vertex `k` (cyclic order): `(+,+), (−,+), (−,−), (+,−)`. -/
def sgn₁ : Fin 4 → ℝ := ![1, -1, -1, 1]
/-- See `sgn₁`. -/
def sgn₂ : Fin 4 → ℝ := ![1, 1, -1, -1]

lemma sgn₁_sq (k : Fin 4) : sgn₁ k ^ 2 = 1 := by fin_cases k <;> simp [sgn₁]
lemma sgn₂_sq (k : Fin 4) : sgn₂ k ^ 2 = 1 := by fin_cases k <;> simp [sgn₂]

/-- Vertex `k` of the square `Q` with parameters `(s, t)`, normalized:
    `(t c + s (±e₁ ± e₂)) / √(1 + s²)` (`SquaresN3.RegSquare.vertex` is the unnormalized vertex 0). -/
noncomputable def vert (s t : ℝ) (Q : RegSquare) (k : Fin 4) : Vec3 :=
  fun j => (t * Q.c j + s * (sgn₁ k * Q.e₁ j + sgn₂ k * Q.e₂ j)) / √(1 + s ^ 2)

/-- The vertices are unit vectors. -/
lemma vert_unit {s t : ℝ} (hst : s ^ 2 + t ^ 2 = 1) (Q : RegSquare) (k : Fin 4) :
    dot (vert s t Q k) (vert s t Q k) = 1 := by
  have a1 := Q.hc; have a2 := Q.h₁; have a3 := Q.h₂; have a4 := Q.hc₁; have a5 := Q.hc₂
  have a6 := Q.h₁₂
  have hq : 0 < 1 + s ^ 2 := by positivity
  have hqq : √(1 + s ^ 2) ^ 2 = 1 + s ^ 2 := sq_sqrt hq.le
  have h1 := sgn₁_sq k; have h2 := sgn₂_sq k
  have expand : dot (vert s t Q k) (vert s t Q k) =
      (t ^ 2 * dot Q.c Q.c + s ^ 2 * sgn₁ k ^ 2 * dot Q.e₁ Q.e₁ + s ^ 2 * sgn₂ k ^ 2 * dot Q.e₂ Q.e₂
        + 2 * t * s * sgn₁ k * dot Q.c Q.e₁ + 2 * t * s * sgn₂ k * dot Q.c Q.e₂
        + 2 * s ^ 2 * sgn₁ k * sgn₂ k * dot Q.e₁ Q.e₂) / √(1 + s ^ 2) ^ 2 := by
    unfold vert dot; field_simp; ring
  rw [expand, a1, a2, a3, a4, a5, a6, h1, h2, hqq, div_eq_one_iff_eq hq.ne']
  linear_combination hst

/-- Every vertex is at angular distance `circumradius s t` from the centre:
    `c · v_k = t / √(1 + s²)`. -/
lemma dot_c_vert (s t : ℝ) (Q : RegSquare) (k : Fin 4) :
    dot Q.c (vert s t Q k) = t / √(1 + s ^ 2) := by
  have a1 := Q.hc; have a4 := Q.hc₁; have a5 := Q.hc₂
  have expand : dot Q.c (vert s t Q k) =
      (t * dot Q.c Q.c + s * (sgn₁ k * dot Q.c Q.e₁ + sgn₂ k * dot Q.c Q.e₂)) / √(1 + s ^ 2) := by
    unfold vert dot; ring
  rw [expand, a1, a4, a5]; ring

/-- `Q` is carried onto the vertex array `V` by an isometry of ℝ³ fixing 0 (proper or not),
    a relabeling of the squares and a relabeling of each square's vertices. -/
def CongruentToVerts (s t : ℝ) (Q : Fin 4 → RegSquare) (V : Fin 4 → Fin 4 → Vec3) : Prop :=
  ∃ (L : Vec3 → Vec3) (_ : ∀ u w, dot (L u) (L w) = dot u w)
    (σ : Equiv.Perm (Fin 4)) (τ : Fin 4 → Equiv.Perm (Fin 4)),
    ∀ i k, V (σ i) (τ i k) = L (vert s t (Q i) k)

/-- `B` is the image of `A` under `L`, up to the eight symmetries of a square's frame: same centre, and
    `(B.e₁, B.e₂) = (ε₁ L A.e₁, ε₂ L A.e₂)` or `(ε₁ L A.e₂, ε₂ L A.e₁)` with signs `ε₁, ε₂ = ±1`. -/
def SameSquare (L : Vec3 → Vec3) (A B : RegSquare) : Prop :=
  B.c = L A.c ∧ ∃ ε₁ ε₂ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
    (((B.e₁ = fun j => ε₁ * L A.e₁ j) ∧ (B.e₂ = fun j => ε₂ * L A.e₂ j)) ∨
     ((B.e₁ = fun j => ε₁ * L A.e₂ j) ∧ (B.e₂ = fun j => ε₂ * L A.e₁ j)))

/-- `Q'` is congruent to `Q` as a configuration of frames: an isometry of ℝ³ fixing 0 (proper or not) and
    a relabeling of the squares carry each square of `Q` to the corresponding square of `Q'` (this does
    not depend on the radius). -/
def FrameCongruent (Q Q' : Fin 4 → RegSquare) : Prop :=
  ∃ (L : Vec3 → Vec3) (_ : ∀ u w, dot (L u) (L w) = dot u w) (σ : Equiv.Perm (Fin 4)),
    ∀ i, SameSquare L (Q i) (Q' (σ i))

/-- Relabeling the squares of a packing gives a packing. -/
lemma isPacking4_perm {s t : ℝ} {Q : Fin 4 → RegSquare} (hQ : IsPacking4 s t Q)
    (σ : Equiv.Perm (Fin 4)) : IsPacking4 s t (Q ∘ σ) := by
  intro i j hij x hi hj
  exact hQ (σ i) (σ j) (fun h => hij (σ.injective h)) x hi hj

end FourSqExact
