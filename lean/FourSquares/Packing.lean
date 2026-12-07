/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Four squares, part 2: packings of four regular spherical squares, and shrinking.

  The square model is `SphereTriangles.SquaresN3.RegSquare`: a centre `c` and an orthonormal
  tangent frame `e₁, e₂`, with open interior `{x | t |x·eᵢ| < s (x·c)}` for the inradius
  parameters `s = sin r`, `t = cos r`.  The circumradius satisfies `cos² R = t² / (1 + s²)`
  (`SquaresN3.vertex_cos_sq`), equivalently `tan R = √2 tan r = √2 s / t`.

  * `interior_mono`: a square with a smaller inradius ratio `s'/t' ≤ s/t` and the same centre
    and frame lies inside the larger one.
  * `IsPacking4.shrink`: shrinking every square about its centre keeps a packing a packing.
    This is the monotonicity lemma of the four-squares argument, and it is proved here.
-/
module

public import SphereTriangles.SquaresN3
public meta import SphereTriangles.SquaresN3


@[expose] public section

namespace FourSquares

open SphereTriangles SquaresN3

/-- Four regular spherical squares with inradius parameters `(s, t)` and pairwise disjoint open
    interiors (the same convention as `SquaresN3.n3_squares_bound`). -/
def IsPacking4 (s t : ℝ) (Q : Fin 4 → RegSquare) : Prop :=
  ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t

/-- The scalar core of `interior_mono`: if `s' a ± t' b > 0` and `s' t ≤ s t'`, then
    `s a ± t b > 0`. -/
lemma pair_pos {s t s' t' a b : ℝ} (hs : 0 < s) (hs' : 0 < s') (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (h : s' * t ≤ s * t') (h1 : 0 < s' * a + t' * b) (h2 : 0 < s' * a + (-t') * b) :
    0 < s * a + t * b ∧ 0 < s * a + (-t) * b := by
  have ha : 0 < a := by
    have : 0 < 2 * (s' * a) := by linarith
    have : 0 < s' * a := by linarith
    exact pos_of_mul_pos_right this hs'.le
  rcases ht'.lt_or_eq with ht'p | ht'0
  · -- t' > 0:  t' (s a ± t b) = t (s' a ± t' b) + (s t' - s' t) a
    have hd : 0 ≤ s * t' - s' * t := by linarith
    have e1 : t' * (s * a + t * b) = t * (s' * a + t' * b) + (s * t' - s' * t) * a := by ring
    have e2 : t' * (s * a + (-t) * b) = t * (s' * a + (-t') * b) + (s * t' - s' * t) * a := by
      ring
    rcases ht.lt_or_eq with htp | ht0
    · have p1 : 0 < t' * (s * a + t * b) := by
        rw [e1]; have := mul_pos htp h1; have := mul_nonneg hd ha.le; linarith
      have p2 : 0 < t' * (s * a + (-t) * b) := by
        rw [e2]; have := mul_pos htp h2; have := mul_nonneg hd ha.le; linarith
      exact ⟨pos_of_mul_pos_right p1 ht'.le, pos_of_mul_pos_right p2 ht'.le⟩
    · subst ht0
      have : 0 < s * a := mul_pos hs ha
      constructor <;> linarith
  · -- t' = 0 forces t = 0
    subst ht'0
    have ht0 : t = 0 := by
      have : s' * t ≤ 0 := by linarith
      have : t ≤ 0 := by
        by_contra hc; push_neg at hc; have := mul_pos hs' hc; linarith
      linarith
    subst ht0
    have : 0 < s * a := mul_pos hs ha
    constructor <;> linarith

/-- **Shrinking a square.** With the same centre and frame, the square with inradius ratio
    `s'/t'` lies inside the square with ratio `s/t` whenever `s' t ≤ s t'`. -/
theorem interior_mono {s t s' t' : ℝ} (hs : 0 < s) (hs' : 0 < s') (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (h : s' * t ≤ s * t') (Q : RegSquare) : Q.interior s' t' ⊆ Q.interior s t := by
  intro x hx
  have hx' : ∀ k, 0 < dot (Q.normal s' t' k) x := hx
  have h0 := hx' 0
  have h1 := hx' 1
  have h2 := hx' 2
  have h3 := hx' 3
  simp only [normal_0, normal_1, normal_2, normal_3, dot_lin] at h0 h1 h2 h3
  have k1 := pair_pos hs hs' ht ht' h h0 h1
  have k2 := pair_pos hs hs' ht ht' h h2 h3
  show ∀ k, 0 < dot (Q.normal s t k) x
  intro k
  match k with
  | 0 => simp only [normal_0, dot_lin]; exact k1.1
  | 1 => simp only [normal_1, dot_lin]; exact k1.2
  | 2 => simp only [normal_2, dot_lin]; exact k2.1
  | 3 => simp only [normal_3, dot_lin]; exact k2.2

/-- **Monotonicity.** Shrinking all four squares about their centres preserves a packing. -/
theorem IsPacking4.shrink {s t s' t' : ℝ} (hs : 0 < s) (hs' : 0 < s') (ht : 0 ≤ t)
    (ht' : 0 ≤ t') (h : s' * t ≤ s * t') {Q : Fin 4 → RegSquare} (hQ : IsPacking4 s t Q) :
    IsPacking4 s' t' Q := by
  intro i j hij x hxi hxj
  exact hQ i j hij x (interior_mono hs hs' ht ht' h (Q i) hxi)
    (interior_mono hs hs' ht ht' h (Q j) hxj)

/-- The circumradius of a regular square with inradius parameters `(s, t)`, `t ≥ 0`:
    `cos R = t / √(1 + s²)` (`SquaresN3.vertex_cos_sq`). -/
noncomputable def circumradius (s t : ℝ) : ℝ := Real.arccos (t / Real.sqrt (1 + s ^ 2))

end FourSquares
