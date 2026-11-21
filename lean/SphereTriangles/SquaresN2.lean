/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  N = 2 regular spherical squares, including the degenerate inradius π/2.

  `RegSquare` allows `t = cos r = 0` and `s = sin r = 1`.  In that case every
  edge normal equals the center, so the open square is the open cone
  `{x | c · x > 0}`, i.e. the open hemisphere about `c`.  The circumradius
  formula `cos² R = t²/(1+s²)` is then 0, so `R = π/2`.  This is the square
  analogue of the angle-π triangular hemisphere.  The square parameter is the
  circumradius, not an angle of 180°.

  The tangent frame does not appear in the normals when `t = 0`, so it does
  not affect the open square.
-/
module

public import SphereTriangles.SquaresN3
public meta import SphereTriangles.SquaresN3


@[expose] public section

namespace SphereTriangles
namespace SquaresN2

open SquaresN3

lemma dot_comm (u v : Vec3) : dot u v = dot v u := by unfold dot; ring_nf

def negVec (u : Vec3) : Vec3 := fun j => -u j

lemma vec_eq_zero_of_dot (x : Vec3) (h : dot x x = 0) : x = fun _ => 0 := by
  have h0 : x 0 = 0 := by unfold dot at h; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h1 : x 1 = 0 := by unfold dot at h; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by unfold dot at h; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  funext j; fin_cases j <;> assumption

/-- At `t = 0`, `s = 1` every edge normal equals the center. -/
theorem n2_hemisphere_interior (Q : RegSquare) :
    Q.interior 1 0 = {x | 0 < dot Q.c x} := by
  ext x
  constructor
  · intro hx
    have h0 := hx 0
    simp only [normal_0, normal_1, normal_2, normal_3, RegSquare.interior] at h0
    have : dot (fun j => (1 : ℝ) * Q.c j + (0 : ℝ) * Q.e₁ j) x = dot Q.c x := by
      unfold dot; ring_nf
    rw [this] at h0
    exact h0
  · intro hx k
    fin_cases k <;> simp [normal_0, normal_1, normal_2, normal_3, dot] <;> exact hx

/-- The open square ignores the tangent frame when `t = 0`. -/
theorem n2_frame_irrelevant (A B : RegSquare) (hc : A.c = B.c) :
    A.interior 1 0 = B.interior 1 0 := by
  rw [n2_hemisphere_interior A, n2_hemisphere_interior B, hc]

theorem n2_cos_sq_zero_iff {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1) :
    t ^ 2 / (1 + s ^ 2) = 0 ↔ t = 0 := by
  have hden : 0 < 1 + s ^ 2 := by nlinarith
  constructor
  · intro h
    have hden0 : 1 + s ^ 2 ≠ 0 := ne_of_gt hden
    have : t ^ 2 = t ^ 2 / (1 + s ^ 2) * (1 + s ^ 2) := by field_simp [hden0]
    rw [h, zero_mul] at this
    nlinarith
  · intro h
    simp [h]

/-- Two open hemispheres are disjoint if and only if the centers are antipodal. -/
theorem n2_squares_antipodal (A B : RegSquare)
    (hdisj : ∀ x, x ∈ A.interior 1 0 → x ∉ B.interior 1 0) :
    B.c = negVec A.c := by
  rw [n2_hemisphere_interior A, n2_hemisphere_interior B] at hdisj
  by_contra hne
  have hdot : -1 < dot A.c B.c := by
    have hnn : 0 ≤ dot (fun j => A.c j + B.c j) (fun j => A.c j + B.c j) := by
      unfold dot; beta_reduce; nlinarith
    have hexp : dot (fun j => A.c j + B.c j) (fun j => A.c j + B.c j) =
        dot A.c A.c + dot B.c B.c + 2 * dot A.c B.c := by
      unfold dot; beta_reduce; ring_nf
    rw [hexp, A.hc, B.hc] at hnn
    have hge : -1 ≤ dot A.c B.c := by linarith
    have hne' : dot A.c B.c ≠ -1 := by
      intro heq
      have hsum : dot (fun j => A.c j + B.c j) (fun j => A.c j + B.c j) = 0 := by
        have hexp' : dot (fun j => A.c j + B.c j) (fun j => A.c j + B.c j) =
            dot A.c A.c + dot B.c B.c + 2 * dot A.c B.c := by
          unfold dot; beta_reduce; ring_nf
        rw [hexp', A.hc, B.hc, heq]; norm_num
      have hz := vec_eq_zero_of_dot _ hsum
      apply hne
      funext j
      have := congr_fun hz j
      simp only [negVec] at *
      linarith
    exact lt_of_le_of_ne hge (Ne.symm hne')
  let w : Vec3 := fun j => A.c j + B.c j
  have hw : 0 < dot w w := by
    have : dot w w = dot A.c A.c + dot B.c B.c + 2 * dot A.c B.c := by
      simp only [w]; unfold dot; beta_reduce; ring_nf
    rw [this, A.hc, B.hc]
    linarith
  have hAw : 0 < dot A.c w := by
    have : dot A.c w = dot A.c A.c + dot A.c B.c := by
      simp only [w]; unfold dot; beta_reduce; ring_nf
    rw [this, A.hc]
    linarith
  have hBw : 0 < dot B.c w := by
    have : dot B.c w = 1 + dot A.c B.c := by
      simp only [w]; unfold dot; beta_reduce; ring_nf
      have hB := B.hc
      unfold dot at hB
      nlinarith
    linarith [hdot]
  exact hdisj w hAw hBw

def northSquare : RegSquare where
  c := ![0, 0, 1]
  e₁ := ![1, 0, 0]
  e₂ := ![0, 1, 0]
  hc := by simp [dot]
  h₁ := by simp [dot]
  h₂ := by simp [dot]
  hc₁ := by simp [dot]
  hc₂ := by simp [dot]
  h₁₂ := by simp [dot]

def southSquare : RegSquare where
  c := ![0, 0, -1]
  e₁ := ![1, 0, 0]
  e₂ := ![0, -1, 0]
  hc := by simp [dot]
  h₁ := by simp [dot]
  h₂ := by simp [dot]
  hc₁ := by simp [dot]
  hc₂ := by simp [dot]
  h₁₂ := by simp [dot]

theorem n2_squares_attained :
    (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 ∧
    (0 : ℝ) ^ 2 / (1 + (1 : ℝ) ^ 2) = 0 ∧
    (∀ x, x ∈ northSquare.interior 1 0 → x ∉ southSquare.interior 1 0) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro x hx hs
  rw [n2_hemisphere_interior northSquare] at hx
  rw [n2_hemisphere_interior southSquare] at hs
  simp [northSquare, southSquare, dot] at hx hs
  linarith

/-- **N = 2 squares.** In the model `0 ≤ t = cos r`, `cos² R = t²/(1+s²)` vanishes
    exactly at `t = 0`, where each square is a hemisphere.  Two such squares pack
    if and only if the centers are antipodal, and the coordinate pair attains it.
    The frames are not determined. -/
theorem n2_squares_hemispheres {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hst : s ^ 2 + t ^ 2 = 1) (A B : RegSquare)
    (hdisj : ∀ x, x ∈ A.interior 1 0 → x ∉ B.interior 1 0)
    (ht0 : t = 0) (hs1 : s = 1) :
    B.c = negVec A.c := by
  have hswap : A.interior s t = A.interior 1 0 := by rw [ht0, hs1]
  have hswapB : B.interior s t = B.interior 1 0 := by rw [ht0, hs1]
  exact n2_squares_antipodal A B (by simpa [hswap, hswapB] using hdisj)

/-- Opposite open hemispheres, with antipodal centers, pack at inradius cosine `0`. -/
theorem n2_squares_hemisphere_packing :
    ∃ A B : RegSquare,
      (∀ x, x ∈ A.interior 1 0 → x ∉ B.interior 1 0) ∧ B.c = negVec A.c := by
  refine ⟨northSquare, southSquare, n2_squares_attained.2.2, ?_⟩
  exact n2_squares_antipodal northSquare southSquare n2_squares_attained.2.2

end SquaresN2
end SphereTriangles
