/- Vendored from schlafly1/sphere-packing lean/SphereTriangles/RotEuler.lean at commit 7cac3e1
   (ported from Lean v4.35.0-rc2 with the module system to v4.36.0 without it: removed
   'module', 'public meta import' and '@[expose] public section'; 'public import' -> 'import';
   imports renamed SphereTriangles.* -> N6.SphereTriangles.*). Otherwise unchanged. -/
/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  PairFrame, part 1: rotations are linear, disjointness is rotation-invariant in both directions,
  and every rotation is rotZ a ∘ rotY d ∘ rotZ b with cos d = ⟨Q e₂, e₂⟩ (ZYZ Euler angles).
-/

import N6.SphereTriangles.PoseCell
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Norm



namespace SphereTriangles
open SphericalTriangle

def ev (k : Fin 3) : Vec3 := fun i => if i = k then 1 else 0

lemma dot_ev (x : Vec3) (k : Fin 3) : dot x (ev k) = x k := by
  fin_cases k <;> simp [dot, ev]

lemma dot_ev_ev (k l : Fin 3) : dot (ev k) (ev l) = if k = l then 1 else 0 := by
  rw [dot_ev]; simp [ev, eq_comm]

namespace Rot

/-- Rotations are linear: Q x = Σ x_k Q e_k.

    The images `b k = Q e_k` are an orthonormal basis, and `⟨b k, Q x⟩ = x k`, so
    `Q x` is the reconstruction `Σ x_k b k`. The residual of that reconstruction has
    squared length zero, hence is the zero vector. -/
theorem app_eq (Q : Rot) (x : Vec3) (i : Fin 3) :
    Q.app x i = x 0 * Q.app (ev 0) i + x 1 * Q.app (ev 1) i + x 2 * Q.app (ev 2) i := by
  have dot_comm_basic : ∀ u v : Vec3, dot u v = dot v u := fun u v => by unfold dot; ring
  let b : Fin 3 → Vec3 := fun k => Q.app (ev k)
  have hb : ∀ k l, dot (b k) (b l) = if k = l then 1 else 0 := by
    intro k l
    simp only [b, Q.dot_app, dot_ev_ev]
  have hy : ∀ k, dot (b k) (Q.app x) = x k := by
    intro k
    simp only [b]
    rw [Q.dot_app, dot_comm_basic, dot_ev]
  have hyy : dot (Q.app x) (Q.app x) = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [Q.dot_app]
    simp only [dot]
    ring
  let s : Vec3 := fun j => x 0 * b 0 j + x 1 * b 1 j + x 2 * b 2 j
  have hsx : dot (Q.app x) s = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    have hlin : dot (Q.app x) s =
        x 0 * dot (Q.app x) (b 0) + x 1 * dot (Q.app x) (b 1) + x 2 * dot (Q.app x) (b 2) := by
      simp only [s, dot]; ring
    have h0 : dot (Q.app x) (b 0) = x 0 := by rw [dot_comm_basic]; exact hy 0
    have h1 : dot (Q.app x) (b 1) = x 1 := by rw [dot_comm_basic]; exact hy 1
    have h2 : dot (Q.app x) (b 2) = x 2 := by rw [dot_comm_basic]; exact hy 2
    rw [hlin, h0, h1, h2]
    ring
  have hss : dot s s = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    have hexp : dot s s =
        x 0 * x 0 * dot (b 0) (b 0) + x 1 * x 1 * dot (b 1) (b 1) + x 2 * x 2 * dot (b 2) (b 2) +
        (x 0 * x 1 + x 1 * x 0) * dot (b 0) (b 1) +
        (x 0 * x 2 + x 2 * x 0) * dot (b 0) (b 2) +
        (x 1 * x 2 + x 2 * x 1) * dot (b 1) (b 2) := by
      simp only [s, dot]; ring
    rw [hexp, hb 0 0, hb 1 1, hb 2 2, hb 0 1, hb 0 2, hb 1 2]
    norm_num
    ring
  let r : Vec3 := fun j => Q.app x j - s j
  have hrr : dot r r = 0 := by
    have hexp : dot r r = dot (Q.app x) (Q.app x) - 2 * dot (Q.app x) s + dot s s := by
      simp only [r, dot]; ring
    rw [hexp, hyy, hsx, hss]
    ring
  have hsq : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 = 0 := by
    rw [dot] at hrr
    simpa [pow_two] using hrr
  -- Abstract the components so `nlinarith` does not unfold the rotation.
  set r0 : ℝ := r 0
  set r1 : ℝ := r 1
  set r2 : ℝ := r 2
  have hzero : r0 = 0 ∧ r1 = 0 ∧ r2 = 0 := by
    have h0 : r0 ^ 2 = 0 := by nlinarith [sq_nonneg r1, sq_nonneg r2, hsq]
    have h1 : r1 ^ 2 = 0 := by nlinarith [sq_nonneg r0, sq_nonneg r2, hsq]
    have h2 : r2 ^ 2 = 0 := by nlinarith [sq_nonneg r0, sq_nonneg r1, hsq]
    exact ⟨sq_eq_zero_iff.mp h0, sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2⟩
  fin_cases i
  · exact sub_eq_zero.mp (by simpa [r, s, b] using hzero.1)
  · exact sub_eq_zero.mp (by simpa [r, s, b] using hzero.2.1)
  · exact sub_eq_zero.mp (by simpa [r, s, b] using hzero.2.2)

lemma tri_tri_inv (Q Q' : Rot) (h : ∀ x, Q'.app (Q.app x) = x) (T : SphericalTriangle) :
    Q'.tri (Q.tri T) = T := by
  cases T; simp only [tri, h]

/-- Disjointness of interiors is invariant under a rotation with a left inverse. -/
theorem disjoint_iff (Q Q' : Rot) (h : ∀ x, Q'.app (Q.app x) = x) (A B : SphericalTriangle) :
    DisjointInteriors (Q.tri A) (Q.tri B) ↔ DisjointInteriors A B := by
  constructor
  · intro hd; by_contra hn; exact Q.not_disjoint hn hd
  · intro hd; by_contra hn
    have := Q'.not_disjoint hn
    rw [tri_tri_inv Q Q' h, tri_tri_inv Q Q' h] at this
    exact this hd

end Rot

lemma rotZ_inv (a : ℝ) (x : Vec3) : (rotZ (-a)).app ((rotZ a).app x) = x := by
  funext i; fin_cases i <;>
  simp [rotZ, Real.cos_neg, Real.sin_neg] <;>
  first | linear_combination x 0 * Real.sin_sq_add_cos_sq a | linear_combination x 1 * Real.sin_sq_add_cos_sq a | linear_combination x 2 * Real.sin_sq_add_cos_sq a | rfl

lemma rotY_inv (a : ℝ) (x : Vec3) : (rotY (-a)).app ((rotY a).app x) = x := by
  funext i; fin_cases i <;>
  simp [rotY, Real.cos_neg, Real.sin_neg] <;>
  first | linear_combination x 0 * Real.sin_sq_add_cos_sq a | linear_combination x 1 * Real.sin_sq_add_cos_sq a | linear_combination x 2 * Real.sin_sq_add_cos_sq a | rfl

lemma polar (u : Vec3) (hu : dot u u = 1) : ∃ a d : ℝ, 0 ≤ d ∧ d ≤ Real.pi ∧
    u 0 = Real.sin d * Real.cos a ∧ u 1 = Real.sin d * Real.sin a ∧ u 2 = Real.cos d := by
  simp only [dot] at hu
  have h2 : -1 ≤ u 2 ∧ u 2 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  let z : ℂ := ⟨u 0, u 1⟩
  have hz : ‖z‖ = Real.sin (Real.arccos (u 2)) := by
    rw [Real.sin_arccos, Complex.norm_def, Complex.normSq_mk]
    congr 1; nlinarith
  refine ⟨Complex.arg z, Real.arccos (u 2), Real.arccos_nonneg _, Real.arccos_le_pi _, ?_, ?_,
    (Real.cos_arccos h2.1 h2.2).symm⟩
  · rw [← hz, Complex.norm_mul_cos_arg]
  · rw [← hz, Complex.norm_mul_sin_arg]

lemma unit_circle (g0 g1 : ℝ) (h : g0 ^ 2 + g1 ^ 2 = 1) : ∃ b, g0 = Real.cos b ∧ g1 = Real.sin b := by
  let z : ℂ := ⟨g0, g1⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    rw [show g0 * g0 + g1 * g1 = 1 by nlinarith]
    simp
  refine ⟨Complex.arg z, ?_, ?_⟩
  · have := Complex.norm_mul_cos_arg z; rw [hz, one_mul] at this; exact this.symm
  · have := Complex.norm_mul_sin_arg z; rw [hz, one_mul] at this; exact this.symm

lemma euler_rotZ_inv' (a : ℝ) (y : Vec3) : (rotZ a).app ((rotZ (-a)).app y) = y := by
  have := rotZ_inv (-a) y; rwa [neg_neg] at this

lemma euler_rotY_inv' (d : ℝ) (y : Vec3) : (rotY d).app ((rotY (-d)).app y) = y := by
  have := rotY_inv (-d) y; rwa [neg_neg] at this

/-- ZYZ Euler decomposition of a rotation. -/
theorem euler (Q : Rot) : ∃ a d b : ℝ, 0 ≤ d ∧ d ≤ Real.pi ∧ Real.cos d = Q.app (ev 2) 2 ∧
    ∀ x, Q.app x = (rotZ a).app ((rotY d).app ((rotZ b).app x)) := by
  have hu : dot (Q.app (ev 2)) (Q.app (ev 2)) = 1 := by rw [Q.dot_app]; simp [dot, ev]
  obtain ⟨a, d, d0, d1, u0, u1, u2⟩ := polar _ hu
  let P : Rot := (rotY (-d)).comp ((rotZ (-a)).comp Q)
  have hPa : ∀ x, P.app x = (rotY (-d)).app ((rotZ (-a)).app (Q.app x)) := fun x => rfl
  have hP2 : P.app (ev 2) = ev 2 := by
    rw [hPa]; funext i; fin_cases i <;>
      simp [rotZ, rotY, ev, Real.cos_neg, Real.sin_neg, u0, u1, u2]
    · linear_combination Real.cos d * Real.sin d * Real.sin_sq_add_cos_sq a
    · ring
    · linear_combination Real.sin d ^ 2 * Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq d
  set g := P.app (ev 0) with hg
  have gg : dot g g = 1 := by rw [hg, P.dot_app]; simp [dot, ev]
  have g2 : g 2 = 0 := by
    have := P.dot_app (ev 0) (ev 2); rw [hP2, ← hg, dot_ev] at this; simpa [dot, ev] using this
  obtain ⟨b, gb0, gb1⟩ := unit_circle (g 0) (g 1) (by simp only [dot, g2] at gg; nlinarith)
  have e1 : ev 1 = cross (ev 2) (ev 0) := by funext i; fin_cases i <;> simp [cross, ev]
  have hP1 : P.app (ev 1) = cross (ev 2) g := by rw [e1, ← P.cross_app, hP2]
  have hPx : ∀ x, P.app x = (rotZ b).app x := by
    intro x; funext i
    rw [Rot.app_eq P x i, ← hg, hP1, hP2]
    fin_cases i <;> simp [rotZ, cross, ev, gb0, gb1, g2] <;> ring
  refine ⟨a, d, b, d0, d1, u2.symm, fun x => ?_⟩
  have := hPx x
  rw [hPa] at this
  rw [← this, euler_rotY_inv' d, euler_rotZ_inv' a]

end SphereTriangles
