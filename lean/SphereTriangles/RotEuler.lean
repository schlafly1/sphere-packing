/-
  PairFrame, part 1: rotations are linear, disjointness is rotation-invariant in both directions,
  and every rotation is rotZ a ∘ rotY d ∘ rotZ b with cos d = ⟨Q e₂, e₂⟩ (ZYZ Euler angles).
-/
import SphereTriangles.PoseCell
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace SphereTriangles
open SphericalTriangle

def ev (k : Fin 3) : Vec3 := fun i => if i = k then 1 else 0

lemma dot_ev (x : Vec3) (k : Fin 3) : dot x (ev k) = x k := by
  fin_cases k <;> simp [dot, ev]

lemma dot_ev_ev (k l : Fin 3) : dot (ev k) (ev l) = if k = l then 1 else 0 := by
  rw [dot_ev]; simp [ev, eq_comm]

namespace Rot

/-- Rotations are linear: Q x = Σ x_k Q e_k. -/
theorem app_eq (Q : Rot) (x : Vec3) (i : Fin 3) :
    Q.app x i = x 0 * Q.app (ev 0) i + x 1 * Q.app (ev 1) i + x 2 * Q.app (ev 2) i := by
  let F : Matrix (Fin 3) (Fin 3) ℝ := fun k j => Q.app (ev k) j
  have h1 : F * F.transpose = 1 := by
    ext k l
    have := Q.dot_app (ev k) (ev l)
    rw [dot_ev_ev] at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply, F]
    rw [← this]; simp [dot]
  have h2 : F.transpose * F = 1 := Matrix.mul_eq_one_comm.1 h1
  have hy : ∀ k, dot (Q.app (ev k)) (Q.app x) = x k := by
    intro k; rw [Q.dot_app, dot_comm_basic, dot_ev]
  have := congrFun (congrFun h2 i)
  have key : Q.app x i = ∑ j, (F.transpose * F) i j * Q.app x j := by
    rw [h2]; simp [Matrix.one_apply]
  rw [key]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, F]
  have e0 := hy 0; have e1 := hy 1; have e2 := hy 2
  simp only [dot] at e0 e1 e2
  linear_combination Q.app (ev 0) i * e0 + Q.app (ev 1) i * e1 + Q.app (ev 2) i * e2
where
  dot_comm_basic : ∀ u v : Vec3, dot u v = dot v u := fun u v => by unfold dot; ring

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
  have hz : Complex.abs z = Real.sin (Real.arccos (u 2)) := by
    rw [Real.sin_arccos, Complex.abs_apply, Complex.normSq_mk]
    congr 1; nlinarith
  refine ⟨Complex.arg z, Real.arccos (u 2), Real.arccos_nonneg _, Real.arccos_le_pi _, ?_, ?_,
    (Real.cos_arccos h2.1 h2.2).symm⟩
  · rw [← hz, Complex.abs_mul_cos_arg]
  · rw [← hz, Complex.abs_mul_sin_arg]

lemma unit_circle (g0 g1 : ℝ) (h : g0 ^ 2 + g1 ^ 2 = 1) : ∃ b, g0 = Real.cos b ∧ g1 = Real.sin b := by
  let z : ℂ := ⟨g0, g1⟩
  have hz : Complex.abs z = 1 := by
    rw [Complex.abs_apply, Complex.normSq_mk]; rw [show g0 * g0 + g1 * g1 = 1 by nlinarith]; simp
  refine ⟨Complex.arg z, ?_, ?_⟩
  · have := Complex.abs_mul_cos_arg z; rw [hz, one_mul] at this; exact this.symm
  · have := Complex.abs_mul_sin_arg z; rw [hz, one_mul] at this; exact this.symm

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
  rw [← this, rotY_inv' d, rotZ_inv' a]
where
  rotY_inv' (d : ℝ) (y : Vec3) : (rotY d).app ((rotY (-d)).app y) = y := by
    have := rotY_inv (-d) y; rwa [neg_neg] at this
  rotZ_inv' (a : ℝ) (y : Vec3) : (rotZ a).app ((rotZ (-a)).app y) = y := by
    have := rotZ_inv (-a) y; rwa [neg_neg] at this

end SphereTriangles
