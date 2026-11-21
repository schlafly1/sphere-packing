/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 3: rotation perturbation. A rotation is ε-close to another when it moves every
  unit vector by at most ε (spherical distance). Closeness adds under composition
  (`close_comp`), and inverting both rotations keeps it (`close_inv`). The horizontal part
  (first two coordinates) of a unit vector moves by at most the spherical distance (`horiz_le`),
  which feeds `azimuth_chord`.
-/
module

public import SphereTriangles.RotEuler
public meta import SphereTriangles.RotEuler
public import SphereTriangles.FarCoords
public meta import SphereTriangles.FarCoords


@[expose] public section

namespace SphereTriangles.Far
open SphereTriangles

def Close (Q Q' : Rot) (ε : ℝ) : Prop := ∀ x : Vec3, dot x x = 1 → sdist (Q.app x) (Q'.app x) ≤ ε

lemma sdist_rot (Q : Rot) (x y : Vec3) : sdist (Q.app x) (Q.app y) = sdist x y := by
  unfold sdist; rw [Q.dot_app]

lemma unit_rot (Q : Rot) {x : Vec3} (hx : dot x x = 1) : dot (Q.app x) (Q.app x) = 1 := by
  rw [Q.dot_app]; exact hx

theorem close_comp {Q Q' R R' : Rot} {ε δ : ℝ} (hQ : Close Q Q' ε) (hR : Close R R' δ) :
    Close (Q.comp R) (Q'.comp R') (ε + δ) := by
  intro x hx
  show sdist (Q.app (R.app x)) (Q'.app (R'.app x)) ≤ ε + δ
  have u1 := unit_rot Q (unit_rot R hx)
  have u2 := unit_rot Q' (unit_rot R hx)
  have u3 := unit_rot Q' (unit_rot R' hx)
  have t := sdist_triangle u1 u2 u3
  have h1 := hQ (R.app x) (unit_rot R hx)
  have h2 : sdist (Q'.app (R.app x)) (Q'.app (R'.app x)) ≤ δ := by rw [sdist_rot]; exact hR x hx
  linarith

/-- If Q, Q' have two-sided inverses and are ε-close, so are the inverses. -/
theorem close_inv {Q Q' Qi Qi' : Rot} {ε : ℝ} (h : Close Q Q' ε)
    (hl : ∀ x, Qi.app (Q.app x) = x) (hr : ∀ x, Q.app (Qi.app x) = x)
    (hl' : ∀ x, Qi'.app (Q'.app x) = x) (hr' : ∀ x, Q'.app (Qi'.app x) = x) : Close Qi Qi' ε := by
  intro y hy
  have hx : dot (Qi'.app y) (Qi'.app y) = 1 := unit_rot Qi' hy
  have e : sdist (Qi.app y) (Qi'.app y) =
      sdist (Qi.app (Q'.app (Qi'.app y))) (Qi.app (Q.app (Qi'.app y))) := by rw [hr', hl]
  rw [e, sdist_rot, sdist_comm]; exact h _ hx

/-- Horizontal displacement is at most the spherical distance. -/
theorem horiz_le {u v : Vec3} (hu : dot u u = 1) (hv : dot v v = 1) :
    Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) ≤ sdist u v := by
  have hm := dot_mem hu hv
  have h0 : 0 ≤ sdist u v := Real.arccos_nonneg _
  rw [Real.sqrt_le_left h0]
  have hc : Real.cos (sdist u v) = dot u v := Real.cos_arccos hm.1 hm.2
  have := Real.one_sub_sq_div_two_le_cos (x := sdist u v)
  simp only [dot] at hu hv hc
  nlinarith [sq_nonneg (u 2 - v 2)]

end SphereTriangles.Far
