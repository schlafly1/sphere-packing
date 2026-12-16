/- Vendored from schlafly1/sphere-packing lean/SphereTriangles/PoseCell.lean at commit 7cac3e1
   (ported from Lean v4.35.0-rc2 with the module system to v4.36.0 without it: removed
   'module', 'public meta import' and '@[expose] public section'; 'public import' -> 'import';
   imports renamed SphereTriangles.* -> N6.SphereTriangles.*). Otherwise unchanged. -/
/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  hRed box replay, Layer B: rotations, overlap invariance, and the ε-cell pose lemma.

  * `Rot`: a linear map of ℝ³ preserving `dot` and `cross` (i.e. an element of SO(3)).
  * `Rot.not_disjoint`: overlap of interiors is preserved by any rotation (so relative-pose atoms
    certify absolute poses).
  * `rotZ`, `rotY`: concrete rotations; `rotZ_dist_sq`: moving the angle by `δ` moves a point by
    Euclidean distance² ≤ δ²·(x₀²+x₁²) (the `sinR·w` term of the exporter's cell radius).
-/

import N6.SphereTriangles.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds



namespace SphereTriangles
open SphericalTriangle

/-- A rotation of ℝ³: a map preserving the dot product and the cross product. -/
structure Rot where
  app : Vec3 → Vec3
  dot_app : ∀ x y, dot (app x) (app y) = dot x y
  cross_app : ∀ x y, cross (app x) (app y) = app (cross x y)

namespace Rot

/-- The image of a spherical triangle under a rotation. -/
def tri (Q : Rot) (T : SphericalTriangle) : SphericalTriangle where
  v k := Q.app (T.v k)
  unit_vertices k := by rw [Q.dot_app]; exact T.unit_vertices k
  pos_oriented := by
    show dot (cross (Q.app (T.v 0)) (Q.app (T.v 1))) (Q.app (T.v 2)) > 0
    rw [Q.cross_app, Q.dot_app]; exact T.pos_oriented

lemma edgeNormal_tri (Q : Rot) (T : SphericalTriangle) (k : Fin 3) :
    (Q.tri T).edgeNormal k = Q.app (T.edgeNormal k) := by
  fin_cases k <;> simp [edgeNormal_zero, edgeNormal_one, edgeNormal_two, tri, Q.cross_app]

lemma mem_openInterior (Q : Rot) {T : SphericalTriangle} {x : Vec3} (hx : x ∈ T.openInterior) :
    Q.app x ∈ (Q.tri T).openInterior := by
  refine ⟨?_, fun k => ?_⟩
  · show dot (Q.app x) (Q.app x) = 1
    rw [Q.dot_app]; exact hx.1
  · rw [edgeNormal_tri, Q.dot_app]; exact hx.2 k

/-- Overlap of interiors is invariant under rotation. -/
theorem not_disjoint (Q : Rot) {T₁ T₂ : SphericalTriangle} (h : ¬ DisjointInteriors T₁ T₂) :
    ¬ DisjointInteriors (Q.tri T₁) (Q.tri T₂) := by
  intro hd
  apply h
  rw [DisjointInteriors, Set.disjoint_left] at hd ⊢
  intro x h1 h2
  exact hd (Q.mem_openInterior h1) (Q.mem_openInterior h2)

/-- Composition of rotations. -/
def comp (Q R : Rot) : Rot where
  app x := Q.app (R.app x)
  dot_app x y := by rw [Q.dot_app, R.dot_app]
  cross_app x y := by rw [Q.cross_app, R.cross_app]

end Rot

/-- Rotation about the z-axis by angle `t`. -/
noncomputable def rotZ (t : ℝ) : Rot where
  app x := ![Real.cos t * x 0 - Real.sin t * x 1, Real.sin t * x 0 + Real.cos t * x 1, x 2]
  dot_app x y := by
    simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    linear_combination (x 0 * y 0 + x 1 * y 1) * Real.sin_sq_add_cos_sq t
  cross_app x y := by
    funext i; fin_cases i <;>
    simp only [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first | ring1 | linear_combination (x 0 * y 1 - x 1 * y 0) * Real.sin_sq_add_cos_sq t

/-- Rotation about the y-axis by angle `t`. -/
noncomputable def rotY (t : ℝ) : Rot where
  app x := ![Real.cos t * x 0 + Real.sin t * x 2, x 1, - Real.sin t * x 0 + Real.cos t * x 2]
  dot_app x y := by
    simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    linear_combination (x 0 * y 0 + x 2 * y 2) * Real.sin_sq_add_cos_sq t
  cross_app x y := by
    funext i; fin_cases i <;>
    simp only [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first | ring1 | linear_combination (x 2 * y 0 - x 0 * y 2) * Real.sin_sq_add_cos_sq t

/-- ε-cell pose lemma (z-rotations): changing the angle by `a - b` moves `x` by squared Euclidean
    distance at most `(a-b)²·(x₀²+x₁²)`. -/
theorem rotZ_dist_sq (a b : ℝ) (x : Vec3) :
    let d : Vec3 := fun i => (rotZ a).app x i - (rotZ b).app x i
    dot d d ≤ (a - b) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
  intro d
  have key : dot d d = 2 * (1 - Real.cos (a - b)) * (x 0 ^ 2 + x 1 ^ 2) := by
    simp only [d, dot, rotZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Real.cos_sub]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * (Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b)
  rw [key]
  have hc : 1 - (a - b) ^ 2 / 2 ≤ Real.cos (a - b) := Real.one_sub_sq_div_two_le_cos
  have hx : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
  nlinarith

end SphereTriangles
