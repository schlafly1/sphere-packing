/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 7 (item 1): pose closeness from coordinate boxes. rotZ α and rotZ α' are
  |α − α'|-close (same for rotY) when |α − α'| ≤ π; so a ZYZ pose rotZ ψ ∘ rotY t ∘ rotZ φ is
  (|Δψ| + |Δt| + |Δφ|)-close to its reference (`zyz_close`).
-/
module

public import SphereTriangles.FarRotPert
public meta import SphereTriangles.FarRotPert


@[expose] public section

namespace SphereTriangles.Far
open SphereTriangles

lemma arccos_le_of_cos_le {x δ : ℝ} (hx1 : x ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ Real.pi)
    (h : Real.cos δ ≤ x) : Real.arccos x ≤ δ := by
  have := Real.strictAntiOn_arccos.antitoneOn ⟨Real.neg_one_le_cos δ, Real.cos_le_one δ⟩
    ⟨by linarith [Real.neg_one_le_cos δ], hx1⟩ h
  rwa [Real.arccos_cos hδ0 hδ] at this

theorem rotZ_close (α α' : ℝ) (h : |α - α'| ≤ Real.pi) : Close (rotZ α) (rotZ α') |α - α'| := by
  intro x hx
  unfold sdist
  have hm := dot_mem (unit_rot (rotZ α) hx) (unit_rot (rotZ α') hx)
  apply arccos_le_of_cos_le hm.2 (abs_nonneg _) h
  have hc : Real.cos |α - α'| = Real.cos (α - α') := Real.cos_abs _
  have e : dot ((rotZ α).app x) ((rotZ α').app x) =
      (x 0 ^ 2 + x 1 ^ 2) * Real.cos (α - α') + x 2 ^ 2 := by
    simp only [dot, rotZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Real.cos_sub]
    ring
  rw [hc, e]
  simp only [dot] at hx
  have hcos := Real.cos_le_one (α - α')
  nlinarith [sq_nonneg (x 2)]

theorem rotY_close (α α' : ℝ) (h : |α - α'| ≤ Real.pi) : Close (rotY α) (rotY α') |α - α'| := by
  intro x hx
  unfold sdist
  have hm := dot_mem (unit_rot (rotY α) hx) (unit_rot (rotY α') hx)
  apply arccos_le_of_cos_le hm.2 (abs_nonneg _) h
  have hc : Real.cos |α - α'| = Real.cos (α - α') := Real.cos_abs _
  have e : dot ((rotY α).app x) ((rotY α').app x) =
      (x 0 ^ 2 + x 2 ^ 2) * Real.cos (α - α') + x 1 ^ 2 := by
    simp only [dot, rotY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Real.cos_sub]
    ring
  rw [hc, e]
  simp only [dot] at hx
  have hcos := Real.cos_le_one (α - α')
  nlinarith [sq_nonneg (x 1)]

theorem zyz_close (ψ t φ ψ' t' φ' : ℝ) (h1 : |ψ - ψ'| ≤ Real.pi) (h2 : |t - t'| ≤ Real.pi)
    (h3 : |φ - φ'| ≤ Real.pi) :
    Close ((rotZ ψ).comp ((rotY t).comp (rotZ φ))) ((rotZ ψ').comp ((rotY t').comp (rotZ φ')))
      (|ψ - ψ'| + (|t - t'| + |φ - φ'|)) :=
  close_comp (rotZ_close ψ ψ' h1) (close_comp (rotY_close t t' h2) (rotZ_close φ φ' h3))

end SphereTriangles.Far
