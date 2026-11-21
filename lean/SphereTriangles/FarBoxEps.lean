/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 8 (items 1–2): εk from box half-widths, and the 2π shift as 3k multiples of 2π/3.
  If both poses are ZYZ with coordinates within half-widths (wψ, wt, wφ) of the reference poses,
  then β = −a and π − b move by at most π(εi+εj)/s₀ modulo (2π/3)ℤ.
-/
module

public import SphereTriangles.FarPairAngles
public meta import SphereTriangles.FarPairAngles
public import SphereTriangles.FarPoseClose
public meta import SphereTriangles.FarPoseClose


@[expose] public section

namespace SphereTriangles.Far
open SphereTriangles SphereTriangles.Far.G1

variable {Cfg : Type} {n : ℕ}

/-- A pose whose ZYZ coordinates lie within the given half-widths of the reference pose. -/
def BoxNear (Q Q₀ : Rot) (w : ℝ) : Prop :=
  ∃ ψ t φ ψ' t' φ' : ℝ, Q = (rotZ ψ).comp ((rotY t).comp (rotZ φ)) ∧
    Q₀ = (rotZ ψ').comp ((rotY t').comp (rotZ φ')) ∧
    |ψ - ψ'| + (|t - t'| + |φ - φ'|) ≤ w ∧ w ≤ Real.pi

theorem close_of_boxNear {Q Q₀ : Rot} {w : ℝ} (h : BoxNear Q Q₀ w) : Close Q Q₀ w := by
  obtain ⟨ψ, t, φ, ψ', t', φ', rfl, rfl, hw, hπ⟩ := h
  have a1 := abs_nonneg (ψ - ψ'); have a2 := abs_nonneg (t - t'); have a3 := abs_nonneg (φ - φ')
  intro x hx
  exact le_trans (zyz_close ψ t φ ψ' t' φ' (by linarith) (by linarith) (by linarith) x hx) hw

lemma shift_three (k : ℤ) : (k : ℝ) * (2 * Real.pi) = ((3 * k : ℤ) : ℝ) * (2 * Real.pi / 3) := by
  push_cast; ring

theorem beta_mod (S S₀ : Poses Cfg n) (c c₀ : Cfg) (i j : Fin n) (wi wj s₀ : ℝ)
    (hi : BoxNear (S.P c i) (S₀.P c₀ i) wi) (hj : BoxNear (S.P c j) (S₀.P c₀ j) wj)
    (hs0 : 0 < s₀) (hs : s₀ ≤ Real.sin (S.ang c i j).2.1) :
    ∃ m : ℤ, |-(S.ang c i j).1 - (-(S₀.ang c₀ i j).1 + m * (2 * Real.pi / 3))| ≤
      Real.pi * (wi + wj) / s₀ := by
  obtain ⟨k, hk⟩ := beta_bound S S₀ c c₀ i j wi wj s₀ (close_of_boxNear hi) (close_of_boxNear hj)
    hs0 hs
  refine ⟨3 * (-k), ?_⟩
  rw [← shift_three]
  have : -(S.ang c i j).1 - (-(S₀.ang c₀ i j).1 + ((-k : ℤ) : ℝ) * (2 * Real.pi)) =
      -((S.ang c i j).1 - ((S₀.ang c₀ i j).1 + k * (2 * Real.pi))) := by push_cast; ring
  rw [this, abs_neg]; exact hk

theorem sigma_mod (S S₀ : Poses Cfg n) (c c₀ : Cfg) (i j : Fin n) (wi wj s₀ : ℝ)
    (hi : BoxNear (S.P c i) (S₀.P c₀ i) wi) (hj : BoxNear (S.P c j) (S₀.P c₀ j) wj)
    (hs0 : 0 < s₀) (hs : s₀ ≤ Real.sin (S.ang c i j).2.1) :
    ∃ m : ℤ, |(S.ang c i j).2.2 - ((S₀.ang c₀ i j).2.2 + m * (2 * Real.pi / 3))| ≤
      Real.pi * (wi + wj) / s₀ := by
  obtain ⟨k, hk⟩ := sigma_bound S S₀ c c₀ i j wi wj s₀ (close_of_boxNear hi) (close_of_boxNear hj)
    hs0 hs
  refine ⟨3 * (-k), ?_⟩
  rw [← shift_three]
  have : (S.ang c i j).2.2 - ((S₀.ang c₀ i j).2.2 + ((-k : ℤ) : ℝ) * (2 * Real.pi)) =
      -((Real.pi - (S.ang c i j).2.2) - ((Real.pi - (S₀.ang c₀ i j).2.2) + k * (2 * Real.pi))) := by
    push_cast; ring
  rw [this, abs_neg]; exact hk

end SphereTriangles.Far
