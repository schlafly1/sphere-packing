/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 6: pair-level angle bounds. Two pose families S (actual) and S₀ (reference)
  whose poses are εₖ-close give, for the pair (i, j), with sin d ≥ s₀ > 0:
  β: |a − (a₀ + 2πk)| ≤ π(εᵢ + εⱼ)/s₀ for some k (`beta_bound`, β = −a);
  σ: the same for π − b via the inverse relative rotation (`sigma_bound`).
-/
module

public import SphereTriangles.FarBetaBound
public meta import SphereTriangles.FarBetaBound


@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.Far

variable {n : ℕ} {Cfg : Type}

lemma ev2_unit : dot (ev 2) (ev 2) = 1 := by simp [dot, ev]

theorem beta_bound (S S₀ : Poses Cfg n) (c c₀ : Cfg) (i j : Fin n) (εi εj s₀ : ℝ)
    (hi : Close (S.P c i) (S₀.P c₀ i) εi) (hj : Close (S.P c j) (S₀.P c₀ j) εj)
    (hs0 : 0 < s₀) (hs : s₀ ≤ Real.sin (S.ang c i j).2.1) :
    ∃ k : ℤ, |(S.ang c i j).1 - ((S₀.ang c₀ i j).1 + k * (2 * Real.pi))| ≤
      Real.pi * (εi + εj) / s₀ := by
  obtain ⟨d0, d1, -, he⟩ := S.ang_spec c i j
  obtain ⟨e0, e1, -, he₀⟩ := S₀.ang_spec c₀ i j
  have hc := rel_close hi hj (S.left c i) (S.right c i) (S₀.left c₀ i) (S₀.right c₀ i)
  have hu := he (ev 2); rw [rel_e2] at hu
  have hu₀ := he₀ (ev 2); rw [rel_e2] at hu₀
  have un : ∀ Q : Rot, dot (Q.app (ev 2)) (Q.app (ev 2)) = 1 := fun Q => unit_rot Q ev2_unit
  exact azimuth_angle _ _ _ _ _ _ s₀ _ hu hu₀ (un _) (un _) hs0 hs
    (Real.sin_nonneg_of_nonneg_of_le_pi e0 e1) (hc (ev 2) ev2_unit)

theorem sigma_bound (S S₀ : Poses Cfg n) (c c₀ : Cfg) (i j : Fin n) (εi εj s₀ : ℝ)
    (hi : Close (S.P c i) (S₀.P c₀ i) εi) (hj : Close (S.P c j) (S₀.P c₀ j) εj)
    (hs0 : 0 < s₀) (hs : s₀ ≤ Real.sin (S.ang c i j).2.1) :
    ∃ k : ℤ, |(Real.pi - (S.ang c i j).2.2) - ((Real.pi - (S₀.ang c₀ i j).2.2) + k * (2 * Real.pi))| ≤
      Real.pi * (εi + εj) / s₀ := by
  obtain ⟨d0, d1, -, he⟩ := S.ang_spec c i j
  obtain ⟨e0, e1, -, he₀⟩ := S₀.ang_spec c₀ i j
  -- inverse relative rotations Pi_j ∘ P_i
  have hc := rel_close hj hi (S.left c j) (S.right c j) (S₀.left c₀ j) (S₀.right c₀ j)
  have hl : ∀ x, ((S.Pi c j).comp (S.P c i)).app ((S.rel c i j).app x) = x := fun x => by
    show (S.Pi c j).app ((S.P c i).app ((S.Pi c i).app ((S.P c j).app x))) = x
    rw [S.right, S.left]
  have hl₀ : ∀ x, ((S₀.Pi c₀ j).comp (S₀.P c₀ i)).app ((S₀.rel c₀ i j).app x) = x := fun x => by
    show (S₀.Pi c₀ j).app ((S₀.P c₀ i).app ((S₀.Pi c₀ i).app ((S₀.P c₀ j).app x))) = x
    rw [S₀.right, S₀.left]
  have hu := inv_e2 _ _ _ _ _ he hl
  have hu₀ := inv_e2 _ _ _ _ _ he₀ hl₀
  have un : ∀ Q : Rot, dot (Q.app (ev 2)) (Q.app (ev 2)) = 1 := fun Q => unit_rot Q ev2_unit
  have := azimuth_angle _ _ _ _ _ _ s₀ _ hu hu₀ (un _) (un _) hs0 hs
    (Real.sin_nonneg_of_nonneg_of_le_pi e0 e1) (hc (ev 2) ev2_unit)
  rwa [add_comm εj εi] at this

end SphereTriangles.Far.G1
