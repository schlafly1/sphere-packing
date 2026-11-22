/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.Root
import N5Pilot.AC.Chain
/-! The far → local chain, end to end (modulo the far search's claim, which is a hypothesis here).

`n5_from_far_claim`: if `FarSearchClaimDom` holds, then every packing of five congruent equilateral spherical
triangles at θ* (edge cosine -1/8) is congruent (rotation, possibly a mirror, cyclic vertex relabelings) to a
packing whose triangles are the poses of an Euler-model configuration `x` with all twelve incidence inequalities `gEuler k x ≥ 0` and all twelve
coordinates in the 2.65° cube `|x i| ≤ rad_2p65deg_ub` of the local Positivstellensatz certificate. -/
namespace N5Pilot.AC
open N5Pilot N5Pilot.Geom N5Pilot.Seam SphereTriangles

theorem n5_from_far_claim (hF : FarSearchClaimDom) (P : FiveTrianglePacking (-1 / 8)) :
    ∃ P' : FiveTrianglePacking (-1 / 8), Congr P P' ∧
      ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧ ∃ x : ℕ → ℝ,
        (∀ n : Fin 5, PoseMatches (P'.triangles (σ n)) x n) ∧
        (∀ k < 12, 0 ≤ gEuler k x) ∧ ∀ i < 12, |x i| ≤ rad_2p65deg_ub := by
  obtain ⟨P', hc, h⟩ := chainInput_of_claim_dom hF P
  exact ⟨P', hc, n5_chain_of_far _ h⟩

/-- the same with the far search's claim stated on its exact root box (`FarSearchClaimRoot`) -/
theorem n5_from_far_root (hF : FarSearchClaimRoot) (P : FiveTrianglePacking (-1 / 8)) :
    ∃ P' : FiveTrianglePacking (-1 / 8), Congr P P' ∧
      ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧ ∃ x : ℕ → ℝ,
        (∀ n : Fin 5, PoseMatches (P'.triangles (σ n)) x n) ∧
        (∀ k < 12, 0 ≤ gEuler k x) ∧ ∀ i < 12, |x i| ≤ rad_2p65deg_ub :=
  n5_from_far_claim (claimDom_of_root hF) P

#print axioms n5_from_far_claim
#print axioms n5_from_far_root
end N5Pilot.AC
