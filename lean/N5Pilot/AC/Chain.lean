/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.It13.Final
import N5Pilot.AC.VXPose
import N5Pilot.AC.GNonneg
import N5Pilot.SpinTop
/-! The v2 chain from a packing to the local-certificate cube.

Hypotheses: a five-triangle packing (sphere-packing definitions) whose triangles are the Euler-model poses at `x`
(`PoseMatches`, through a relabeling `σ`), and the starting bounds |a_S| ≤ 90°, centres ≤ 6°, spins c_m ≤ 60°.
Conclusion: all twelve coordinates lie in the cube |x_i| ≤ 0.04625 of the local Positivstellensatz certificate, and
all twelve incidence inequalities hold. -/
namespace N5Pilot.AC
open N5Pilot N5Pilot.Geom N5Pilot.Seam

theorem n5_chain {c : ℝ} (P : SphereTriangles.FiveTrianglePacking c) (σ : Fin 5 → Fin 5)
    (hσ : Function.Injective σ) (x : ℕ → ℝ) (hpose : ∀ n : Fin 5, PoseMatches (P.triangles (σ n)) x n)
    (haS : |x 0| ≤ Real.pi / 2) (hcen : ∀ i ∈ [1, 2, 3, 4, 6, 7, 9, 10], |x i| ≤ degA 6)
    (hspin : ∀ i ∈ [5, 8, 11], |x i| ≤ Real.pi / 3) :
    (∀ k < 12, 0 ≤ gEuler k x) ∧ ∀ i < 12, |x i| ≤ rad_2p65deg_ub := by
  have vx := item1_vx_of_packing P σ hσ x hpose
  have h : Item1Hyp x := ⟨haS, hcen, hspin, vx⟩
  have eb := It13.item1_eulerBox x h
  have g := g_nonneg_of_evx x eb vx
  exact ⟨g, SpinTop.n5_inner_cube x eb g⟩

/-- **What the far search must deliver** (together with gauge fixing and the far -> Euler coordinate bridge), for a
packing `P` already moved into the gauge (an isometric copy of the original packing): a relabeling `σ` of the five
triangles (cyclic vertex orders included in `P`) and Euler coordinates `x` such that every triangle is the
corresponding model pose, with the starting bounds |a_S| ≤ 90°, centres ≤ 6° and spins c_m ≤ 60°. -/
def FarCollarOutput {c : ℝ} (P : SphereTriangles.FiveTrianglePacking c) : Prop :=
  ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧ ∃ x : ℕ → ℝ, (∀ n : Fin 5, PoseMatches (P.triangles (σ n)) x n) ∧
    |x 0| ≤ Real.pi / 2 ∧ (∀ i ∈ [1, 2, 3, 4, 6, 7, 9, 10], |x i| ≤ degA 6) ∧ ∀ i ∈ [5, 8, 11], |x i| ≤ Real.pi / 3

theorem n5_chain_of_far {c : ℝ} (P : SphereTriangles.FiveTrianglePacking c) (h : FarCollarOutput P) :
    ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧ ∃ x : ℕ → ℝ, (∀ n : Fin 5, PoseMatches (P.triangles (σ n)) x n) ∧
      (∀ k < 12, 0 ≤ gEuler k x) ∧ ∀ i < 12, |x i| ≤ rad_2p65deg_ub := by
  obtain ⟨σ, hσ, x, hp, h0, h1, h2⟩ := h
  exact ⟨σ, hσ, x, hp, n5_chain P σ hσ x hp h0 h1 h2⟩

#print axioms n5_chain
#print axioms n5_chain_of_far
end N5Pilot.AC
