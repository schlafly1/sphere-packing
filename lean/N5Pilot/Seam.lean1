/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Step1
/-!
# The seam with the existing local certificate (`SphereTriangles/LocalCertificate.lean`)

The existing kernel-checked local Positivstellensatz (math repo `sphere-triangles/lean4`, and sphere-packing PR #8
`lean/SphereTriangles`) works on the cube `Vec12.InCube x rad_2p65deg_ub`, i.e. `|x_i| ≤ 0.04625123` for ALL twelve
n5_local coordinates (centres and spins), with `rad_2p65deg_ub = 4625123 / 100000000`. The coordinates are the same
n5_local Euler coordinates as here (cross-checked: `crosscheck/crosscheck_n5local.py` shows that n5_local's `G0[k]`
equals `gEuler k` exactly). The geometric input there (`g ≥ 0`, the Taylor bound, the cube membership) is the
hypothesis `GlobalToLocalReduction`, discharged in `N5Native.Optimal` (`n5_hRed`).

`n5_collar_cube`: on the Euler box, the twelve incidence inequalities put every centre coordinate strictly inside
2.65° (Lean, from the 16 slab certificates and step 1). If in addition the four spins are at most 2.65° (proved later in
this chain, see `N5Pilot.AC.FarChain`), the point lies in the local certificate's cube.
-/
namespace N5Pilot.Seam
open N5Pilot N5Pilot.Geom N5Pilot.Top N5Pilot.Step1

noncomputable section
/-- `rad_2p65deg_ub` of `LocalCertificate.lean` -/
def rad_2p65deg_ub : ℝ := 4625123 / 100000000

lemma deg265_lt : deg (265 / 100) < rad_2p65deg_ub := by
  unfold deg rad_2p65deg_ub; have := Real.pi_lt_d20; norm_num at this ⊢; linarith

theorem n5_collar_cube (x : ℕ → ℝ) (hx : EulerBox x) (hg : ∀ k < 12, 0 ≤ gEuler k x)
    (hspin : |x 0| ≤ deg (265 / 100) ∧ ∀ m ∈ [5, 8, 11], |x m| ≤ deg (265 / 100)) :
    ∀ i < 12, |x i| ≤ rad_2p65deg_ub := by
  have hc := n5_collar x hx hg
  have e := deg265_lt
  intro i hi
  interval_cases i
  · linarith [hspin.1]
  · linarith [hc 1 (by simp [CENTER])]
  · linarith [hc 2 (by simp [CENTER])]
  · linarith [hc 3 (by simp [CENTER])]
  · linarith [hc 4 (by simp [CENTER])]
  · linarith [hspin.2 5 (by simp)]
  · linarith [hc 6 (by simp [CENTER])]
  · linarith [hc 7 (by simp [CENTER])]
  · linarith [hspin.2 8 (by simp)]
  · linarith [hc 9 (by simp [CENTER])]
  · linarith [hc 10 (by simp [CENTER])]
  · linarith [hspin.2 11 (by simp)]
end
end N5Pilot.Seam

#print axioms N5Pilot.Seam.n5_collar_cube
