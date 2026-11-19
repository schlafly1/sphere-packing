import N5Far.Main
import N5Pilot.AC.FarChain
/-!
`n5_of_chk`: the N = 5 conclusion from an accepted certificate tree. This file is NOT part of the main
`lake build`: `N5Pilot.AC.FarChain` needs the full N5Pilot project (about 800 modules, 54 MB of generated
Lean certificates, one module group needing about 14.5 GB of RAM to build), which is not in this repository.
See `n5far/README.md`.
-/
namespace N5Far
open Real SphereTriangles Iv N5Pilot.AC

open N5Pilot N5Pilot.Geom N5Pilot.Seam in
/-- **N = 5 from an accepted tree**, through the existing chain `n5_from_far_root` (local Positivstellensatz
certificate, uniqueness up to congruence). -/
theorem n5_of_chk (T : Tree) (h : chk T = true) (P : FiveTrianglePacking (-1 / 8)) :
    ∃ P' : FiveTrianglePacking (-1 / 8), Congr P P' ∧
      ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧ ∃ x : ℕ → ℝ,
        (∀ n : Fin 5, PoseMatches (P'.triangles (σ n)) x n) ∧
        (∀ k < 12, 0 ≤ gEuler k x) ∧ ∀ i < 12, |x i| ≤ rad_2p65deg_ub :=
  n5_from_far_root (farSearchClaimRoot_of_chk T h) P

end N5Far
