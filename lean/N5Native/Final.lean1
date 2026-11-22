/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.Assemble
import N5Pilot.AC.FarChain
/-!
# The N = 5 conclusion from the sharded native proof of the south half

`n5_of_r1`: if the south half `uR1` (rfar unit `r1`) is accepted — which the generated shard modules prove,
each `shardOK … = true` by `native_decide`, composed with `shard_acc'` — then every packing of five congruent
equilateral spherical triangles at edge cosine -1/8 is congruent to one coming from the local certificate, through
the existing chain `N5Pilot.AC.n5_from_far_root`. The standard half
`uR0` is already discharged inside `farSearchClaimRoot_of_r1` (`r0_ok`, native_decide).
-/
namespace N5Native
open Real SphereTriangles N5Pilot N5Pilot.Geom N5Pilot.Seam N5Pilot.AC

theorem n5_of_r1 (a1 : Acc uR1) (P : FiveTrianglePacking (-1 / 8)) :
    ∃ P' : FiveTrianglePacking (-1 / 8), Congr P P' ∧
      ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧ ∃ x : ℕ → ℝ,
        (∀ n : Fin 5, PoseMatches (P'.triangles (σ n)) x n) ∧
        (∀ k < 12, 0 ≤ gEuler k x) ∧ ∀ i < 12, |x i| ≤ rad_2p65deg_ub :=
  n5_from_far_root (farSearchClaimRoot_of_r1 a1) P

#print axioms n5_of_r1

end N5Native
