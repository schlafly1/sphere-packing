/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.Assemble
import N5Pilot.AC.Unique
/-! # N = 5 uniqueness from the sharded native proof of the south half (via `N5Pilot.AC.n5_unique_from_far_root`) -/
namespace N5Native
open SphereTriangles N5Pilot N5Pilot.Geom N5Pilot.Seam N5Pilot.AC

theorem n5_unique_of_r1 (a1 : Acc uR1) (P : FiveTrianglePacking (-1 / 8)) :
    ∃ P' : FiveTrianglePacking (-1 / 8), Congr P P' ∧
      ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧
        ∀ (n : Fin 5) (p : Fin 3), (P'.triangles (σ n)).v p = toVec (vtx n p) :=
  n5_unique_from_far_root (farSearchClaimRoot_of_r1 a1) P

#print axioms n5_unique_of_r1
end N5Native
