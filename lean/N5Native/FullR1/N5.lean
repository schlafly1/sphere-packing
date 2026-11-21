/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.FullR1.Root
import N5Native.Final
import N5Native.FinalUnique
namespace N5Native.FullR1
open Real SphereTriangles N5Pilot N5Pilot.Geom N5Pilot.Seam N5Pilot.AC N5Native

/-- **N = 5** (existence form): every packing of five triangles with parameter -1/8 is congruent to one realizing the
extremal pose family (from the far-search claim, proved here by the sharded `native_decide` run). -/
theorem n5 (P : FiveTrianglePacking (-1 / 8)) :
    ∃ P' : FiveTrianglePacking (-1 / 8), Congr P P' ∧
      ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧ ∃ x : ℕ → ℝ,
        (∀ n : Fin 5, PoseMatches (P'.triangles (σ n)) x n) ∧
        (∀ k < 12, 0 ≤ gEuler k x) ∧ ∀ i < 12, |x i| ≤ rad_2p65deg_ub :=
  n5_of_r1 acc_r1 P

/-- **N = 5 uniqueness**: every such packing is congruent to the explicit configuration `vtx`. -/
theorem n5_unique (P : FiveTrianglePacking (-1 / 8)) :
    ∃ P' : FiveTrianglePacking (-1 / 8), Congr P P' ∧
      ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧
        ∀ (n : Fin 5) (p : Fin 3), (P'.triangles (σ n)).v p = toVec (vtx n p) :=
  n5_unique_of_r1 acc_r1 P

#print axioms n5
#print axioms n5_unique
end N5Native.FullR1
