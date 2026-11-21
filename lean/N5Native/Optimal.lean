/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.FullR1.N5
import SphereTriangles.N5Optimal
/-!
# N = 5: the full optimality theorem

`N5Native.FullR1.n5_unique` (rigid uniqueness at edge cosine `-1/8`, proved with the sharded `native_decide` run)
supplies `SphereTriangles.N5Opt.RigidUniqueness`; everything else is in `SphereTriangles.N5Optimal` /
`SphereTriangles.N5Shrink` (standard axioms only). Results:

* `n5_no_packing_below`: no packing of five congruent equilateral spherical triangles with edge cosine `c < -1/8`;
* `n5_optimal`: existence at `-1/8`, the strict bound, and uniqueness at `-1/8` up to `CongruentPacking`
  (the conclusion of `SphereTriangles.n5_equilateral_spherical_triangles_sharp_bound`, without `hRed`);
* `n5_hRed`: the `GlobalToLocalReduction` hypothesis itself, so `n5_main` is the original theorem applied to it;
* `n5_nonempty_iff`: a packing with edge cosine `c` exists iff `-1/8 ≤ c < 1`.
-/
namespace N5Native.FullR1
open SphereTriangles N5Pilot N5Pilot.Geom N5Pilot.AC SphereTriangles.N5Opt

/-- The reference configuration `vtx` is `optimalK23Packing`, vertex by vertex. -/
lemma optimalK23Packing_eq_vtx (n : Fin 5) (p : Fin 3) :
    (optimalK23Packing.triangles n).v p = toVec (vtx n p) := by
  fin_cases n <;> fin_cases p <;>
  · funext k
    fin_cases k <;>
    simp [optimalK23Packing, optimalTriangles, T_N, T_S, E_0, E_1, E_2, v_TN, v_TS, v_E0, v_E1, v_E2, vtx,
      toVec, sq3] <;>
    ring

lemma rigid_aux (c : ℝ) (hc : c = -1 / 8) (Q : FiveTrianglePacking c) :
    ∃ L : Vec3 → Vec3, (∀ a b, dot (L a) (L b) = dot a b) ∧ ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧
      ∀ (n : Fin 5) (p : Fin 3), ∃ q, toVec (vtx n p) = L ((Q.triangles (σ n)).v q) := by
  subst hc
  obtain ⟨P', ⟨L, hL, hv⟩, σ, hσ, hP'⟩ := n5_unique Q
  refine ⟨L, hL, σ, hσ, fun n p => ?_⟩
  obtain ⟨q, hq⟩ := hv (σ n) p
  exact ⟨q, (hP' n p).symm.trans hq⟩

/-- Rigid uniqueness, from `n5_unique`. -/
theorem n5_rigid : RigidUniqueness := by
  intro Q
  obtain ⟨L, hL, σ, hσ, h⟩ := rigid_aux _ optimalCosEdge_eq Q
  exact ⟨L, hL, σ, hσ, fun n p => by rw [optimalK23Packing_eq_vtx]; exact h n p⟩

/-- **Strict bound**: no packing of five congruent equilateral spherical triangles with edge cosine `c < -1/8`. -/
theorem n5_no_packing_below (c : ℝ) (hc : c < -1 / 8) : IsEmpty (FiveTrianglePacking c) :=
  no_packing_below n5_rigid c (optimalCosEdge_eq ▸ hc)

/-- **N = 5 optimality**: the optimum `-1/8` is attained (by `optimalK23Packing`), no packing exists below it, and
every packing at `-1/8` is congruent to `optimalK23Packing` (up to `O(3)` and relabeling). -/
theorem n5_optimal :
    Nonempty (FiveTrianglePacking optimalCosEdge) ∧
    (∀ (cos_a : ℝ), cos_a < optimalCosEdge → IsEmpty (FiveTrianglePacking cos_a)) ∧
    (∀ (P : FiveTrianglePacking optimalCosEdge), CongruentPacking P optimalK23Packing) :=
  sharp_bound_of_rigid n5_rigid

/-- The `hRed` hypothesis of `SphereTriangles.Theorem`, discharged. -/
theorem n5_hRed : GlobalToLocalReduction := globalToLocalReduction_of_rigid n5_rigid

/-- `SphereTriangles.n5_equilateral_spherical_triangles_sharp_bound`, now unconditional (modulo `native_decide`). -/
theorem n5_main :
    Nonempty (FiveTrianglePacking optimalCosEdge) ∧
    (∀ (cos_a : ℝ), cos_a < optimalCosEdge → IsEmpty (FiveTrianglePacking cos_a)) ∧
    (∀ (P : FiveTrianglePacking optimalCosEdge), CongruentPacking P optimalK23Packing) :=
  n5_equilateral_spherical_triangles_sharp_bound n5_hRed

/-- The feasible edge cosines: a packing of five congruent equilateral triangles with edge cosine `c` exists iff
`-1/8 ≤ c < 1`. -/
theorem n5_nonempty_iff (c : ℝ) : Nonempty (FiveTrianglePacking c) ↔ -1 / 8 ≤ c ∧ c < 1 := by
  rw [nonempty_iff_of_rigid n5_rigid, optimalCosEdge_eq]

end N5Native.FullR1

open N5Native.FullR1 in
#print axioms n5_no_packing_below
open N5Native.FullR1 in
#print axioms n5_optimal
open N5Native.FullR1 in
#print axioms n5_main
open N5Native.FullR1 in
#print axioms n5_nonempty_iff
