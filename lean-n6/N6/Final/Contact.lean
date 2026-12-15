/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
d3 contact: in q*(6) the vertex 1 of triangle 0 lies in the closed region of triangle 1 (it is on the
great circle of edge 0 by E1 = 0, and two interval checks give the other two edge signs).
-/
import N6.Exist.Antiprism

namespace N6.Final

open Real SphereTriangles Interval64.KF RealFP RealFP.Roots N6.Center Matrix N6.Exist

set_option linter.concreteInstances false

/-- Nonnegative unit combinations of the vertices lie in the closed region. -/
theorem mem_of_nonneg (T : SphericalTriangle) {x : Vec3} (hu : dot x x = 1) (l : Fin 3 → ℝ)
    (hl : ∀ p, 0 ≤ l p) (hx : x = ∑ p, l p • T.v p) : x ∈ T.closedRegion := by
  refine ⟨hu, fun k => ?_⟩
  have hD := T.pos_oriented
  subst hx
  have e : dot (T.edgeNormal k) (∑ p, l p • T.v p) = l k * det3 (T.v 0) (T.v 1) (T.v 2) := by
    fin_cases k <;> simp [Fin.sum_univ_three, det3, dot, cross] <;> ring
  rw [e]; exact mul_nonneg (hl k) hD.le

theorem vertex_mem (T : SphericalTriangle) (p : Fin 3) : T.v p ∈ T.closedRegion :=
  mem_of_nonneg T (T.unit_vertices p) (fun q => if q = p then 1 else 0) (fun q => by split_ifs <;> norm_num)
    (by fin_cases p <;> simp [Fin.sum_univ_three])

def contactOK : Bool :=
  checkK (incE 1 2 0 0 1) (gGt (KI.ofRat 0).hi) .leaf (boxes atomBox) &&
  checkK (incE 1 0 1 0 1) (gGt (KI.ofRat 0).hi) .leaf (boxes atomBox)

theorem contact_ok : contactOK = true := by native_decide

theorem contact_mem : antiprismVerts 0 1 ∈ (N6.Exist.tri 1).closedRegion := by
  have h := contact_ok
  simp only [contactOK, Bool.and_eq_true] at h
  have p1 := pos_of_ok _ h.1
  have p2 := pos_of_ok _ h.2
  rw [inc_eq] at p1 p2
  have z : dot (cross (antiprismVerts 1 1) (antiprismVerts 1 2)) (antiprismVerts 0 1) = 0 := by
    have h := zeroE1 r1 isRot_r1
    rw [mulVec_mulVec, r1r2] at h
    rw [avY, avY, avY]; exact h
  refine ⟨(N6.Exist.tri 0).unit_vertices 1, fun k => ?_⟩
  fin_cases k
  · show dot (cross (antiprismVerts 1 1) (antiprismVerts 1 2)) (antiprismVerts 0 1) ≥ 0; rw [z]
  · show dot (cross (antiprismVerts 1 2) (antiprismVerts 1 0)) (antiprismVerts 0 1) ≥ 0; exact p1.le
  · show dot (cross (antiprismVerts 1 0) (antiprismVerts 1 1)) (antiprismVerts 0 1) ≥ 0; exact p2.le

end N6.Final
