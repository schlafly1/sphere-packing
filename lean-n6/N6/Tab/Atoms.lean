/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
a4 (iii)+(iv)+(vi): every witness atom of the pair table (PairTab.qs) that holds at (a, b, z) makes
the exact pair triangles PA a and PB b z overlap.
-/
import N6.Tab.ObA
import RealFPGridXSound.W

namespace N6.Tab

open Real SphereTriangles Matrix Interval64 Interval64.KF RealFP RealFP.Grid RealFP.N6.PairTab N6.Global

set_option linter.concreteInstances false

set_option maxHeartbeats 2000000 in
theorem vinB0A_den' (a b z : ℝ) : vinB0A.denote [a, b, z] = vinBAF a b z 0 := by
  simp only [vinB0A, min2_den, vinBAF]
  congr 2 <;> simp [IExpr.denote, nA0x, nA0y, nA1x, nA1y, nA2x, nA2y, vA0x, vA0y, vA1x, vA1y, vA2x, vA2y, nB0x, nB0y, nB0z, nB1x, nB1y, nB1z, nB2x, nB2y, nB2z, vB0x, vB0y, vB0z, vB1x, vB1y, vB1z, vB2x, vB2y, vB2z, NAF, VBF, NBF, VAF, MA, MB, nF, tF, sF, cF, hF, cross, dot, rotZ, rotY,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_add_pi, Real.sin_add_pi, Matrix.mul_apply] <;> ring

set_option maxHeartbeats 2000000 in
theorem vinB1A_den' (a b z : ℝ) : vinB1A.denote [a, b, z] = vinBAF a b z 1 := by
  simp only [vinB1A, min2_den, vinBAF]
  congr 2 <;> simp [IExpr.denote, nA0x, nA0y, nA1x, nA1y, nA2x, nA2y, vA0x, vA0y, vA1x, vA1y, vA2x, vA2y, nB0x, nB0y, nB0z, nB1x, nB1y, nB1z, nB2x, nB2y, nB2z, vB0x, vB0y, vB0z, vB1x, vB1y, vB1z, vB2x, vB2y, vB2z, NAF, VBF, NBF, VAF, MA, MB, nF, tF, sF, cF, hF, cross, dot, rotZ, rotY,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_add_pi, Real.sin_add_pi, Matrix.mul_apply] <;> ring

set_option maxHeartbeats 2000000 in
theorem vinB2A_den' (a b z : ℝ) : vinB2A.denote [a, b, z] = vinBAF a b z 2 := by
  simp only [vinB2A, min2_den, vinBAF]
  congr 2 <;> simp [IExpr.denote, nA0x, nA0y, nA1x, nA1y, nA2x, nA2y, vA0x, vA0y, vA1x, vA1y, vA2x, vA2y, nB0x, nB0y, nB0z, nB1x, nB1y, nB1z, nB2x, nB2y, nB2z, vB0x, vB0y, vB0z, vB1x, vB1y, vB1z, vB2x, vB2y, vB2z, NAF, VBF, NBF, VAF, MA, MB, nF, tF, sF, cF, hF, cross, dot, rotZ, rotY,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_add_pi, Real.sin_add_pi, Matrix.mul_apply] <;> ring

set_option maxHeartbeats 2000000 in
theorem vinA0B_den (a b z : ℝ) : vinA0B.denote [a, b, z] = vinABF a b z 0 := by
  simp only [vinA0B, min2_den, vinABF]
  congr 2 <;> simp [IExpr.denote, nA0x, nA0y, nA1x, nA1y, nA2x, nA2y, vA0x, vA0y, vA1x, vA1y, vA2x, vA2y, nB0x, nB0y, nB0z, nB1x, nB1y, nB1z, nB2x, nB2y, nB2z, vB0x, vB0y, vB0z, vB1x, vB1y, vB1z, vB2x, vB2y, vB2z, NAF, VBF, NBF, VAF, MA, MB, nF, tF, sF, cF, hF, cross, dot, rotZ, rotY,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_add_pi, Real.sin_add_pi, Matrix.mul_apply] <;> ring

set_option maxHeartbeats 2000000 in
theorem vinA1B_den (a b z : ℝ) : vinA1B.denote [a, b, z] = vinABF a b z 1 := by
  simp only [vinA1B, min2_den, vinABF]
  congr 2 <;> simp [IExpr.denote, nA0x, nA0y, nA1x, nA1y, nA2x, nA2y, vA0x, vA0y, vA1x, vA1y, vA2x, vA2y, nB0x, nB0y, nB0z, nB1x, nB1y, nB1z, nB2x, nB2y, nB2z, vB0x, vB0y, vB0z, vB1x, vB1y, vB1z, vB2x, vB2y, vB2z, NAF, VBF, NBF, VAF, MA, MB, nF, tF, sF, cF, hF, cross, dot, rotZ, rotY,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_add_pi, Real.sin_add_pi, Matrix.mul_apply] <;> ring

set_option maxHeartbeats 2000000 in
theorem vinA2B_den (a b z : ℝ) : vinA2B.denote [a, b, z] = vinABF a b z 2 := by
  simp only [vinA2B, min2_den, vinABF]
  congr 2 <;> simp [IExpr.denote, nA0x, nA0y, nA1x, nA1y, nA2x, nA2y, vA0x, vA0y, vA1x, vA1y, vA2x, vA2y, nB0x, nB0y, nB0z, nB1x, nB1y, nB1z, nB2x, nB2y, nB2z, vB0x, vB0y, vB0z, vB1x, vB1y, vB1z, vB2x, vB2y, vB2z, NAF, VBF, NBF, VAF, MA, MB, nF, tF, sF, cF, hF, cross, dot, rotZ, rotY,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_add_pi, Real.sin_add_pi, Matrix.mul_apply] <;> ring

set_option maxHeartbeats 2000000 in
theorem crossA0B0_den' (a b z : ℝ) : crossA0B0.denote [a, b, z] = crossF a b z 0 0 := by
  simp only [crossA0B0, min2_den, crossF]
  congr 2 <;> simp [IExpr.denote, nA0x, nA0y, nA1x, nA1y, nA2x, nA2y, vA0x, vA0y, vA1x, vA1y, vA2x, vA2y, nB0x, nB0y, nB0z, nB1x, nB1y, nB1z, nB2x, nB2y, nB2z, vB0x, vB0y, vB0z, vB1x, vB1y, vB1z, vB2x, vB2y, vB2z, NAF, VBF, NBF, VAF, MA, MB, nF, tF, sF, cF, hF, cross, dot, rotZ, rotY,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_add_pi, Real.sin_add_pi, Matrix.mul_apply] <;> ring

set_option maxHeartbeats 2000000 in
theorem crossA0B1_den' (a b z : ℝ) : crossA0B1.denote [a, b, z] = crossF a b z 0 1 := by
  simp only [crossA0B1, min2_den, crossF]
  congr 2 <;> simp [IExpr.denote, nA0x, nA0y, nA1x, nA1y, nA2x, nA2y, vA0x, vA0y, vA1x, vA1y, vA2x, vA2y, nB0x, nB0y, nB0z, nB1x, nB1y, nB1z, nB2x, nB2y, nB2z, vB0x, vB0y, vB0z, vB1x, vB1y, vB1z, vB2x, vB2y, vB2z, NAF, VBF, NBF, VAF, MA, MB, nF, tF, sF, cF, hF, cross, dot, rotZ, rotY,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_add_pi, Real.sin_add_pi, Matrix.mul_apply] <;> ring

set_option maxHeartbeats 2000000 in
theorem crossA0B2_den' (a b z : ℝ) : crossA0B2.denote [a, b, z] = crossF a b z 0 2 := by
  simp only [crossA0B2, min2_den, crossF]
  congr 2 <;> simp [IExpr.denote, nA0x, nA0y, nA1x, nA1y, nA2x, nA2y, vA0x, vA0y, vA1x, vA1y, vA2x, vA2y, nB0x, nB0y, nB0z, nB1x, nB1y, nB1z, nB2x, nB2y, nB2z, vB0x, vB0y, vB0z, vB1x, vB1y, vB1z, vB2x, vB2y, vB2z, NAF, VBF, NBF, VAF, MA, MB, nF, tF, sF, cF, hF, cross, dot, rotZ, rotY,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_add_pi, Real.sin_add_pi, Matrix.mul_apply] <;> ring

set_option maxHeartbeats 2000000 in
theorem crossA1B0_den' (a b z : ℝ) : crossA1B0.denote [a, b, z] = crossF a b z 1 0 := by
  simp only [crossA1B0, min2_den, crossF]
  congr 2 <;> simp [IExpr.denote, nA0x, nA0y, nA1x, nA1y, nA2x, nA2y, vA0x, vA0y, vA1x, vA1y, vA2x, vA2y, nB0x, nB0y, nB0z, nB1x, nB1y, nB1z, nB2x, nB2y, nB2z, vB0x, vB0y, vB0z, vB1x, vB1y, vB1z, vB2x, vB2y, vB2z, NAF, VBF, NBF, VAF, MA, MB, nF, tF, sF, cF, hF, cross, dot, rotZ, rotY,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_add_pi, Real.sin_add_pi, Matrix.mul_apply] <;> ring

set_option maxHeartbeats 2000000 in
theorem crossA1B1_den' (a b z : ℝ) : crossA1B1.denote [a, b, z] = crossF a b z 1 1 := by
  simp only [crossA1B1, min2_den, crossF]
  congr 2 <;> simp [IExpr.denote, nA0x, nA0y, nA1x, nA1y, nA2x, nA2y, vA0x, vA0y, vA1x, vA1y, vA2x, vA2y, nB0x, nB0y, nB0z, nB1x, nB1y, nB1z, nB2x, nB2y, nB2z, vB0x, vB0y, vB0z, vB1x, vB1y, vB1z, vB2x, vB2y, vB2z, NAF, VBF, NBF, VAF, MA, MB, nF, tF, sF, cF, hF, cross, dot, rotZ, rotY,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_add_pi, Real.sin_add_pi, Matrix.mul_apply] <;> ring

set_option maxHeartbeats 2000000 in
theorem crossA1B2_den' (a b z : ℝ) : crossA1B2.denote [a, b, z] = crossF a b z 1 2 := by
  simp only [crossA1B2, min2_den, crossF]
  congr 2 <;> simp [IExpr.denote, nA0x, nA0y, nA1x, nA1y, nA2x, nA2y, vA0x, vA0y, vA1x, vA1y, vA2x, vA2y, nB0x, nB0y, nB0z, nB1x, nB1y, nB1z, nB2x, nB2y, nB2z, vB0x, vB0y, vB0z, vB1x, vB1y, vB1z, vB2x, vB2y, vB2z, NAF, VBF, NBF, VAF, MA, MB, nF, tF, sF, cF, hF, cross, dot, rotZ, rotY,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_add_pi, Real.sin_add_pi, Matrix.mul_apply] <;> ring

set_option maxHeartbeats 2000000 in
theorem crossA2B0_den' (a b z : ℝ) : crossA2B0.denote [a, b, z] = crossF a b z 2 0 := by
  simp only [crossA2B0, min2_den, crossF]
  congr 2 <;> simp [IExpr.denote, nA0x, nA0y, nA1x, nA1y, nA2x, nA2y, vA0x, vA0y, vA1x, vA1y, vA2x, vA2y, nB0x, nB0y, nB0z, nB1x, nB1y, nB1z, nB2x, nB2y, nB2z, vB0x, vB0y, vB0z, vB1x, vB1y, vB1z, vB2x, vB2y, vB2z, NAF, VBF, NBF, VAF, MA, MB, nF, tF, sF, cF, hF, cross, dot, rotZ, rotY,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_add_pi, Real.sin_add_pi, Matrix.mul_apply] <;> ring

set_option maxHeartbeats 2000000 in
theorem crossA2B1_den' (a b z : ℝ) : crossA2B1.denote [a, b, z] = crossF a b z 2 1 := by
  simp only [crossA2B1, min2_den, crossF]
  congr 2 <;> simp [IExpr.denote, nA0x, nA0y, nA1x, nA1y, nA2x, nA2y, vA0x, vA0y, vA1x, vA1y, vA2x, vA2y, nB0x, nB0y, nB0z, nB1x, nB1y, nB1z, nB2x, nB2y, nB2z, vB0x, vB0y, vB0z, vB1x, vB1y, vB1z, vB2x, vB2y, vB2z, NAF, VBF, NBF, VAF, MA, MB, nF, tF, sF, cF, hF, cross, dot, rotZ, rotY,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_add_pi, Real.sin_add_pi, Matrix.mul_apply] <;> ring

set_option maxHeartbeats 2000000 in
theorem crossA2B2_den' (a b z : ℝ) : crossA2B2.denote [a, b, z] = crossF a b z 2 2 := by
  simp only [crossA2B2, min2_den, crossF]
  congr 2 <;> simp [IExpr.denote, nA0x, nA0y, nA1x, nA1y, nA2x, nA2y, vA0x, vA0y, vA1x, vA1y, vA2x, vA2y, nB0x, nB0y, nB0z, nB1x, nB1y, nB1z, nB2x, nB2y, nB2z, vB0x, vB0y, vB0z, vB1x, vB1y, vB1z, vB2x, vB2y, vB2z, NAF, VBF, NBF, VAF, MA, MB, nF, tF, sF, cF, hF, cross, dot, rotZ, rotY,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_add_pi, Real.sin_add_pi, Matrix.mul_apply] <;> ring

theorem disjoint_symm {A B : SphericalTriangle} (h : DisjointInteriors A B) : DisjointInteriors B A :=
  h.symm

/-- **a4 witness atoms**: a holding witness atom makes the pair overlap. -/
theorem qs_overlap (a b z : ℝ) : ∀ g ∈ qs, g.Holds [a, b, z] → ¬ DisjointInteriors (PA a) (PB b z) := by
  intro g hg hh
  simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at hg
  have hv : ∀ e : IExpr, GAtom.Holds { e := e, upper := false, c := 1 / 2 ^ 40, ord := 1 } [a, b, z] →
      (1 / 2 ^ 40 : ℝ) ≤ e.denote [a, b, z] := by
    intro e h; simp only [GAtom.Holds, GAtom.P, Bool.false_eq_true, ite_false] at h; push_cast at h; exact h
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun d => vinBA_geom a b z 0 (vinB0A_den' a b z ▸ hv _ hh) (disjoint_symm d)
  · exact fun d => vinBA_geom a b z 1 (vinB1A_den' a b z ▸ hv _ hh) (disjoint_symm d)
  · exact fun d => vinBA_geom a b z 2 (vinB2A_den' a b z ▸ hv _ hh) (disjoint_symm d)
  · exact vinAB_geom a b z 0 (vinA0B_den a b z ▸ hv _ hh)
  · exact vinAB_geom a b z 1 (vinA1B_den a b z ▸ hv _ hh)
  · exact vinAB_geom a b z 2 (vinA2B_den a b z ▸ hv _ hh)
  · exact cross_geom a b z 0 0 (crossA0B0_den' a b z ▸ hv _ hh)
  · exact cross_geom a b z 0 1 (crossA0B1_den' a b z ▸ hv _ hh)
  · exact cross_geom a b z 0 2 (crossA0B2_den' a b z ▸ hv _ hh)
  · exact cross_geom a b z 1 0 (crossA1B0_den' a b z ▸ hv _ hh)
  · exact cross_geom a b z 1 1 (crossA1B1_den' a b z ▸ hv _ hh)
  · exact cross_geom a b z 1 2 (crossA1B2_den' a b z ▸ hv _ hh)
  · exact cross_geom a b z 2 0 (crossA2B0_den' a b z ▸ hv _ hh)
  · exact cross_geom a b z 2 1 (crossA2B1_den' a b z ▸ hv _ hh)
  · exact cross_geom a b z 2 2 (crossA2B2_den' a b z ▸ hv _ hh)

/-- **a4 witness atoms**, list form: AnyHolds qs [a, b, z] makes the pair overlap. -/
theorem anyHolds_overlap (a b z : ℝ) (h : AnyHolds qs [a, b, z]) :
    ¬ DisjointInteriors (PA a) (PB b z) := by
  obtain ⟨g, hg, hh⟩ := (anyHolds_iff _ _).1 h
  exact qs_overlap a b z g hg hh

end N6.Tab
