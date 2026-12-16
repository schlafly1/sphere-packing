/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
a4 pilot: the pair-table witness atoms (realfp RealFPGridN6Tests/PairAtoms.lean, PairTab.qs) in the
pair frame. A = Rz(a)·tri at the pole, B = Ry(z)·Rz(b + π)·tri; the atoms use the binary64 vertex
constants tF (sin R, cos R, √3/2·sin R) and the float normals nF m = tF m × tF (m+1).
This file: the denotation of one vin atom (vinB0A) and one cross atom (crossA0B0).
-/
import N6.Tab.Cross
import N6.Defs
import RealFPGridN6Tests.PairAtoms
import RealFPMathlib.IntervalSound

namespace N6.Tab

open Real SphereTriangles Matrix Interval64 Interval64.KF RealFP RealFP.Grid RealFP.N6.PairTab

set_option linter.concreteInstances false
variable [ExtTbl] [ExtSem]

/-- binary64 sin R(θ_t). -/
def sF : ℚ := 7694487575752545 / 9007199254740992
/-- binary64 cos R(θ_t). -/
def cF : ℚ := 4682360447594397 / 9007199254740992
/-- (√3/2)_f · sF, exactly. -/
def hF : ℚ := 30010284248767384379484113166645 / 40564819207303340847894502572032

/-- The float reference vertices. -/
noncomputable def tF : Fin 3 → Vec3 :=
  ![![(sF : ℝ), 0, (cF : ℝ)], ![-(sF : ℝ) / 2, (hF : ℝ), (cF : ℝ)], ![-(sF : ℝ) / 2, -(hF : ℝ), (cF : ℝ)]]

/-- The float edge normals nl_m = tF m × tF (m+1). -/
noncomputable def nF (m : Fin 3) : Vec3 := cross (tF m) (tF (m + 1))

/-- The pair-frame rotations. -/
noncomputable def MA (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := rotZ a
noncomputable def MB (b z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := rotY z * rotZ (b + π)

/-- Float pair-frame vectors. -/
noncomputable def VAF (a : ℝ) (m : Fin 3) : Vec3 := MA a *ᵥ tF m
noncomputable def NAF (a : ℝ) (m : Fin 3) : Vec3 := MA a *ᵥ nF m
noncomputable def VBF (b z : ℝ) (m : Fin 3) : Vec3 := MB b z *ᵥ tF m
noncomputable def NBF (b z : ℝ) (m : Fin 3) : Vec3 := MB b z *ᵥ nF m

theorem min2_den (xs : List ℝ) (x y : IExpr) :
    (IExpr.mul (.sub (.add x y) (.abs (.sub x y))) (.rat (1 / 2))).denote xs =
      min (x.denote xs) (y.denote xs) := by
  simp only [IExpr.denote]
  rcases le_total (x.denote xs) (y.denote xs) with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; push_cast; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; push_cast; ring

/-- The float vin quantity: vertex q of B against the three normals of A. -/
noncomputable def vinBAF (a b z : ℝ) (q : Fin 3) : ℝ :=
  min (min (dot (NAF a 0) (VBF b z q)) (dot (NAF a 1) (VBF b z q))) (dot (NAF a 2) (VBF b z q))

set_option maxHeartbeats 1000000 in
theorem vinB0A_den (a b z : ℝ) : vinB0A.denote [a, b, z] = vinBAF a b z 0 := by
  simp only [vinB0A, min2_den, vinBAF]
  congr 2 <;>
    simp [IExpr.denote, nA0x, nA0y, nA1x, nA1y, nA2x, nA2y, vB0x, vB0y, vB0z, NAF, VBF, MA, MB, nF,
      tF, sF, cF, hF, cross, dot, rotZ, rotY, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Real.cos_add_pi, Real.sin_add_pi, Matrix.mul_apply] <;>
    ring

/-- The float cross quantity for edge i of A and edge j of B. -/
noncomputable def crossF (a b z : ℝ) (i j : Fin 3) : ℝ :=
  min (min (-(dot (NAF a i) (VBF b z j) * dot (NAF a i) (VBF b z (j + 1))))
      (-(dot (NBF b z j) (VAF a i) * dot (NBF b z j) (VAF a (i + 1)))))
    (dot (NBF b z j) (VAF a i - VAF a (i + 1)) * dot (NAF a i) (VBF b z (j + 1) - VBF b z j))

set_option maxHeartbeats 2000000 in
theorem crossA0B0_den (a b z : ℝ) : crossA0B0.denote [a, b, z] = crossF a b z 0 0 := by
  simp only [crossA0B0, min2_den, crossF]
  congr 2 <;>
    simp [IExpr.denote, nA0x, nA0y, vA0x, vA0y, vA1x, vA1y, nB0x, nB0y, nB0z, vB0x, vB0y, vB0z,
      vB1x, vB1y, vB1z, NAF, VBF, NBF, VAF, MA, MB, nF, tF, sF, cF, hF, cross, dot, rotZ, rotY,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_add_pi, Real.sin_add_pi,
      Matrix.mul_apply] <;>
    ring

end N6.Tab
