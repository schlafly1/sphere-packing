/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
realfp `IExpr` versions of E1, E2 and the fold determinant D, over the variables
[θ, t, φ] = [var 0, var 1, var 2], with proofs that they denote the definitions of N6/Defs.lean.
-/
import N6.Defs
import RealFPMathlib.Krawczyk

namespace N6.Center

open Real SphereTriangles Interval64.KF RealFP

set_option linter.concreteInstances false

/-! ### Vector and matrix helpers over `IExpr` -/

def dotE (u v : Fin 3 → IExpr) : IExpr :=
  .add (.add (.mul (u 0) (v 0)) (.mul (u 1) (v 1))) (.mul (u 2) (v 2))

def crossE (u v : Fin 3 → IExpr) : Fin 3 → IExpr :=
  ![.sub (.mul (u 1) (v 2)) (.mul (u 2) (v 1)),
    .sub (.mul (u 2) (v 0)) (.mul (u 0) (v 2)),
    .sub (.mul (u 0) (v 1)) (.mul (u 1) (v 0))]

def mulVecE (M : Fin 3 → Fin 3 → IExpr) (v : Fin 3 → IExpr) : Fin 3 → IExpr :=
  fun i => .add (.add (.mul (M i 0) (v 0)) (.mul (M i 1) (v 1))) (.mul (M i 2) (v 2))

def rotYE (a : IExpr) : Fin 3 → Fin 3 → IExpr :=
  ![![.cos a, .rat 0, .sin a], ![.rat 0, .rat 1, .rat 0], ![.neg (.sin a), .rat 0, .cos a]]

def rotZE (a : IExpr) : Fin 3 → Fin 3 → IExpr :=
  ![![.cos a, .neg (.sin a), .rat 0], ![.sin a, .cos a, .rat 0], ![.rat 0, .rat 0, .rat 1]]

section denote
variable [ExtTbl] [ExtSem] (xs : List ℝ)

/-- Denotation of a vector of expressions. -/
noncomputable def dv (u : Fin 3 → IExpr) : Vec3 := fun i => (u i).denote xs
/-- Denotation of a matrix of expressions. -/
noncomputable def dm (M : Fin 3 → Fin 3 → IExpr) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (M i j).denote xs

theorem dotE_denote (u v : Fin 3 → IExpr) : (dotE u v).denote xs = dot (dv xs u) (dv xs v) := by
  simp [dotE, dot, dv, IExpr.denote]

theorem crossE_denote (u v : Fin 3 → IExpr) : dv xs (crossE u v) = cross (dv xs u) (dv xs v) := by
  funext i; fin_cases i <;> simp [crossE, cross, dv, IExpr.denote]

theorem mulVecE_denote (M : Fin 3 → Fin 3 → IExpr) (v : Fin 3 → IExpr) :
    dv xs (mulVecE M v) = (dm xs M).mulVec (dv xs v) := by
  funext i; simp [mulVecE, dv, dm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, IExpr.denote]

theorem rotYE_denote (a : IExpr) : dm xs (rotYE a) = rotY (a.denote xs) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotYE, rotY, dm, IExpr.denote]

theorem rotZE_denote (a : IExpr) : dm xs (rotZE a) = rotZ (a.denote xs) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotZE, rotZ, dm, IExpr.denote]

end denote

/-! ### The antiprism expressions -/

def vθ : IExpr := .var 0
def vt : IExpr := .var 1
def vφ : IExpr := .var 2

/-- `edgeCosOfAngle θ`. -/
def caE : IExpr := .div (.cos vθ) (.sub (.rat 1) (.cos vθ))
def srE : IExpr := .sqrt (.div (.mul (.sub (.rat 1) caE) (.rat 2)) (.rat 3))
def crE : IExpr := .sqrt (.sub (.rat 1) (.pow srE 2))
def s3E : IExpr := .sqrt (.rat 3)

def refE (p : Fin 3) : Fin 3 → IExpr :=
  ![![srE, .rat 0, crE],
    ![.div (.neg srE) (.rat 2), .mul (.div s3E (.rat 2)) srE, crE],
    ![.div (.neg srE) (.rat 2), .neg (.mul (.div s3E (.rat 2)) srE), crE]] p

def T0E (p : Fin 3) : Fin 3 → IExpr := mulVecE (rotYE vt) (mulVecE (rotZE vφ) (refE p))

/-- `-(2π/3)`. -/
def m120E : IExpr := .neg (.div (.mul (.rat 2) .pi) (.rat 3))

def e1 : IExpr := dotE (crossE (T0E 1) (T0E 2)) (mulVecE (rotZE m120E) (T0E 1))

def e2 : IExpr :=
  let n2 := crossE (T0E 2) (T0E 0)
  let n0 := crossE (T0E 0) (T0E 1)
  let cg := IExpr.neg (n2 1)
  let sg := n2 0
  .add (.mul (n0 0) (.sub (.div cg (.rat 2)) (.div (.mul sg s3E) (.rat 2))))
    (.mul (n0 1) (.add (.div sg (.rat 2)) (.div (.mul cg s3E) (.rat 2))))

/-- D = ∂ₜE1 ∂_φE2 - ∂_φE1 ∂ₜE2, with realfp's symbolic derivative. -/
def dE : IExpr := .sub (.mul (e1.deriv 1) (e2.deriv 2)) (.mul (e1.deriv 2) (e2.deriv 1))

section denote2
variable [ExtTbl] [ExtSem] (θ t φ : ℝ)

theorem refE_denote (p : Fin 3) : dv [θ, t, φ] (refE p) = refVerts θ p := by
  funext i
  fin_cases p <;> fin_cases i <;>
    simp [refE, refVerts, dv, srE, crE, caE, s3E, vθ, edgeCosOfAngle, IExpr.denote]

theorem T0E_denote (p : Fin 3) : dv [θ, t, φ] (T0E p) = T0 θ t φ p := by
  rw [T0E, mulVecE_denote, mulVecE_denote, rotYE_denote, rotZE_denote, refE_denote, T0, R0,
    Matrix.mulVec_mulVec]
  rfl

theorem e1_denote : e1.denote [θ, t, φ] = E1 θ t φ := by
  have hm : m120E.denote [θ, t, φ] = -(2 * π / 3) := by simp [m120E, IExpr.denote]
  rw [e1, dotE_denote, crossE_denote, mulVecE_denote, rotZE_denote, hm, T0E_denote, T0E_denote]
  rfl

theorem e2_denote : e2.denote [θ, t, φ] = E2 θ t φ := by
  have h0 := congrFun (crossE_denote [θ, t, φ] (T0E 0) (T0E 1))
  have h2 := congrFun (crossE_denote [θ, t, φ] (T0E 2) (T0E 0))
  simp only [dv, T0E_denote] at h0 h2
  have hs : s3E.denote [θ, t, φ] = Real.sqrt 3 := by simp [s3E, IExpr.denote]
  simp only [e2, E2, IExpr.denote, h0, h2, hs]
  push_cast
  ring

end denote2

end N6.Center
