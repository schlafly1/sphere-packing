/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
b3: the flex has a nonzero c₅ component, d_sym(c₅) > 0 (one interval check over StarBox).
-/
import N6.Flex.Body

namespace N6.Flex

open Real SphereTriangles Matrix N6.Exist N6.Center Interval64.KF RealFP RealFP.Roots

set_option linter.concreteInstances false

def transE (M : Fin 3 → Fin 3 → IExpr) : Fin 3 → Fin 3 → IExpr := fun i j => M j i
def subE (A B : Fin 3 → Fin 3 → IExpr) : Fin 3 → Fin 3 → IExpr := fun i j => .sub (A i j) (B i j)
def FdE (i : ℕ) (k : Fin 6) : Fin 3 → Fin 3 → IExpr := fun a b => (frE k a b).deriv i
def WE (i : ℕ) : Fin 3 → Fin 3 → IExpr := matMulE (FdE i 0) (transE (frE 0))
def GE (i : ℕ) (k : Fin 6) : Fin 3 → Fin 3 → IExpr :=
  matMulE (transE (frE k)) (subE (FdE i k) (matMulE (WE i) (frE k)))

def dsymE : IExpr := .add (.mul (e1.deriv 2) (GE 1 5 1 0)) (.mul (.neg (e1.deriv 1)) (GE 2 5 1 0))

theorem dsym_check : checkK dsymE (gGt (KI.ofRat 0).hi) .leaf (boxes bs) = true := by native_decide

theorem frE_x0 (k : Fin 6) : dm x0 (frE k) = RD3 k := frE_denote _ _ _ k

theorem FdE_x0 (i : ℕ) (k : Fin 6) : dm x0 (FdE i k) = Fd i k := by
  ext a b; simp [dm, FdE, Fd, denote_deriv]

theorem transE_dm (xs : List ℝ) (M : Fin 3 → Fin 3 → IExpr) : dm xs (transE M) = (dm xs M)ᵀ := by
  ext a b; rfl

theorem subE_dm (xs : List ℝ) (A B : Fin 3 → Fin 3 → IExpr) :
    dm xs (subE A B) = dm xs A - dm xs B := by
  ext a b; simp [dm, subE, IExpr.denote]

theorem GE_x0 (i : ℕ) (k : Fin 6) : dm x0 (GE i k) = Gd i k := by
  rw [GE, matMulE_denote, transE_dm, subE_dm, matMulE_denote, WE, matMulE_denote, transE_dm,
    FdE_x0, FdE_x0, frE_x0, frE_x0, Gd, Wd]

theorem dsymE_x0 : dsymE.denote x0 = dsym 4 2 := by
  have h1 := congrFun (congrFun (GE_x0 1 5) 1) 0
  have h2 := congrFun (congrFun (GE_x0 2 5) 1) 0
  simp only [dm, Matrix.of_apply] at h1 h2
  simp only [dsymE, IExpr.denote, denote_deriv, dsym, v1, v2, vee]
  rw [h1, h2]; rfl

/-- **b3.** The flex direction has d_sym(c₅) > 0; in particular d_sym ≠ 0. -/
theorem dsym_c5_pos : 0 < dsym 4 2 := by
  have := prove_gt dsymE bs 0 .leaf dsym_check x0 x0_box
  rw [dsymE_x0] at this
  exact_mod_cast this

/-- **b3 (exact contacts).** All 18 active incidences vanish at q*(6): g_m(0) = 0. -/
theorem inc_zero (m : Fin 18) :
    dot (RD3 (incs m).2.2.1 *ᵥ N0 (incs m).2.2.2) (RD3 (incs m).1 *ᵥ V0 (incs m).2.1) = 0 := by
  have h := famInc_eq starParam.1 starParam.2.1 starParam.2.2 famρ_star m
  have hE1 := starParam_spec.2.1
  have hE2 := starParam_spec.2.2.1
  unfold famInc at h
  rw [show (dot (RD3 (incs m).2.2.1 *ᵥ N0 (incs m).2.2.2) (RD3 (incs m).1 *ᵥ V0 (incs m).2.1)) =
    tau starParam.1 starParam.2.1 starParam.2.2 (incs m).2.2.2 from h]
  generalize (incs m).2.2.2 = a
  fin_cases a <;> simp [tau, hE1, hE2]

end N6.Flex
