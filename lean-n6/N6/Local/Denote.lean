/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Denotations of the wexpr-style builders of N6/Local/WProb.lean: vectors and matrices of
expressions denote the real vectors and matrices of N6/Defs.lean.
-/
import N6.Local.WProb
import N6.Defs
import RealFPMathlib.IntervalSound

namespace N6.LocalW

open Interval64 Interval64.KF RealFP RealFP.Grid SphereTriangles Matrix

set_option linter.concreteInstances false
variable [ExtTbl] [ExtSem] (xs : List ℝ)

theorem isRat_eq {a : IExpr} {q : Rat} (h : isRat a q = true) : a = .rat q := by
  cases a <;> simp_all [isRat]

@[simp] theorem d_rat (q : Rat) : (IExpr.rat q).denote xs = (q : ℝ) := by simp [IExpr.denote]

@[simp] theorem d_eNeg (a : IExpr) : (eNeg a).denote xs = -a.denote xs := by
  unfold eNeg; split_ifs with h
  · rw [isRat_eq h]; simp
  · simp [IExpr.denote]

@[simp] theorem d_eAdd (a b : IExpr) : (eAdd a b).denote xs = a.denote xs + b.denote xs := by
  unfold eAdd; split_ifs with h1 h2
  · rw [isRat_eq h1]; simp
  · rw [isRat_eq h2]; simp
  · simp [IExpr.denote]

@[simp] theorem d_eSub (a b : IExpr) : (eSub a b).denote xs = a.denote xs - b.denote xs := by
  unfold eSub; split_ifs with h1 h2
  · rw [isRat_eq h1]; simp
  · rw [isRat_eq h2]; simp
  · simp [IExpr.denote]

@[simp] theorem d_eMul (a b : IExpr) : (eMul a b).denote xs = a.denote xs * b.denote xs := by
  unfold eMul; split_ifs with h1 h2 h3
  · rcases Bool.or_eq_true _ _ ▸ h1 with h | h <;> rw [isRat_eq h] <;> simp
  · rw [isRat_eq h2]; simp
  · rw [isRat_eq h3]; simp
  · simp [IExpr.denote]

/-- The real vector of a list of three expressions. -/
noncomputable def dv (v : V3) : Vec3 := ![(g3 v 0).denote xs, (g3 v 1).denote xs, (g3 v 2).denote xs]

/-- The real matrix of a 3 × 3 list of expressions. -/
noncomputable def dM (M : M3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(g3 (row M 0) 0).denote xs, (g3 (row M 0) 1).denote xs, (g3 (row M 0) 2).denote xs;
     (g3 (row M 1) 0).denote xs, (g3 (row M 1) 1).denote xs, (g3 (row M 1) 2).denote xs;
     (g3 (row M 2) 0).denote xs, (g3 (row M 2) 1).denote xs, (g3 (row M 2) 2).denote xs]

theorem dotE_eq (u v : V3) :
    dotE u v = eAdd (eAdd (eAdd (.rat 0) (eMul (g3 u 0) (g3 v 0))) (eMul (g3 u 1) (g3 v 1)))
      (eMul (g3 u 2) (g3 v 2)) := rfl

theorem d_dotE (u v : V3) : (dotE u v).denote xs = dot (dv xs u) (dv xs v) := by
  rw [dotE_eq]; simp [dot, dv]

theorem mv_eq (M : M3) (v : V3) : mv M v = [dotE (row M 0) v, dotE (row M 1) v, dotE (row M 2) v] :=
  rfl

theorem dv_mv (M : M3) (v : V3) : dv xs (mv M v) = dM xs M *ᵥ dv xs v := by
  rw [mv_eq]; ext i; fin_cases i <;>
    simp [dv, dM, g3, d_dotE, dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem mm_eq (A B : M3) : mm A B =
    [[dotE (row A 0) [g3 (row B 0) 0, g3 (row B 1) 0, g3 (row B 2) 0],
      dotE (row A 0) [g3 (row B 0) 1, g3 (row B 1) 1, g3 (row B 2) 1],
      dotE (row A 0) [g3 (row B 0) 2, g3 (row B 1) 2, g3 (row B 2) 2]],
     [dotE (row A 1) [g3 (row B 0) 0, g3 (row B 1) 0, g3 (row B 2) 0],
      dotE (row A 1) [g3 (row B 0) 1, g3 (row B 1) 1, g3 (row B 2) 1],
      dotE (row A 1) [g3 (row B 0) 2, g3 (row B 1) 2, g3 (row B 2) 2]],
     [dotE (row A 2) [g3 (row B 0) 0, g3 (row B 1) 0, g3 (row B 2) 0],
      dotE (row A 2) [g3 (row B 0) 1, g3 (row B 1) 1, g3 (row B 2) 1],
      dotE (row A 2) [g3 (row B 0) 2, g3 (row B 1) 2, g3 (row B 2) 2]]] := rfl

theorem dM_mm (A B : M3) : dM xs (mm A B) = dM xs A * dM xs B := by
  rw [mm_eq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [dv, dM, g3, row, d_dotE, dot, Matrix.mul_apply, Fin.sum_univ_three]

theorem dv_cross (a b : V3) : dv xs (crossE a b) = cross (dv xs a) (dv xs b) := by
  ext i; fin_cases i <;> simp [dv, crossE, g3, cross]

theorem dv_rx (a : IExpr) (v : V3) : dv xs (rx a v) = rotX (a.denote xs) *ᵥ dv xs v := by
  ext i; fin_cases i <;>
    simp [dv, rx, g3, rotX, Matrix.mulVec, dotProduct, Fin.sum_univ_three, IExpr.denote] <;> ring

theorem dv_ry (a : IExpr) (v : V3) : dv xs (ry a v) = rotY (a.denote xs) *ᵥ dv xs v := by
  ext i; fin_cases i <;>
    simp [dv, ry, g3, rotY, Matrix.mulVec, dotProduct, Fin.sum_univ_three, IExpr.denote] <;> ring

theorem dv_rz (a : IExpr) (v : V3) : dv xs (rz a v) = rotZ (a.denote xs) *ᵥ dv xs v := by
  ext i; fin_cases i <;>
    simp [dv, rz, g3, rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, IExpr.denote] <;> ring

theorem dM_RyM (a : IExpr) : dM xs (RyM (.sin a) (.cos a)) = rotY (a.denote xs) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dM, RyM, g3, row, rotY, IExpr.denote]

theorem dM_RzM (a : IExpr) : dM xs (RzM (.sin a) (.cos a)) = rotZ (a.denote xs) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dM, RzM, g3, row, rotZ, IExpr.denote]

end N6.LocalW
