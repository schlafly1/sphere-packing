/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The gen_local.py geometry denotes the frames of N6/Star.lean: V0 = refVerts, RD3[k] = frameD3 k
(at the parameters starParam), and body k = frameD3 k · Rx Ry Rz.
-/
import N6.Local.Denote
import N6.Star
import N6.Exist.Rot

namespace N6.LocalW

open Real Interval64 Interval64.KF RealFP RealFP.Grid SphereTriangles Matrix

set_option linter.concreteInstances false
variable [ExtTbl] [ExtSem] (xs : List ℝ)

/-- The parameters read from slots 15, 16, 17. -/
noncomputable def θx : ℝ := xs.getD 15 0
noncomputable def tx : ℝ := xs.getD 16 0
noncomputable def φx : ℝ := xs.getD 17 0

theorem srE_d : srE.denote xs = √((1 - edgeCosOfAngle (θx xs)) * 2 / 3) := by
  simp only [srE, caE, cE, TH, d_eMul, d_eSub, d_rat, IExpr.denote, edgeCosOfAngle, θx]
  congr 1; push_cast; ring

theorem crE_d : crE.denote xs = √(1 - (√((1 - edgeCosOfAngle (θx xs)) * 2 / 3)) ^ 2) := by
  simp only [crE, d_eSub, d_eMul, d_rat, IExpr.denote, srE_d]
  congr 1; push_cast; ring

theorem s3h_d : s3h.denote xs = √3 / 2 := by
  simp only [s3h, s3, hE, d_eMul, IExpr.denote]; push_cast; ring

theorem dv_V0 (p : Fin 3) : dv xs (V0.getD p []) = refVerts (θx xs) p := by
  fin_cases p <;> ext i <;> fin_cases i <;>
    simp [V0, dv, g3, refVerts, srE_d, crE_d, s3h_d, hE] <;> ring

@[simp] theorem g3_0 (a b c : IExpr) : g3 [a, b, c] 0 = a := rfl
@[simp] theorem g3_1 (a b c : IExpr) : g3 [a, b, c] 1 = b := rfl
@[simp] theorem g3_2 (a b c : IExpr) : g3 [a, b, c] 2 = c := rfl
@[simp] theorem row_0 (a b c : V3) : row [a, b, c] 0 = a := rfl
@[simp] theorem row_1 (a b c : V3) : row [a, b, c] 1 = b := rfl
@[simp] theorem row_2 (a b c : V3) : row [a, b, c] 2 = c := rfl

theorem dv_N0 (a : Fin 3) :
    dv xs (N0.getD a []) = cross (refVerts (θx xs) a) (refVerts (θx xs) (a + 1)) := by
  fin_cases a
  · show dv xs (crossE (V0.getD 0 []) (V0.getD 1 [])) = _
    rw [dv_cross]; exact congrArg₂ cross (dv_V0 xs 0) (dv_V0 xs 1)
  · show dv xs (crossE (V0.getD 1 []) (V0.getD 2 [])) = _
    rw [dv_cross]; exact congrArg₂ cross (dv_V0 xs 1) (dv_V0 xs 2)
  · show dv xs (crossE (V0.getD 2 []) (V0.getD 0 [])) = _
    rw [dv_cross]; exact congrArg₂ cross (dv_V0 xs 2) (dv_V0 xs 0)

theorem dM_R0 : dM xs R0 = N6.R0 (tx xs) (φx xs) := by
  rw [R0, dM_mm, dM_RyM, dM_RzM]; rfl

theorem dv_nE : dv xs nE = N6.R0 (tx xs) (φx xs) *ᵥ cross (refVerts (θx xs) 2) (refVerts (θx xs) 0) := by
  rw [nE, dv_mv, dM_R0]; exact congrArg _ (dv_N0 xs 2)

theorem uE_eq : uE = [.div (g3 nE 1) rhoE, eNeg (.div (g3 nE 0) rhoE), .rat 0] := rfl

theorem dv_uE : dv xs uE = c2Axis (θx xs) (tx xs) (φx xs) := by
  have h0 : (g3 nE 0).denote xs = (dv xs nE) 0 := rfl
  have h1 : (g3 nE 1).denote xs = (dv xs nE) 1 := rfl
  have hr : rhoE.denote xs = √((dv xs nE) 0 ^ 2 + (dv xs nE) 1 ^ 2) := by
    simp only [rhoE, IExpr.denote, d_eAdd, d_eMul, h0, h1, sq]
  rw [dv_nE] at hr h0 h1
  ext i; fin_cases i <;> simp only [dv, uE_eq, g3_0, g3_1, g3_2, IExpr.denote, d_eNeg, hr, h0, h1,
    c2Axis] <;> simp [neg_div]

theorem C2_eq : C2 = [[eSub (eMul (.rat 2) (eMul (g3 uE 0) (g3 uE 0))) (.rat 1),
      eSub (eMul (.rat 2) (eMul (g3 uE 0) (g3 uE 1))) (.rat 0),
      eSub (eMul (.rat 2) (eMul (g3 uE 0) (g3 uE 2))) (.rat 0)],
    [eSub (eMul (.rat 2) (eMul (g3 uE 1) (g3 uE 0))) (.rat 0),
      eSub (eMul (.rat 2) (eMul (g3 uE 1) (g3 uE 1))) (.rat 1),
      eSub (eMul (.rat 2) (eMul (g3 uE 1) (g3 uE 2))) (.rat 0)],
    [eSub (eMul (.rat 2) (eMul (g3 uE 2) (g3 uE 0))) (.rat 0),
      eSub (eMul (.rat 2) (eMul (g3 uE 2) (g3 uE 1))) (.rat 0),
      eSub (eMul (.rat 2) (eMul (g3 uE 2) (g3 uE 2))) (.rat 1)]] := rfl

theorem dM_C2 : dM xs C2 = N6.C2 (θx xs) (tx xs) (φx xs) := by
  have hu0 : (g3 uE 0).denote xs = c2Axis (θx xs) (tx xs) (φx xs) 0 := by rw [← dv_uE]; rfl
  have hu1 : (g3 uE 1).denote xs = c2Axis (θx xs) (tx xs) (φx xs) 1 := by rw [← dv_uE]; rfl
  have hu2 : (g3 uE 2).denote xs = c2Axis (θx xs) (tx xs) (φx xs) 2 := by rw [← dv_uE]; rfl
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [dM, C2_eq, row_0, row_1, row_2, g3_0, g3_1, g3_2, d_eSub, d_eMul, d_rat, hu0, hu1, hu2,
      N6.C2] <;> simp <;> ring

theorem dM_R120 : dM xs R120 = rotZ (2 * π / 3) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dM, R120, row, g3, rotZ, s3h_d, hE, cos_two_pi_div_three, sin_two_pi_div_three] <;> norm_num

theorem dM_R240 : dM xs R240 = rotZ (4 * π / 3) := by
  rw [R240, dM_mm, dM_R120, rotZ_add]; congr 1; ring

theorem dM_RD3 (h : (θx xs, tx xs, φx xs) = starParam) (k : Fin 6) :
    dM xs (RD3.getD k []) = frameD3 k := by
  have e1 : θx xs = starParam.1 := by rw [← h]
  have e2 : tx xs = starParam.2.1 := by rw [← h]
  have e3 : φx xs = starParam.2.2 := by rw [← h]
  fin_cases k <;> simp only [RD3, frameD3] <;>
    simp [dM_mm, dM_R0, dM_R120, dM_R240, dM_C2, e1, e2, e3, Matrix.mul_assoc]

/-- The body frame of triangle k (k = 0: the reference frame). -/
noncomputable def BM (k : Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  Fin.cases (frameD3 0) (fun j : Fin 5 => frameD3 j.succ * rotX (xs.getD (3 * j) 0) *
    rotY (xs.getD (3 * j + 1) 0) * rotZ (xs.getD (3 * j + 2) 0)) k

theorem dv_body (h : (θx xs, tx xs, φx xs) = starParam) (k : Fin 6) (v : V3) :
    dv xs (body k v) = BM xs k *ᵥ dv xs v := by
  induction k using Fin.cases with
  | zero =>
    have e := dM_RD3 xs h 0
    simp only [Fin.val_zero] at e
    simp only [body, if_pos, dv_mv, BM, Fin.cases_zero, Fin.val_zero, e]
  | succ j =>
    have e := dM_RD3 xs h j.succ
    simp only [Fin.val_succ] at e
    have h3 : 3 * (j.val + 1) - 3 = 3 * j.val := by omega
    have h2 : 3 * (j.val + 1) - 2 = 3 * j.val + 1 := by omega
    have h1 : 3 * (j.val + 1) - 1 = 3 * j.val + 2 := by omega
    simp only [body, Fin.val_succ, Nat.add_one_ne_zero, if_false, dv_mv, e, dv_rx, dv_ry, dv_rz,
      IExpr.denote, h1, h2, h3, BM, Fin.cases_succ, Matrix.mulVec_mulVec, Matrix.mul_assoc]

end N6.LocalW
