/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Geom.EdgeRed
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
namespace N5Pilot.Geom
open N5Pilot

lemma scaleE8 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 8 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 8 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE8 : (ExE 8).ok = true ∧ (ExE 8).deg ≤ 7 := by decide +kernel
theorem eqE8 : polyEq (ExE 8).toP redE8 = true := by decide +kernel
theorem negE8 : negChk redE8 = true := by decide +kernel

/-- non-touching edge function 8 is negative on the whole Cayley box -/
theorem edgeNeg8 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 8 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE8.1 okE8.2).2
  rw [ExE_ev, scaleE8] at e
  have h := negChk_sound _ negE8 y hy
  rw [← polyEq_sound _ _ eqE8 y, e] at h
  nlinarith

lemma scaleE9 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 9 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 9 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE9 : (ExE 9).ok = true ∧ (ExE 9).deg ≤ 7 := by decide +kernel
theorem eqE9 : polyEq (ExE 9).toP redE9 = true := by decide +kernel
theorem negE9 : negChk redE9 = true := by decide +kernel

/-- non-touching edge function 9 is negative on the whole Cayley box -/
theorem edgeNeg9 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 9 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE9.1 okE9.2).2
  rw [ExE_ev, scaleE9] at e
  have h := negChk_sound _ negE9 y hy
  rw [← polyEq_sound _ _ eqE9 y, e] at h
  nlinarith

lemma scaleE10 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 10 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 10 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE10 : (ExE 10).ok = true ∧ (ExE 10).deg ≤ 7 := by decide +kernel
theorem eqE10 : polyEq (ExE 10).toP redE10 = true := by decide +kernel
theorem negE10 : negChk redE10 = true := by decide +kernel

/-- non-touching edge function 10 is negative on the whole Cayley box -/
theorem edgeNeg10 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 10 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE10.1 okE10.2).2
  rw [ExE_ev, scaleE10] at e
  have h := negChk_sound _ negE10 y hy
  rw [← polyEq_sound _ _ eqE10 y, e] at h
  nlinarith

lemma scaleE11 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 11 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 11 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE11 : (ExE 11).ok = true ∧ (ExE 11).deg ≤ 7 := by decide +kernel
theorem eqE11 : polyEq (ExE 11).toP redE11 = true := by decide +kernel
theorem negE11 : negChk redE11 = true := by decide +kernel

/-- non-touching edge function 11 is negative on the whole Cayley box -/
theorem edgeNeg11 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 11 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE11.1 okE11.2).2
  rw [ExE_ev, scaleE11] at e
  have h := negChk_sound _ negE11 y hy
  rw [← polyEq_sound _ _ eqE11 y, e] at h
  nlinarith

end N5Pilot.Geom
