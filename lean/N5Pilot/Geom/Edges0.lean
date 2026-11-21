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

lemma scaleE0 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 0 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 0 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE0 : (ExE 0).ok = true ∧ (ExE 0).deg ≤ 7 := by decide +kernel
theorem eqE0 : polyEq (ExE 0).toP redE0 = true := by decide +kernel
theorem negE0 : negChk redE0 = true := by decide +kernel

/-- non-touching edge function 0 is negative on the whole Cayley box -/
theorem edgeNeg0 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 0 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE0.1 okE0.2).2
  rw [ExE_ev, scaleE0] at e
  have h := negChk_sound _ negE0 y hy
  rw [← polyEq_sound _ _ eqE0 y, e] at h
  nlinarith

lemma scaleE1 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 1 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 1 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE1 : (ExE 1).ok = true ∧ (ExE 1).deg ≤ 7 := by decide +kernel
theorem eqE1 : polyEq (ExE 1).toP redE1 = true := by decide +kernel
theorem negE1 : negChk redE1 = true := by decide +kernel

/-- non-touching edge function 1 is negative on the whole Cayley box -/
theorem edgeNeg1 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 1 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE1.1 okE1.2).2
  rw [ExE_ev, scaleE1] at e
  have h := negChk_sound _ negE1 y hy
  rw [← polyEq_sound _ _ eqE1 y, e] at h
  nlinarith

lemma scaleE2 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 2 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 2 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE2 : (ExE 2).ok = true ∧ (ExE 2).deg ≤ 7 := by decide +kernel
theorem eqE2 : polyEq (ExE 2).toP redE2 = true := by decide +kernel
theorem negE2 : negChk redE2 = true := by decide +kernel

/-- non-touching edge function 2 is negative on the whole Cayley box -/
theorem edgeNeg2 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 2 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE2.1 okE2.2).2
  rw [ExE_ev, scaleE2] at e
  have h := negChk_sound _ negE2 y hy
  rw [← polyEq_sound _ _ eqE2 y, e] at h
  nlinarith

lemma scaleE3 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 3 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 3 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE3 : (ExE 3).ok = true ∧ (ExE 3).deg ≤ 7 := by decide +kernel
theorem eqE3 : polyEq (ExE 3).toP redE3 = true := by decide +kernel
theorem negE3 : negChk redE3 = true := by decide +kernel

/-- non-touching edge function 3 is negative on the whole Cayley box -/
theorem edgeNeg3 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 3 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE3.1 okE3.2).2
  rw [ExE_ev, scaleE3] at e
  have h := negChk_sound _ negE3 y hy
  rw [← polyEq_sound _ _ eqE3 y, e] at h
  nlinarith

end N5Pilot.Geom
