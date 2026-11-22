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

lemma scaleE20 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 20 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 20 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE20 : (ExE 20).ok = true ∧ (ExE 20).deg ≤ 7 := by decide +kernel
theorem eqE20 : polyEq (ExE 20).toP redE20 = true := by decide +kernel
theorem negE20 : negChk redE20 = true := by decide +kernel

/-- non-touching edge function 20 is negative on the whole Cayley box -/
theorem edgeNeg20 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 20 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE20.1 okE20.2).2
  rw [ExE_ev, scaleE20] at e
  have h := negChk_sound _ negE20 y hy
  rw [← polyEq_sound _ _ eqE20 y, e] at h
  nlinarith

lemma scaleE21 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 21 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 21 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE21 : (ExE 21).ok = true ∧ (ExE 21).deg ≤ 7 := by decide +kernel
theorem eqE21 : polyEq (ExE 21).toP redE21 = true := by decide +kernel
theorem negE21 : negChk redE21 = true := by decide +kernel

/-- non-touching edge function 21 is negative on the whole Cayley box -/
theorem edgeNeg21 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 21 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE21.1 okE21.2).2
  rw [ExE_ev, scaleE21] at e
  have h := negChk_sound _ negE21 y hy
  rw [← polyEq_sound _ _ eqE21 y, e] at h
  nlinarith

lemma scaleE22 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 22 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 22 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE22 : (ExE 22).ok = true ∧ (ExE 22).deg ≤ 7 := by decide +kernel
theorem eqE22 : polyEq (ExE 22).toP redE22 = true := by decide +kernel
theorem negE22 : negChk redE22 = true := by decide +kernel

/-- non-touching edge function 22 is negative on the whole Cayley box -/
theorem edgeNeg22 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 22 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE22.1 okE22.2).2
  rw [ExE_ev, scaleE22] at e
  have h := negChk_sound _ negE22 y hy
  rw [← polyEq_sound _ _ eqE22 y, e] at h
  nlinarith

lemma scaleE23 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 23 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 23 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE23 : (ExE 23).ok = true ∧ (ExE 23).deg ≤ 7 := by decide +kernel
theorem eqE23 : polyEq (ExE 23).toP redE23 = true := by decide +kernel
theorem negE23 : negChk redE23 = true := by decide +kernel

/-- non-touching edge function 23 is negative on the whole Cayley box -/
theorem edgeNeg23 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 23 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE23.1 okE23.2).2
  rw [ExE_ev, scaleE23] at e
  have h := negChk_sound _ negE23 y hy
  rw [← polyEq_sound _ _ eqE23 y, e] at h
  nlinarith

end N5Pilot.Geom
