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

lemma scaleE16 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 16 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 16 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE16 : (ExE 16).ok = true ∧ (ExE 16).deg ≤ 7 := by decide +kernel
theorem eqE16 : polyEq (ExE 16).toP redE16 = true := by decide +kernel
theorem negE16 : negChk redE16 = true := by decide +kernel

/-- non-touching edge function 16 is negative on the whole Cayley box -/
theorem edgeNeg16 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 16 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE16.1 okE16.2).2
  rw [ExE_ev, scaleE16] at e
  have h := negChk_sound _ negE16 y hy
  rw [← polyEq_sound _ _ eqE16 y, e] at h
  nlinarith

lemma scaleE17 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 17 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 17 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE17 : (ExE 17).ok = true ∧ (ExE 17).deg ≤ 7 := by decide +kernel
theorem eqE17 : polyEq (ExE 17).toP redE17 = true := by decide +kernel
theorem negE17 : negChk redE17 = true := by decide +kernel

/-- non-touching edge function 17 is negative on the whole Cayley box -/
theorem edgeNeg17 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 17 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE17.1 okE17.2).2
  rw [ExE_ev, scaleE17] at e
  have h := negChk_sound _ negE17 y hy
  rw [← polyEq_sound _ _ eqE17 y, e] at h
  nlinarith

lemma scaleE18 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 18 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 18 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE18 : (ExE 18).ok = true ∧ (ExE 18).deg ≤ 7 := by decide +kernel
theorem eqE18 : polyEq (ExE 18).toP redE18 = true := by decide +kernel
theorem negE18 : negChk redE18 = true := by decide +kernel

/-- non-touching edge function 18 is negative on the whole Cayley box -/
theorem edgeNeg18 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 18 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE18.1 okE18.2).2
  rw [ExE_ev, scaleE18] at e
  have h := negChk_sound _ negE18 y hy
  rw [← polyEq_sound _ _ eqE18 y, e] at h
  nlinarith

lemma scaleE19 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 19 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 19 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE19 : (ExE 19).ok = true ∧ (ExE 19).deg ≤ 7 := by decide +kernel
theorem eqE19 : polyEq (ExE 19).toP redE19 = true := by decide +kernel
theorem negE19 : negChk redE19 = true := by decide +kernel

/-- non-touching edge function 19 is negative on the whole Cayley box -/
theorem edgeNeg19 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 19 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE19.1 okE19.2).2
  rw [ExE_ev, scaleE19] at e
  have h := negChk_sound _ negE19 y hy
  rw [← polyEq_sound _ _ eqE19 y, e] at h
  nlinarith

end N5Pilot.Geom
