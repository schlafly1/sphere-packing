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

lemma scaleE12 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 12 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 12 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE12 : (ExE 12).ok = true ∧ (ExE 12).deg ≤ 7 := by decide +kernel
theorem eqE12 : polyEq (ExE 12).toP redE12 = true := by decide +kernel
theorem negE12 : negChk redE12 = true := by decide +kernel

/-- non-touching edge function 12 is negative on the whole Cayley box -/
theorem edgeNeg12 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 12 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE12.1 okE12.2).2
  rw [ExE_ev, scaleE12] at e
  have h := negChk_sound _ negE12 y hy
  rw [← polyEq_sound _ _ eqE12 y, e] at h
  nlinarith

lemma scaleE13 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 13 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 13 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE13 : (ExE 13).ok = true ∧ (ExE 13).deg ≤ 7 := by decide +kernel
theorem eqE13 : polyEq (ExE 13).toP redE13 = true := by decide +kernel
theorem negE13 : negChk redE13 = true := by decide +kernel

/-- non-touching edge function 13 is negative on the whole Cayley box -/
theorem edgeNeg13 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 13 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE13.1 okE13.2).2
  rw [ExE_ev, scaleE13] at e
  have h := negChk_sound _ negE13 y hy
  rw [← polyEq_sound _ _ eqE13 y, e] at h
  nlinarith

lemma scaleE14 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 14 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 14 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE14 : (ExE 14).ok = true ∧ (ExE 14).deg ≤ 7 := by decide +kernel
theorem eqE14 : polyEq (ExE 14).toP redE14 = true := by decide +kernel
theorem negE14 : negChk redE14 = true := by decide +kernel

/-- non-touching edge function 14 is negative on the whole Cayley box -/
theorem edgeNeg14 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 14 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE14.1 okE14.2).2
  rw [ExE_ev, scaleE14] at e
  have h := negChk_sound _ negE14 y hy
  rw [← polyEq_sound _ _ eqE14 y, e] at h
  nlinarith

lemma scaleE15 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 15 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 15 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE15 : (ExE 15).ok = true ∧ (ExE 15).deg ≤ 7 := by decide +kernel
theorem eqE15 : polyEq (ExE 15).toP redE15 = true := by decide +kernel
theorem negE15 : negChk redE15 = true := by decide +kernel

/-- non-touching edge function 15 is negative on the whole Cayley box -/
theorem edgeNeg15 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 15 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE15.1 okE15.2).2
  rw [ExE_ev, scaleE15] at e
  have h := negChk_sound _ negE15 y hy
  rw [← polyEq_sound _ _ eqE15 y, e] at h
  nlinarith

end N5Pilot.Geom
