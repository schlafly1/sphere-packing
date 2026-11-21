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

lemma scaleE4 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 4 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 4 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE4 : (ExE 4).ok = true ∧ (ExE 4).deg ≤ 7 := by decide +kernel
theorem eqE4 : polyEq (ExE 4).toP redE4 = true := by decide +kernel
theorem negE4 : negChk redE4 = true := by decide +kernel

/-- non-touching edge function 4 is negative on the whole Cayley box -/
theorem edgeNeg4 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 4 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE4.1 okE4.2).2
  rw [ExE_ev, scaleE4] at e
  have h := negChk_sound _ negE4 y hy
  rw [← polyEq_sound _ _ eqE4 y, e] at h
  nlinarith

lemma scaleE5 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 5 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 5 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE5 : (ExE 5).ok = true ∧ (ExE 5).deg ≤ 7 := by decide +kernel
theorem eqE5 : polyEq (ExE 5).toP redE5 = true := by decide +kernel
theorem negE5 : negChk redE5 = true := by decide +kernel

/-- non-touching edge function 5 is negative on the whole Cayley box -/
theorem edgeNeg5 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 5 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE5.1 okE5.2).2
  rw [ExE_ev, scaleE5] at e
  have h := negChk_sound _ negE5 y hy
  rw [← polyEq_sound _ _ eqE5 y, e] at h
  nlinarith

lemma scaleE6 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 6 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 6 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE6 : (ExE 6).ok = true ∧ (ExE 6).deg ≤ 7 := by decide +kernel
theorem eqE6 : polyEq (ExE 6).toP redE6 = true := by decide +kernel
theorem negE6 : negChk redE6 = true := by decide +kernel

/-- non-touching edge function 6 is negative on the whole Cayley box -/
theorem edgeNeg6 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 6 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE6.1 okE6.2).2
  rw [ExE_ev, scaleE6] at e
  have h := negChk_sound _ negE6 y hy
  rw [← polyEq_sound _ _ eqE6 y, e] at h
  nlinarith

lemma scaleE7 (y : ℕ → ℝ) : Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD 7 (0, 0, 0, 0, 0)) =
    20000 ^ 4 * 512 * edgeNum 7 (fun i => RHO i * y i) := by
  simp only [Ht, edgeNum, nrmT, edg, edgeTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, getD_12, getD_13, getD_14, getD_15, getD_16, getD_17, getD_18, getD_19, getD_20, getD_21, getD_22, getD_23, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem okE7 : (ExE 7).ok = true ∧ (ExE 7).deg ≤ 7 := by decide +kernel
theorem eqE7 : polyEq (ExE 7).toP redE7 = true := by decide +kernel
theorem negE7 : negChk redE7 = true := by decide +kernel

/-- non-touching edge function 7 is negative on the whole Cayley box -/
theorem edgeNeg7 (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : edgeNum 7 (fun i => RHO i * y i) < 0 := by
  have e := (toP_sound y _ okE7.1 okE7.2).2
  rw [ExE_ev, scaleE7] at e
  have h := negChk_sound _ negE7 y hy
  rw [← polyEq_sound _ _ eqE7 y, e] at h
  nlinarith

end N5Pilot.Geom
