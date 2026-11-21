/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Geom.Contact
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
namespace N5Pilot.Geom
open N5Pilot

lemma scale3 (y : ℕ → ℝ) : Hk opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) 3 =
    20000 ^ 4 * 512 * contactNum 3 (fun i => RHO i * y i) := by
  simp only [Hk, contactNum, nrm, inc, incTab, List.getD_cons_zero, List.getD_cons_succ, getD_1, getD_2, getD_3, getD_4, getD_5, getD_6, getD_7, getD_8, getD_9, getD_10, getD_11, gdot, gcnum, gadd, gsmul, gcross, Ops.sub, gvert, gvecK, pget, V8tab, grv, gmatV, A2tab, gzeta, offTab, opsR, val, rvec, axis, vtx, cayleyNum, dot, cross, smul, vadd, RHO, rhoNum, s3, Nat.reduceAdd, Nat.reduceMod]
  push_cast
  ring

theorem ok3 : (ExK 3).ok = true ∧ (ExK 3).deg ≤ 7 := by decide +kernel

theorem chk3 : polyEq (scaleP (1 * 20000 ^ 4 * 512) Common.gC3) (scaleP (32000000000000000 * 10) (ExK 3).toP) = true := by
  decide +kernel

/-- geometry link for contact 3: the certificate polynomial `gC3` is `dC / SCALE_3` times the Cayley numerator
of contact function 3, evaluated at `z = RHO ⊙ y` -/
theorem link3 (y : ℕ → ℝ) :
    evp Common.gC3 y = ((32000000000000000 * 10 : ℝ) / 1) * contactNum 3 (fun i => RHO i * y i) := by
  have e := polyEq_sound _ _ chk3 y
  rw [evp_scaleP, evp_scaleP, (toP_sound y _ ok3.1 ok3.2).2, ExK_ev, scale3] at e
  push_cast at e ⊢
  linarith

end N5Pilot.Geom
