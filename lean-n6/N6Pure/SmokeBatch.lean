/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Smoke test for `iv-tape` on the same depth-9 subtree (`bsSub`, `subHex`) as `N6Pure/Smoke.lean`,
plus `#print axioms` verification for both `iv-tape` and `iv-gpu` soundness plumbing.
No certificate file or GPU required. Not a default target.
-/
import N6Pure.Smoke
import RealFPGridXSound.WPureBatch
import RealFPGridXSound.XPureBatch

namespace N6.LocalW.PureSmokeBatch

open Interval64 Interval64.Spec Interval64.KF RealFP RealFP.Grid RealFP.Grid.WPure RealFP.Grid.VPure
open N6.LocalW.PureSmoke

set_option linter.concreteInstances false

def ptSub : PackedTapes := packWData DLV

set_option profiler true in
theorem sub_check_tape : checkGridWPureTape DLV ptSub 9 subHex ((boxes bsSub).map toIC) = true := by
  native_decide

theorem sub_holds_tape (ys : List ℝ) (hb : InBoxes ys bsSub) : WHolds PL [] ys :=
  proveWPureTape_valid DLV (WV.genWits DLV) tapes_valid ptSub (by simp) (by simp) bsSub 9 subHex
    sub_check_tape ys hb

/-- Conditional `iv-gpu` soundness on `bsSub` (verifies axiom list without needing a GPU here). -/
theorem sub_holds_gpu_of (h : checkGridWPureGpu DLV ptSub 9 subHex ((boxes bsSub).map toIC) = true)
    (ys : List ℝ) (hb : InBoxes ys bsSub) : WHolds PL [] ys :=
  proveWPureGpu_valid DLV (WV.genWits DLV) tapes_valid ptSub (by simp) (by simp) bsSub 9 subHex h ys hb

#print axioms sub_holds_tape
#print axioms sub_holds_gpu_of

end N6.LocalW.PureSmokeBatch
