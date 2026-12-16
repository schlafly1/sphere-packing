/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Replay of math's wleaf certificate for the local problem PL (local_L25, |c| ≤ 60°).

The tree is not committed (78 MB): run scripts/fetch_local25w.sh, which puts it at
certs/local25w.hex (gitignored) and checks its sha256
1bd88fa23785fe9a17302c1a961930f5a0616cc4b27ed5cd4f13e839993ee88c. hex_sha re-checks that digest
in Lean. The digest is not needed for soundness: cert_ok is checked on whatever file is there.

cert_ok runs realfp's C checker rfg_check_w (checkGridWT, = checkGridW by rfl) under native_decide,
so it trusts the compiler and c/grid_w.c (with grid_x.c and libm) to compute checkGridW.
-/
import N6.Local.FromCert
import RealFPGridX.Sha256

namespace N6.LocalW

set_option profiler true
set_option profiler.threshold 1000

open Interval64 Interval64.KF RealFP RealFP.Grid

/-- The certificate file as committed by math (with its trailing newline). -/
def hexFile : String := include_str "../../certs/local25w.hex"

/-- The tree: the file without the trailing newline (78,304,247 hex digits). -/
def hexL : String := (hexFile.splitOn "\n").headD ""

theorem hex_sha :
    Sha256.hex hexFile.toUTF8 = "1bd88fa23785fe9a17302c1a961930f5a0616cc4b27ed5cd4f13e839993ee88c" := by
  native_decide

/-- The C checker's data for PL (tapes with deduplicated side conditions, wip-wleaf). -/
def DL : WData PL [] := WData.build PL []

theorem cert_ok : checkGridWT DL 0 hexL ((boxes bsL).map toIC) = true := by native_decide

theorem cert_L (ys : List ℝ) (h : InBoxes ys bsL) : WHolds PL [] ys :=
  proveW DL (by simp) (by simp) bsL 0 hexL cert_ok ys h

end N6.LocalW
