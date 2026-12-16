/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The tape validator on the local problem PL: the prebuilt tapes of `DL` (`WData.build PL []`, the
untrusted builder) are checked by realfp's proved validator `WV.builderValid` (RealFPGridX/WTapeCheck.lean),
with witnesses from the untrusted generator `WV.genWits`. `tapes_valid` is the `Bool` check, by
`native_decide`; `builderOK_L` turns it into the builder obligation `BuilderOK DL`.

`cert_L_pure` is the pure-Lean replay of the certificate: given that the pure checker `checkGridWPureF` accepts
the tree `hexL` of N6/Local/Cert.lean, `WHolds PL [] ys` holds on the box. It does not read the certificate
file and does not use the C checker; the hypothesis `checkGridWPureF DL 0 hexL … = true` is left open here
(the full 78 MB tree in the pure path takes hours). No C code is in the trusted base of these theorems.
-/
import N6.Local.WProb
import RealFPGridXSound.WPureValid
import RealFPGridX.WTapeGen

namespace N6.LocalW

open Interval64 Interval64.Spec Interval64.KF RealFP RealFP.Grid RealFP.Grid.WPure

set_option linter.concreteInstances false

/-- The C checker's data for PL (as `DL` in N6/Local/Cert.lean, which needs the certificate file). -/
def DLV : WData PL [] := WData.build PL []

set_option profiler true in
/-- The tape validator accepts every prebuilt tape of PL. -/
theorem tapes_valid : WV.builderValid DLV (WV.genWits DLV) = true := by native_decide

/-- The builder obligation for PL, from the validator. -/
theorem builderOK_L : BuilderOK DLV := WV.builderOK_of_valid DLV (WV.genWits DLV) tapes_valid

/-- The pure-Lean certificate replay for PL, given that `checkGridWPureF` accepts the tree. -/
theorem cert_L_pure (hexL : String)
    (h : checkGridWPureF DLV 0 hexL ((boxes bsL).map toIC) = true)
    (ys : List ℝ) (hb : InBoxes ys bsL) : WHolds PL [] ys :=
  proveWPure_valid DLV (WV.genWits DLV) tapes_valid (by simp) (by simp) bsL 0 hexL h ys hb

#print axioms tapes_valid
#print axioms builderOK_L
#print axioms cert_L_pure

end N6.LocalW
