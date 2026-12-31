/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Smoke test for the two pure-checker choices (N6Pure/README.md). Not a default target. Build it with
`lake build N6PureSmoke` (choice 3: C interval kernels, the normal build), or with
`IV64_BACKEND=pure lake build N6PureSmoke` in a separate checkout (choice 2: pure-Lean intervals).

It runs the same path as N6Pure/CheckC.lean and N6Pure/CheckLean.lean (`checkGridWPureF` on `DLV` by
`native_decide`, then `proveWPure_valid`), but on one small subtree of the local certificate: the subtree at
depth 9 (582 bits, 146 hex digits) of certs/local25w.hex, with its sub-box `bsSub` (the exact binary64 bounds of
the checker's box there). The result is a theorem on that sub-box only (`WHolds PL [] ys` for
`InBoxes ys bsSub`). It does not need the certificate file.
-/
import N6.Local.PureValid

namespace N6.LocalW.PureSmoke

open Interval64 Interval64.Spec Interval64.KF RealFP RealFP.Grid RealFP.Grid.WPure

set_option linter.concreteInstances false

-- Which interval kernels this build's compiled code (and so `native_decide`) uses.
#eval show IO Unit from do
  let n ← Interval64.Directed.backendName
  let b ← Interval64.Directed.backendId ()
  IO.println s!"interval backend: {n} (id {b})"

/-- The sub-box of the subtree (exact binary64 values, as rationals). -/
def bsSub : List (ℚ × ℚ) := [
    ((-786026416892049 / 18014398509481984 : ℚ), (786026416892049 / 18014398509481984 : ℚ)),
    ((-786026416892049 / 18014398509481984 : ℚ), (786026416892049 / 18014398509481984 : ℚ)),
    ((-2358079250676147 / 2251799813685248 : ℚ), (-3684498829181479 / 9007199254740992 : ℚ)),
    ((-786026416892049 / 18014398509481984 : ℚ), (786026416892049 / 18014398509481984 : ℚ)),
    ((-786026416892049 / 18014398509481984 : ℚ), (786026416892049 / 18014398509481984 : ℚ)),
    ((-2358079250676147 / 2251799813685248 : ℚ), (-2358079250676147 / 4503599627370496 : ℚ)),
    ((-786026416892049 / 18014398509481984 : ℚ), (786026416892049 / 18014398509481984 : ℚ)),
    ((-786026416892049 / 18014398509481984 : ℚ), (786026416892049 / 18014398509481984 : ℚ)),
    ((-2358079250676147 / 4503599627370496 : ℚ), (0 : ℚ)),
    ((-786026416892049 / 18014398509481984 : ℚ), (786026416892049 / 18014398509481984 : ℚ)),
    ((-786026416892049 / 18014398509481984 : ℚ), (786026416892049 / 18014398509481984 : ℚ)),
    ((-2358079250676147 / 4503599627370496 : ℚ), (0 : ℚ)),
    ((-786026416892049 / 18014398509481984 : ℚ), (786026416892049 / 18014398509481984 : ℚ)),
    ((-786026416892049 / 18014398509481984 : ℚ), (786026416892049 / 18014398509481984 : ℚ)),
    ((-2358079250676147 / 4503599627370496 : ℚ), (0 : ℚ)),
    ((3772935759651095 / 2251799813685248 : ℚ), (7545871519302191 / 4503599627370496 : ℚ)),
    ((578635620667003 / 562949953421312 : ℚ), (4629084965336025 / 4503599627370496 : ℚ)),
    ((8183066865430285 / 18014398509481984 : ℚ), (4091533432715143 / 9007199254740992 : ℚ))]

/-- The subtree: the hex digits of certs/local25w.hex that encode it. -/
def subHex : String := "7c9245f55f85fb5fe5f24917d52a8aa2a9fe5f24917d52a8aa2a9fb5fe5f24917d52a8aa2a9fe5f24917d52a8aa2a9f85fb5fe5f24917d57e17ed2e0c67ed318c648df249127c9f27c"

set_option profiler true in
theorem sub_check : checkGridWPureF DLV 9 subHex ((boxes bsSub).map toIC) = true := by native_decide

theorem sub_holds (ys : List ℝ) (hb : InBoxes ys bsSub) : WHolds PL [] ys :=
  proveWPure_valid DLV (WV.genWits DLV) tapes_valid (by simp) (by simp) bsSub 9 subHex sub_check ys hb

#print axioms sub_holds

end N6.LocalW.PureSmoke
