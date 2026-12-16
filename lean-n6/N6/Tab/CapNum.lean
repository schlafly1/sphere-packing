/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
a4 (ii), numeric part: cos(zlo) > cos 2r(θ_t) (margin ≈ 9·10^-17), checked with realfp's dyadic
128-bit evaluator (evalQ, native_decide); zlo is the table header's binary64 3ff60277ac037689.
-/
import RealFPGridNative
import RealFPMathlib.I128Dyadic
import RealFPGridXSound.Tab
import RealFPGridN6.Problem6

namespace N6.Tab.CapN

open Interval64 Interval64.KF Interval64.Spec RealFP

def th : ℚ := 3772935759425915 / 2251799813685248
def eC : IExpr := .div (.cos (.rat th)) (.sub (.rat 1) (.cos (.rat th)))
def zlo : ℚ := 6195162497906313 / 4503599627370496
/-- cos zlo - cos2r(c_t). -/
def eG : IExpr :=
  .sub (.cos (.rat zlo)) (.div (.add (.rat 1) (.mul (.rat 5) eC)) (.mul (.rat 3) (.add (.rat 1) eC)))

theorem g128 : Interval128.Dy.checkQ eG (Interval128.Dy.gGt 0) .leaf (Interval128.Dy.boxes []) = true := by
  native_decide

theorem zlo_eq : (bitsToRat? (RealFP.Grid.fb RealFP.N6.P6.hdr6.zlo).toBits).getD 0 = zlo := by
  native_decide

end N6.Tab.CapN
