/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
a4 Obligation A, numeric part: interval enclosures (realfp evalI, native_decide) of the exact
reference-triangle constants sin R, cos R, (√3/2) sin R at θ_t, within 2^-49 of the binary64
constants used by the pair-table atoms.
-/
import RealFPGridNative
import RealFPMathlib.IntervalSound

namespace N6.Tab.ObA

open Interval64 Interval64.KF RealFP

def th : ℚ := 3772935759425915 / 2251799813685248
def eC : IExpr := .div (.cos (.rat th)) (.sub (.rat 1) (.cos (.rat th)))
def eS : IExpr := .sqrt (.mul (.sub (.rat 1) eC) (.rat (2 / 3)))
def eCr : IExpr := .sqrt (.sub (.rat 1) (.mul eS eS))
def eH : IExpr := .mul (.div (.sqrt (.rat 3)) (.rat 2)) eS

def u : ℚ := 1 / 2 ^ 49
def sF : ℚ := 7694487575752545 / 9007199254740992
def cF : ℚ := 4682360447594397 / 9007199254740992
def hF : ℚ := 30010284248767384379484113166645 / 40564819207303340847894502572032

theorem eS_lo : (evalI [] eS).loGe (sF - u) = true := by native_decide
theorem eS_hi : (evalI [] eS).hiLe (sF + u) = true := by native_decide
theorem eCr_lo : (evalI [] eCr).loGe (cF - u) = true := by native_decide
theorem eCr_hi : (evalI [] eCr).hiLe (cF + u) = true := by native_decide
theorem eH_lo : (evalI [] eH).loGe (hF - u) = true := by native_decide
theorem eH_hi : (evalI [] eH).hiLe (hF + u) = true := by native_decide

theorem eC_lo : (evalI [] eC).loGe (-1 / 10) = true := by native_decide
theorem eC_hi : (evalI [] eC).hiLe (-9 / 100) = true := by native_decide

end N6.Tab.ObA
