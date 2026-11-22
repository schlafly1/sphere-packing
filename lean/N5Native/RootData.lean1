/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.GenAndChk
/-!
# The root split (t₄ = 120°, `d = 6`) and its two halves, as exact `Int64` boxes (from the driver's r0/r1 unit
files, `n5bench --print`). The standard half `r0` is one small unit: proved here by `native_decide`.
-/
namespace N5Native
open N5F64

def mRoot : Int64 := 150917072043273376

/-- standard-frame half (rfar unit `r0`) -/
def uR0 : UnitB := ⟨false, [⟨102858523105948069, 113187804032455045⟩, ⟨0, 75458536021636697⟩,
  ⟨102858523105948069, 174946346511936183⟩, ⟨0, 452751216129820178⟩, ⟨102858523105948069, 174946346511936183⟩,
  ⟨0, 452751216129820178⟩, ⟨102858523105948069, 150917072043273376⟩, ⟨0, 452751216129820178⟩]⟩

/-- south-frame half (rfar unit `r1`) -/
def uR1 : UnitB := ⟨true, [⟨102858523105948069, 113187804032455045⟩, ⟨0, 75458536021636697⟩,
  ⟨102858523105948069, 174946346511936183⟩, ⟨0, 452751216129820178⟩, ⟨102858523105948069, 174946346511936183⟩,
  ⟨0, 452751216129820178⟩, ⟨150917072043273376, 226375608064910089⟩, ⟨0, 452751216129820178⟩]⟩

theorem root_hb0 : boxEq (setHi rootBox 6 mRoot) uR0.box = true := by decide
theorem root_hb1 : boxEq (setLo rootBox 6 mRoot) uR1.box = true := by decide

/-- the whole standard half, fused generator + checker -/
theorem r0_ok : genAndChk uR0 = true := by native_decide

end N5Native
