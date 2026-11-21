/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.Assemble
import N5Native.FullR1.C267
set_option maxRecDepth 1000000
namespace N5Native.FullR1
open N5Native N5F64
def pu_25 : UnitB := ⟨true, [⟨102858523105948069, 113187804032455045⟩, ⟨0, 75458536021636697⟩, ⟨102858523105948069, 174946346511936183⟩, ⟨149177297752369262, 250368603878186234⟩, ⟨148173109459502311, 151194081883072593⟩, ⟨250368603878186234, 349978795845787316⟩, ⟨150917072043273376, 226375608064910089⟩, ⟨282969510081137611, 339563412097365133⟩]⟩
def pt_25 : TopT := (.leaf c_5048)
theorem acc_p25 : Acc pu_25 := topT_acc pu_25 pt_25 (by decide) ⟨genAndChk_acc _ ok_5048, trivial⟩
end N5Native.FullR1
