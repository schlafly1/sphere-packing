/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.Assemble
import N5Native.FullR1.C64
set_option maxRecDepth 1000000
namespace N5Native.FullR1
open N5Native N5F64
def pu_24 : UnitB := ⟨true, [⟨102858523105948069, 113187804032455045⟩, ⟨0, 75458536021636697⟩, ⟨102858523105948069, 174946346511936183⟩, ⟨149177297752369262, 250368603878186234⟩, ⟨146757028635953741, 148173109459502311⟩, ⟨250368603878186234, 349978795845787316⟩, ⟨150917072043273376, 226375608064910089⟩, ⟨282969510081137611, 339563412097365133⟩]⟩
def pt_24 : TopT := (.leaf c_5047)
theorem acc_p24 : Acc pu_24 := topT_acc pu_24 pt_24 (by decide) ⟨genAndChk_acc _ ok_5047, trivial⟩
end N5Native.FullR1
