/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.Assemble
import N5Native.FullR1.C209
import N5Native.FullR1.C558
set_option maxRecDepth 1000000
namespace N5Native.FullR1
open N5Native N5F64
def pu_7 : UnitB := ⟨true, [⟨102858523105948069, 113187804032455045⟩, ⟨0, 75458536021636697⟩, ⟨102858523105948069, 174946346511936183⟩, ⟨47985991626552290, 149177297752369262⟩, ⟨102858523105948069, 174946346511936183⟩, ⟨250368603878186234, 449588987813388398⟩, ⟨150917072043273376, 226375608064910089⟩, ⟨0, 113187804032455044⟩]⟩
def pt_7 : TopT := (.split 5 349978795845787316 (.leaf c_7) (.leaf c_8))
theorem acc_p7 : Acc pu_7 := topT_acc pu_7 pt_7 (by decide) ⟨genAndChk_acc _ ok_7, genAndChk_acc _ ok_8, trivial⟩
end N5Native.FullR1
