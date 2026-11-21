/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.Assemble
import N5Native.FullR1.C74
import N5Native.FullR1.C279
set_option maxRecDepth 1000000
namespace N5Native.FullR1
open N5Native N5F64
def pu_10 : UnitB := ⟨true, [⟨102858523105948069, 113187804032455045⟩, ⟨0, 75458536021636697⟩, ⟨102858523105948069, 174946346511936183⟩, ⟨47985991626552290, 149177297752369262⟩, ⟨102858523105948069, 174946346511936183⟩, ⟨250368603878186234, 449588987813388398⟩, ⟨150917072043273376, 226375608064910089⟩, ⟨113187804032455044, 226375608064910089⟩]⟩
def pt_10 : TopT := (.split 5 349978795845787316 (.leaf c_1080) (.leaf c_1081))
theorem acc_p10 : Acc pu_10 := topT_acc pu_10 pt_10 (by decide) ⟨genAndChk_acc _ ok_1080, genAndChk_acc _ ok_1081, trivial⟩
end N5Native.FullR1
