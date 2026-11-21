/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.Assemble
import N5Native.FullR1.C262
import N5Native.FullR1.C554
set_option maxRecDepth 1000000
namespace N5Native.FullR1
open N5Native N5F64
def pu_31 : UnitB := ⟨true, [⟨102858523105948069, 113187804032455045⟩, ⟨0, 75458536021636697⟩, ⟨102858523105948069, 174946346511936183⟩, ⟨47985991626552290, 149177297752369262⟩, ⟨102858523105948069, 174946346511936183⟩, ⟨250368603878186234, 449588987813388398⟩, ⟨150917072043273376, 226375608064910089⟩, ⟨339563412097365133, 452751216129820178⟩]⟩
def pt_31 : TopT := (.split 5 349978795845787316 (.leaf c_5749) (.leaf c_5750))
theorem acc_p31 : Acc pu_31 := topT_acc pu_31 pt_31 (by decide) ⟨genAndChk_acc _ ok_5749, genAndChk_acc _ ok_5750, trivial⟩
end N5Native.FullR1
