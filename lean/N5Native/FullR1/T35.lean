/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.Assemble
import N5Native.FullR1.C525
set_option maxRecDepth 1000000
namespace N5Native.FullR1
open N5Native N5F64
def pu_35 : UnitB := ⟨true, [⟨102858523105948069, 113187804032455045⟩, ⟨0, 75458536021636697⟩, ⟨102858523105948069, 174946346511936183⟩, ⟨47985991626552290, 250368603878186234⟩, ⟨102858523105948069, 174946346511936183⟩, ⟨449588987813388398, 452751216129820178⟩, ⟨150917072043273376, 226375608064910089⟩, ⟨226375608064910089, 452751216129820178⟩]⟩
def pt_35 : TopT := (.leaf c_7732)
theorem acc_p35 : Acc pu_35 := topT_acc pu_35 pt_35 (by decide) ⟨genAndChk_acc _ ok_7732, trivial⟩
end N5Native.FullR1
