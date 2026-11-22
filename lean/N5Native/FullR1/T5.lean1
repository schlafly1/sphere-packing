/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.Assemble
import N5Native.FullR1.C362
set_option maxRecDepth 1000000
namespace N5Native.FullR1
open N5Native N5F64
def pu_5 : UnitB := ⟨true, [⟨102858523105948069, 113187804032455045⟩, ⟨0, 75458536021636697⟩, ⟨102858523105948069, 174946346511936183⟩, ⟨47985991626552290, 452751216129820178⟩, ⟨102858523105948069, 174946346511936183⟩, ⟨41561146793167086, 47985991626552290⟩, ⟨150917072043273376, 226375608064910089⟩, ⟨0, 452751216129820178⟩]⟩
def pt_5 : TopT := (.leaf c_5)
theorem acc_p5 : Acc pu_5 := topT_acc pu_5 pt_5 (by decide) ⟨genAndChk_acc _ ok_5, trivial⟩
end N5Native.FullR1
