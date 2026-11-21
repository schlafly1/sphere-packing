/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.Assemble
import N5Native.FullR1.C488
set_option maxRecDepth 1000000
namespace N5Native.FullR1
open N5Native N5F64
def pu_6 : UnitB := ⟨true, [⟨102858523105948069, 113187804032455045⟩, ⟨0, 75458536021636697⟩, ⟨102858523105948069, 174946346511936183⟩, ⟨47985991626552290, 250368603878186234⟩, ⟨102858523105948069, 174946346511936183⟩, ⟨47985991626552290, 250368603878186234⟩, ⟨150917072043273376, 226375608064910089⟩, ⟨0, 226375608064910089⟩]⟩
def pt_6 : TopT := (.leaf c_6)
theorem acc_p6 : Acc pu_6 := topT_acc pu_6 pt_6 (by decide) ⟨genAndChk_acc _ ok_6, trivial⟩
end N5Native.FullR1
