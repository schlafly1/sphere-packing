/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.GenAndChk
/-! cells, estimated 0.96 h -/
namespace N5Native.FullR1
open N5Native N5F64
def c_59 : UnitB := ⟨true, [⟨102858523105948069, 113187804032455045⟩, ⟨37729268010818348, 56593902016227522⟩, ⟨102858523105948069, 120880478957445097⟩, ⟨187124037549550626, 199772950815277748⟩, ⟨102858523105948069, 120880478957445097⟩, ⟨325076247853887045, 337527521849837180⟩, ⟨212227132560853205, 226375608064910089⟩, ⟨0, 56593902016227522⟩]⟩
theorem ok_59 : genAndChk c_59 = true := by native_decide
end N5Native.FullR1
