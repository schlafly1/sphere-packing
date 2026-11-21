/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.GenAndChk
/-! cells, estimated 0.96 h -/
namespace N5Native.FullR1
open N5Native N5F64
def c_437 : UnitB := ⟨true, [⟨102858523105948069, 113187804032455045⟩, ⟨37729268010818348, 56593902016227522⟩, ⟨120880478957445097, 138902434808942126⟩, ⟨199772950815277748, 225070777346731991⟩, ⟨102858523105948069, 120880478957445097⟩, ⟨325076247853887045, 349978795845787316⟩, ⟨198078657056796321, 226375608064910089⟩, ⟨0, 56593902016227522⟩]⟩
theorem ok_437 : genAndChk c_437 = true := by native_decide
end N5Native.FullR1
