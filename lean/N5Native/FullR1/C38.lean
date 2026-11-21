/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.GenAndChk
/-! cells, estimated 0.91 h -/
namespace N5Native.FullR1
open N5Native N5F64
def c_790 : UnitB := ⟨true, [⟨102858523105948069, 113187804032455045⟩, ⟨47161585013522935, 56593902016227522⟩, ⟨111869501031696583, 120880478957445097⟩, ⟨187124037549550626, 199772950815277748⟩, ⟨111174318164378094, 119490113222808119⟩, ⟨349978795845787316, 361852496096808123⟩, ⟨212227132560853205, 226375608064910089⟩, ⟨0, 56593902016227522⟩]⟩
theorem ok_790 : genAndChk c_790 = true := by native_decide
end N5Native.FullR1
