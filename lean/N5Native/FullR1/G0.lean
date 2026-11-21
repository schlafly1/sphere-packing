/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.GenAndChk2
/-! second-chance checker `gc2`; cells, estimated 1.00 h -/
namespace N5Native.FullR1
open N5Native N5F64
def c_1273 : UnitB := ⟨true, [⟨108023163569201557, 113187804032455045⟩, ⟨37729268010818348, 42445426512170641⟩, ⟨110842592685983155, 113503949212661518⟩, ⟨190286265865982406, 193448494182414187⟩, ⟨114500636187750104, 118381340548350783⟩, ⟨347109265699528801, 349978795845787316⟩, ⟨221659449563557794, 226375608064910089⟩, ⟨113187804032455044, 169781706048682566⟩]⟩
theorem ok2_1273 : genAndChk2 c_1273 = true := by native_decide
end N5Native.FullR1
