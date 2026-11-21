/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Slab_m10.P2_3
set_option maxRecDepth 100000
namespace N5Pilot.Slab_m10
open N5Pilot
theorem part0_0_ok : checkPart blocks0_0 [] [] [] H0_0 = true := by
  decide +kernel
theorem part0_0_deg : degOK blocks0_0 [] = true := by decide +kernel
end N5Pilot.Slab_m10
