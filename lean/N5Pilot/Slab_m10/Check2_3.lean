/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Slab_m10.P2_3
set_option maxRecDepth 100000
namespace N5Pilot.Slab_m10
open N5Pilot
theorem part2_3_ok : checkPart blocks2_3 [] [] H2_2 out2 = true := by
  decide +kernel
theorem part2_3_deg : degOK blocks2_3 [] = true := by decide +kernel
end N5Pilot.Slab_m10
