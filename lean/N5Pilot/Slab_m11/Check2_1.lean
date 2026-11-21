/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Slab_m11.P2_3
set_option maxRecDepth 100000
namespace N5Pilot.Slab_m11
open N5Pilot
theorem part2_1_ok : checkPart blocks2_1 B3_2 E2 H2_0 H2_1 = true := by
  decide +kernel
theorem part2_1_deg : degOK blocks2_1 B3_2 = true := by decide +kernel
end N5Pilot.Slab_m11
