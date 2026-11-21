import N5Pilot.Slab_m10.P2_3
set_option maxRecDepth 100000
namespace N5Pilot.Slab_m10
open N5Pilot
theorem part1_2_ok : checkPart blocks1_2 [] [] H1_1 H1_2 = true := by
  decide +kernel
theorem part1_2_deg : degOK blocks1_2 [] = true := by decide +kernel
end N5Pilot.Slab_m10
