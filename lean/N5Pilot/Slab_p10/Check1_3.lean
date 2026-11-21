import N5Pilot.Slab_p10.P2_3
set_option maxRecDepth 100000
namespace N5Pilot.Slab_p10
open N5Pilot
theorem part1_3_ok : checkPart blocks1_3 [] [] H1_2 out1 = true := by
  decide +kernel
theorem part1_3_deg : degOK blocks1_3 [] = true := by decide +kernel
end N5Pilot.Slab_p10
