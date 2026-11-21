import N5Pilot.Loc.P2_3
set_option maxRecDepth 100000
namespace N5Pilot.Loc
open N5Pilot
theorem part1_1_ok : checkPart blocks1_1 B3_1 E1 H1_0 H1_1 = true := by
  decide +kernel
theorem part1_1_deg : degOK blocks1_1 B3_1 = true := by decide +kernel
end N5Pilot.Loc
