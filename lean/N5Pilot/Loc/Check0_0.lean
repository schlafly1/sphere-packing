import N5Pilot.Loc.P2_3
set_option maxRecDepth 100000
namespace N5Pilot.Loc
open N5Pilot
theorem part0_0_ok : checkPart blocks0_0 [] [] [] H0_0 = true := by
  decide +kernel
theorem part0_0_deg : degOK blocks0_0 [] = true := by decide +kernel
end N5Pilot.Loc
