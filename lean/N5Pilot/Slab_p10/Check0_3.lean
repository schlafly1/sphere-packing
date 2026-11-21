import N5Pilot.Slab_p10.P2_3
set_option maxRecDepth 100000
namespace N5Pilot.Slab_p10
open N5Pilot
theorem part0_3_ok : checkPart blocks0_3 [] [] H0_2 out0 = true := by
  decide +kernel
theorem part0_3_deg : degOK blocks0_3 [] = true := by decide +kernel
end N5Pilot.Slab_p10
