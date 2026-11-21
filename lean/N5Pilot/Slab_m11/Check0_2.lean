import N5Pilot.Slab_m11.P2_3
set_option maxRecDepth 100000
namespace N5Pilot.Slab_m11
open N5Pilot
theorem part0_2_ok : checkPart blocks0_2 [] [] H0_1 H0_2 = true := by
  decide +kernel
theorem part0_2_deg : degOK blocks0_2 [] = true := by decide +kernel
end N5Pilot.Slab_m11
