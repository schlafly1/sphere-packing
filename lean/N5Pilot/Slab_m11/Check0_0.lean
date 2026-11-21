import N5Pilot.Slab_m11.P2_3
set_option maxRecDepth 100000
namespace N5Pilot.Slab_m11
open N5Pilot
theorem part0_0_ok : checkPart blocks0_0 [] [] [] H0_0 = true := by
  decide +kernel
theorem part0_0_deg : degOK blocks0_0 [] = true := by decide +kernel
end N5Pilot.Slab_m11
