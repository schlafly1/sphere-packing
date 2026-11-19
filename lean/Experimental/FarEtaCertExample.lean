/-
`native_decide` smoke test for `SphereTriangles.FarEtaCert.eta_close`, moved out of the default build.
Part of the non-default library `Experimental`.
-/
module

public import SphereTriangles.FarEtaCert
public meta import SphereTriangles.FarEtaCert

@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.Far SphereTriangles.IV SphereTriangles.IntervalTrig

/-- Smoke test (data from python/n5_eta_cert.py). -/
example : Close ((zyzInv (3/10 : ℚ) (11/10 : ℚ) (-2/5 : ℚ)).comp (zyz (2 : ℚ) (9/10 : ℚ) (7/10 : ℚ)))
    (zyz (985609/375000 : ℚ) (4132751/3000000 : ℚ) (-421/1000 : ℚ)) (17499/50000000000 : ℚ) :=
  eta_close (by native_decide)

end SphereTriangles.Far.G1
