/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lake
open Lake DSL

/-! Four squares with realfp (Lean 4.36).

The main `../lean` package uses Lean 4.35.0-rc2 and has no `native_decide`.  This package
compiles the `FourSquares` sources of `../lean` again, with realfp's Lean 4.36 and Mathlib, and
discharges the realfp hypotheses of `FourSquares.RealfpFacts`:

* `cover` from realfp's campaign theorem (`FourSqRealfp/Pilot4c`, generated, not committed:
  see `README.md` and `gen_pilot.sh`);
* the two numerical box facts with realfp's `interval` tactic. -/

package «foursquares-realfp» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]
  moreLinkArgs := #["-lm"]
  allowNonModules := true

-- realfp at 7920c8941f3086686f3ac461a7dd21f0330e7308, checked out by `setup.sh` into
-- `.lake/realfp` (realfp_mathlib is a subdirectory of the realfp repository, with a path
-- dependency on its parent).
require realfp_mathlib from "./.lake/realfp/RealFPMathlib"

/-- The four-squares sources of `../lean` (not built as a target; found through imports). -/
lean_lib SPFourSquares where
  srcDir := "../lean"
  roots := #[`FourSquares]

lean_lib SPSphereTriangles where
  srcDir := "../lean"
  roots := #[`SphereTriangles]

@[default_target]
lean_lib FourSqRealfp where
  globs := #[.andSubmodules `FourSqRealfp]
