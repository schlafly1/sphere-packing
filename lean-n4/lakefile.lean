/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lake
open Lake DSL

/-! Four squares, exact optimality (Lean 4.36 subproject; see README.md).

The square model and the 0.01-theorem infrastructure come from the `FourSquares` and `SphereTriangles`
sources of `../lean`, compiled again here with Lean 4.36 and Mathlib v4.36.0, as in `../lean-realfp`.
realfp (github schlafly1/realfp) is pinned at e1cf52c, the same commit as `../lean-n6`; its Mathlib-dependent
layer `RealFPMathlib` pins Mathlib v4.36.0 (fc4f59e).  Nothing imports realfp yet; it is required now so that
the certificate replays (global table and chunks, shell, center) can be added without a repin. -/

package «n4exact» where
  moreLeanArgs := #["-DautoImplicit=false"]
  moreLinkArgs := #["-lm"]
  allowNonModules := true

require realfp_mathlib from git
  "https://github.com/schlafly1/realfp" @ "e1cf52ce76a5e366e4994d2165572a87f531bccb" / "RealFPMathlib"

/-- The four-squares sources of `../lean` (found through imports; not a default target). -/
lean_lib SPFourSquares where
  srcDir := "../lean"
  roots := #[`FourSquares]

lean_lib SPSphereTriangles where
  srcDir := "../lean"
  roots := #[`SphereTriangles]

@[default_target]
lean_lib FourSqExact where
  globs := #[.andSubmodules `FourSqExact]

/-- Axiom audit (not a default target). -/
lean_lib FourSqExactAxioms where
  roots := #[`FourSqExactAxioms]
