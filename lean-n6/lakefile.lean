import Lake
open Lake DSL

/-! N=6 congruent spherical triangles (Lean 4.36 subproject).
Copyright (c) 2026 Roger Schlafly. Apache-2.0.

realfp (github schlafly1/realfp) is pinned at commit 710c5a4 (main, 2026-12-14); its
Mathlib-dependent layer lives in the `RealFPMathlib` subdirectory, which in turn pins Mathlib
v4.36.0 (fc4f59e) through realfp's lake-manifest.json. -/

package «n6lean» where
  moreLeanArgs := #["-DautoImplicit=false"]
  weakLeanArgs := #["-M8500"]
  moreLinkArgs := #["-lm"]
  allowNonModules := true

require realfp_mathlib from git
  "https://github.com/schlafly1/realfp" @ "710c5a45fd5d9336ed8a5c5d2f5cb7189e475d57" / "RealFPMathlib"

@[default_target]
lean_lib N6 where
  globs := #[.andSubmodules `N6]

/-- Axiom audit (not a default target). -/
lean_lib N6Axioms where
  roots := #[`N6Axioms]
