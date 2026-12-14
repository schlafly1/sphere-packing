import Lake
open Lake DSL

/-! N=6 congruent spherical triangles (Lean 4.36 subproject).
Copyright (c) 2026 Roger Schlafly. Apache-2.0.

realfp (github schlafly1/realfp) is pinned at commit 3507a00 (branch wip-wleaf, approved by Roger 2026-12-14; not merged to main); its
Mathlib-dependent layer lives in the `RealFPMathlib` subdirectory, which in turn pins Mathlib
v4.36.0 (fc4f59e) through realfp's lake-manifest.json. -/

package «n6lean» where
  moreLeanArgs := #["-DautoImplicit=false"]
  weakLeanArgs := #["-M8500"]
  moreLinkArgs := #["-lm"]
  allowNonModules := true

require realfp_mathlib from git
  "https://github.com/schlafly1/realfp" @ "3507a009bfdaa6edf8fac1b7bf1d7b2f8d4a3603" / "RealFPMathlib"

@[default_target]
lean_lib N6 where
  globs := #[.andSubmodules `N6]

/-- Axiom audit (not a default target). -/
lean_lib N6Axioms where
  roots := #[`N6Axioms]
