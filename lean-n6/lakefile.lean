import Lake
open Lake DSL

/-! N=6 congruent spherical triangles (Lean 4.36 subproject).
Copyright (c) 2026 Roger Schlafly. Apache-2.0.

realfp (github schlafly1/realfp) is pinned at commit c437938 (branch wip-wleaf: dedup + shared-DAG tapes for wleaf problems, approved by Roger 2026-12-14; not merged to main); its
Mathlib-dependent layer lives in the `RealFPMathlib` subdirectory, which in turn pins Mathlib
v4.36.0 (fc4f59e) through realfp's lake-manifest.json. -/

package «n6lean» where
  moreLeanArgs := #["-DautoImplicit=false"]
  weakLeanArgs := #["-M8500"]
  moreLinkArgs := #["-lm"]
  allowNonModules := true

require realfp_mathlib from git
  "https://github.com/schlafly1/realfp" @ "c437938d247818013cb9f352789774e637c6beb5" / "RealFPMathlib"

@[default_target]
lean_lib N6 where
  globs := #[.andSubmodules `N6]

/-- Axiom audit (not a default target). -/
lean_lib N6Axioms where
  roots := #[`N6Axioms]
