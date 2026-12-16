import Lake
open Lake DSL

/-! N=6 congruent spherical triangles (Lean 4.36 subproject).
Copyright (c) 2026 Roger Schlafly. Apache-2.0.

realfp (github schlafly1/realfp) is pinned at commit d098711 (the merge of wip-wleaf into realfp main, 2026-12-14: opt-in format-5 extensions, dedup + shared-DAG tapes for wleaf problems; same tree as the former pin c437938). Since 2026-12-15 it is pinned at 10a6f77 (realfp main, which includes wip-purecheck: the proved tape validator, needed by N6/Local/PureValid); its
Mathlib-dependent layer lives in the `RealFPMathlib` subdirectory, which in turn pins Mathlib
v4.36.0 (fc4f59e) through realfp's lake-manifest.json. -/

package «n6lean» where
  moreLeanArgs := #["-DautoImplicit=false"]
  weakLeanArgs := #["-M8500"]
  moreLinkArgs := #["-lm"]
  allowNonModules := true

require realfp_mathlib from git
  "https://github.com/schlafly1/realfp" @ "10a6f77a27cbd12a6318419138ac1131904808cb" / "RealFPMathlib"

@[default_target]
lean_lib N6 where
  globs := #[.andSubmodules `N6]

/-- Axiom audit (not a default target). -/
lean_lib N6Axioms where
  roots := #[`N6Axioms]
