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
  "https://github.com/schlafly1/realfp" @ "9be30dbb459c4ee022d155d996ce9adf4ce022b2" / "RealFPMathlib"

@[default_target]
lean_lib N6 where
  globs := #[.andSubmodules `N6]

/-- Axiom audit (not a default target). -/
lean_lib N6Axioms where
  roots := #[`N6Axioms]

/-! Pure-checker choices for the local certificate (N6Pure/README.md). None is a default target, and
nothing in N6 imports them. -/

/-- Smoke test of both choices on one small subtree (no certificate file needed). -/
lean_lib N6PureSmoke where
  roots := #[`N6Pure.Smoke]

/-- The certificate tree for the pure choices (needs certs/local25w.hex). -/
lean_lib N6PureCert where
  roots := #[`N6Pure.Cert]

/-- Choice (3): the pure checker on the full certificate with the C interval kernels (normal build). -/
lean_lib N6PureC where
  roots := #[`N6Pure.CheckC]

/-- Choice (2): the pure checker on the full certificate with the pure-Lean interval backend
    (`IV64_BACKEND=pure`, in its own checkout). -/
lean_lib N6PureLean where
  roots := #[`N6Pure.CheckLean]

/-! The main theorems through the pure checkers (N6Pure/README.md). Not default targets. -/

/-- The N6/Statement.lean main theorems from the two certificate statements as hypotheses (no certificate). -/
lean_lib N6PureMainOfCerts where
  globs := #[.one `N6Pure.MainOfCerts, .submodules `N6Pure.Final]

/-- Choice (3): main theorems with the global campaign and the local certificate by the pure checkers, C interval
kernels (needs the realfp `--pure` generated modules and certs/local25w.hex; normal build). -/
lean_lib N6PureMainC where
  roots := #[`N6Pure.MainC]

/-- Choice (2): as N6PureMainC with the pure-Lean interval backend (`IV64_BACKEND=pure`, own checkout). -/
lean_lib N6PureMainLean where
  roots := #[`N6Pure.MainLean]

/-! Batched flat-tape choices (`iv-tape` and `iv-gpu`, N6Pure/README.md). None is a default target,
and nothing in N6 imports them. -/

/-- Smoke test of `iv-tape` on one small subtree (no certificate file needed) + axiom audit. -/
lean_lib N6PureSmokeBatch where
  roots := #[`N6Pure.SmokeBatch]

/-- Local certificate under `iv-tape` (multithreaded CPU flat-tape evaluator; needs certs/local25w.hex). -/
lean_lib N6PureTape where
  roots := #[`N6Pure.CheckTape]

/-- Local certificate under `iv-gpu` (GPU/CPU flat-tape evaluator; needs certs/local25w.hex). -/
lean_lib N6PureGpu where
  roots := #[`N6Pure.CheckGpu]

/-- Main theorems under `iv-tape` (needs `gen_ndfull.py --iv-tape` modules and certs/local25w.hex). -/
lean_lib N6PureMainTape where
  roots := #[`N6Pure.MainTape]

/-- Main theorems under `iv-gpu` (needs `gen_ndfull.py --iv-gpu` modules and certs/local25w.hex; run on a CUDA GPU box). -/
lean_lib N6PureMainGpu where
  roots := #[`N6Pure.MainGpu]
