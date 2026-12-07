/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lake
open Lake DSL

package «sphere-triangles» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.35.0-rc2"

@[default_target]
lean_lib «SphereTriangles» where
  globs := #[.submodules `SphereTriangles]

/-- **The Palomar entry** (`comparator_all.json`): every theorem that Comparator can check within
the Palomar budget, stated with self-contained definitions. -/
@[default_target]
lean_lib ChallengeAll where
  roots := #[`ChallengeAll]

/-- Proofs for `ChallengeAll`: re-exports the proved theorems (including the light target
`N19Opt.Beats`). -/
lean_lib SolutionAll where
  roots := #[`SolutionAll]

@[default_target]
lean_lib Challenge where
  roots := #[`Challenge]

@[default_target]
lean_lib Solution where
  roots := #[`Solution]

@[default_target]
lean_lib ChallengeNGon where
  roots := #[`ChallengeNGon]

@[default_target]
lean_lib SolutionNGon where
  roots := #[`SolutionNGon]

/-- Not a default target and not a Palomar submission entry: states the full N=19
collar theorems for an offline Comparator check (`comparator_n19.json`). A
Palomar-like 16 CPU / 32 GiB build of `SolutionN19` exhausts memory, so this
Challenge is kept out of the default `lake build`. The Palomar entry is
`ChallengeAll` (`comparator_all.json`). -/
lean_lib ChallengeN19 where
  roots := #[`ChallengeN19]

/-- Not a default target: re-exports the heavy library `N19Opt`. Build `N19Opt` first with
`../scripts/build_n19opt.sh`. Used only for the offline `comparator_n19.json` check, not
for the Palomar entry. -/
lean_lib SolutionN19 where
  roots := #[`SolutionN19]

@[default_target]
lean_lib ChallengeN19Beats where
  roots := #[`ChallengeN19Beats]

/-- Not a default target: re-exports `N19Opt.Beats`. Used by the offline configuration
`comparator_n19_beats.json` (its theorem is also in the Palomar entry `comparator_all.json`). -/
lean_lib SolutionN19Beats where
  roots := #[`SolutionN19Beats]

lean_exe checkatoms where
  root := `CheckAtoms

@[default_target]
lean_lib NGonN3 where
  globs := #[.andSubmodules `NGonN3]

@[default_target]
lean_lib PentagonN3 where
  globs := #[.andSubmodules `PentagonN3]

/-- Four squares: the conditional reduction behind the certified bound
`R_opt(4) < R_T ≤ R₀ + 1/100` (light; no `native_decide`). The certificate facts are explicit
fields of `FourSquares.CertificateFacts`, checked outside Lean. See `FourSquares/README.md`. -/
@[default_target]
lean_lib FourSquares where
  globs := #[.andSubmodules `FourSquares]

@[default_target]
lean_lib RP2 where
  globs := #[.submodules `RP2]

/-- **N = 19 triangles, collar around the best known packing** (not a default target; see
`../programs/n19_local/README.md`). Main theorems: `SphereTriangles.N19Opt.collar_optimum` and `collar_inf` in
`N19Opt.Collar` (epsilon-bound), `SphereTriangles.N19Opt.Sh.collar_localized` in `N19Opt.Sh.Strict` (localization) and
`SphereTriangles.N19Opt.Kz.collar_unique` in `N19Opt.Kz.AllCerts` (lower bound with a unique candidate, up to gauge),
`collar_strict_max` and `collar_isolated` in `N19Opt.Kz.Attained` (isolated strict local maximum in the collar), and
`SphereTriangles.N19Opt.n19opt_beats_ico` in `N19Opt.Beats`. About 270 modules, including three families of 64 heavy branch modules: `N19Opt.Br.B*` (2-3 minutes, about 4 GB each),
`N19Opt.Sh.Br.S*` (2-4 minutes, up to 9 GB each) and `N19Opt.Kz.C.B*` (5-10 minutes, about 10 GB each). Lake has no
job limit, so build them with `../scripts/build_n19opt.sh` before `lake build N19Opt`. -/
lean_lib N19Opt where
  globs := #[.submodules `N19Opt]

/-! ## N = 5 triangles (see `../n5native/README.md`)

The N = 5 proof uses `native_decide`, which Palomar's Comparator does not accept, so it is outside the
Palomar comparison. Its sources (`N5Pilot/`, `N5Far/`, `N5F64/`, `N5Native/`) do not use Lean's module
system, and Palomar requires every `.lean` file in a submitted repository to be a module. They are therefore
stored with the extension `.lean1`. Run `../scripts/restore_n5.sh` (or `restore_n5.ps1`) to rename them back
to `.lean` before building any library below; none of them is a default target.

`N5Pilot`: definitions, the local certificate chain and `N5Pilot.AC.n5_from_far_root` /
`n5_unique_from_far_root` (about 830 modules, mostly generated; not a default target, because the full chain
takes hours and one module needs about 14.5 GB of RAM). -/
lean_lib N5Pilot where
  globs := #[.submodules `N5Pilot]

/-- The checker definitions in core Lean (no Mathlib): `N5Far.Comp` (the interval checker `chk`) and `N5F64.Comp`
(the same checker on native 64-bit fixed point). A separate library because `N5NativeCode` is precompiled and
loads the shared library of each library it imports; keeping Mathlib out of this one keeps that small. -/
lean_lib N5Comp where
  roots := #[`N5Far.Comp, `N5F64.Comp]

/-- Proofs about `N5Far.Comp`, ending in `N5Far.farSearchClaimRoot_of_chk` (an accepted certificate tree implies
the far-search claim). -/
lean_lib N5Far where
  roots := #[`N5Far.Iv, `N5Far.Trig, `N5Far.Geo, `N5Far.Geo2, `N5Far.Cell, `N5Far.Ball, `N5Far.Q2, `N5Far.QChk,
    `N5Far.Tree, `N5Far.Main]

/-- Soundness of the 64-bit checker `N5F64.Comp`, ending in `N5F64.farSearchClaimRoot_of_chk`. -/
lean_lib N5F64 where
  globs := #[.submodules `N5F64.Proof]

/-- The fused planner + checker `genAndChk` and the second-chance checker `genAndChk2` (core Lean, no Mathlib).
The planner (`LP`, `Gen`) is untrusted: every proposal is re-decided by the proved `N5F64` checks.
Precompiled, so that `native_decide` runs native code. -/
lean_lib N5NativeCode where
  roots := #[`N5Native.LP, `N5Native.Gen, `N5Native.GenAndChk, `N5Native.GenAndChk2]
  precompileModules := true

/-- Soundness of `genAndChk` / `genAndChk2` and the top-tree composition (kernel-checked, standard axioms). -/
lean_lib N5NativeSound where
  roots := #[`N5Native.Sound, `N5Native.Sound2, `N5Native.TopTree]

/-- **The N = 5 proof** (not a default target): `N5Native.FullR1.n5` and `n5_unique`. Builds the full N5Pilot chain
and the 600 cell modules `N5Native.FullR1.C<k>` / `G<k>`, each `genAndChk … = true` by `native_decide`
(about 540 core-hours in total). Build with `lake build N5NativeProof`; see `../n5native/README.md`. -/
lean_lib N5NativeProof where
  globs := #[.one `N5Native.RootData, .one `N5Native.Assemble, .one `N5Native.Final,
    .one `N5Native.FinalUnique, .one `N5Native.Optimal, .submodules `N5Native.FullR1]

/-- Untrusted tooling: unit-file parsing and the `n5shard` planner dry run used by `n5native/tools/refine.py`. -/
lean_lib N5NativeTools where
  roots := #[`N5Native.UnitFile]

lean_exe n5shard where
  root := `N5Native.Shard
  moreLinkArgs := #["-O3"]
