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

lean_exe checkatoms where
  root := `CheckAtoms

@[default_target]
lean_lib NGonN3 where
  globs := #[.andSubmodules `NGonN3]

@[default_target]
lean_lib PentagonN3 where
  globs := #[.andSubmodules `PentagonN3]

@[default_target]
lean_lib RP2 where
  globs := #[.submodules `RP2]

/-- N = 5 far search: `N5Far.farSearchClaimRoot_of_chk` (an accepted certificate tree implies the far
search's claim). `N5Pilot` holds the 37 modules of the N5Pilot project that this needs (definitions and
the root-box lemmas; `N5Pilot/SP` copies the sphere-packing definitions). -/
@[default_target]
lean_lib N5Pilot where
  globs := #[.submodules `N5Pilot]

@[default_target]
lean_lib N5Far where
  globs := #[.submodules `N5Far]

/-- Pilot and toy files that use `native_decide` (they trust the Lean compiler). Not a default target:
build with `lake build Experimental`. Nothing in the default targets imports these modules. -/
lean_lib Experimental where
  globs := #[.submodules `Experimental]
