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

lean_lib RP2 where
  globs := #[.andSubmodules `RP2]
