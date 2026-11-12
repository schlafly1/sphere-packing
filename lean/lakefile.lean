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

lean_exe checkatoms where
  root := `CheckAtoms
