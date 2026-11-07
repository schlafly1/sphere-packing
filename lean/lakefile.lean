import Lake
open Lake DSL

package «sphere-triangles» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.14.0"

@[default_target]
lean_lib «SphereTriangles» where
  globs := #[.submodules `SphereTriangles]

lean_exe checkatoms where
  root := `CheckAtoms
