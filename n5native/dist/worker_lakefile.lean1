/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lake
open Lake DSL

-- Lakefile of the worker directories in our distributed run (dist/README in ../README.md): only the core-Lean
-- libraries that the cell modules need (no Mathlib; cell modules import N5Native.GenAndChk[2] only).
-- The worker tree holds copies of lean/N5Far/Comp.lean, lean/N5F64/Comp.lean, lean/N5Native/{LP,Gen,GenAndChk,
-- GenAndChk2}.lean and lean/N5Native/FullR1/C*.lean, G*.lean.
package n5proof64 where
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib N5F64Comp where
  roots := #[`N5Far.Comp, `N5F64.Comp]

lean_lib N5Native where
  roots := #[`N5Native.LP, `N5Native.Gen, `N5Native.GenAndChk]
  precompileModules := true

lean_lib N5Native2 where
  roots := #[`N5Native.GenAndChk2]
  precompileModules := true

lean_lib N5NativeFull where
  globs := #[.submodules `N5Native.FullR1]
