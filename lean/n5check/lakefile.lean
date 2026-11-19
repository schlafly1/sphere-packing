import Lake
open Lake DSL

/-! The compiled far-search checker. It links only `N5Far.Comp` (Lean core, no Mathlib): the very same
constants (`chkWith`, `runSteps`, `cellOK`, `killOK`, `inCollar`, `rootBox`, …) that the proofs in
`N5Far.Tree` / `N5Far.Main` are about. -/
package n5check where
  moreLeancArgs := #["-O3"]

lean_lib N5FarComp where
  srcDir := ".."
  roots := #[`N5Far.Comp]

@[default_target]
lean_exe n5check where
  root := `N5Check

lean_exe bench where
  root := `Bench
