/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.ShellCheck

/-! # Local shell certificate replay (`n4-exact/local/shell_015.cert`, 77,745 nodes)

This file isolates the single `native_decide` certificate-evaluation step for the 77,745-node local
shell certificate covering `[rhoIn, 3 / 20]` (`rhoIn = 53 / 2500 = 0.0212`, `ρout = 3 / 20 = 0.15`).
All soundness theorems in `ShellCalculus.lean` and `ShellCheck.lean` use standard axioms only
(`[propext, Classical.choice, Quot.sound]`); only `shell_cert_ok` and the theorems that invoke it
depend on `Lean.ofReduceBool` / `Lean.trustCompiler`. -/

namespace FourSqExact

open SphereTriangles SquaresN3 FourSquares

/-- Raw ASCII text of `n4-exact/local/shell_015.cert` (77,745 nodes: 38,872 S, 492 O, 736 C, 37,645 W). -/
def shellCertStr : String := include_str "../../n4-exact/local/shell_015.cert"

/-- **Certificate replay (via `native_decide`):** the 77,745-node shell certificate passes `checkShellStr`. -/
theorem shell_cert_ok : ShellCheck.checkShellStr shellCertStr = true := by
  native_decide

/-- **Existence of a valid `LTree`** over `shellBox (3 / 20)` for `n4LocalModel` on `[rhoIn, 3 / 20]`. -/
theorem n4_shell_valid :
    ∃ lt : LTree, lt.Valid n4LocalModel rhoIn (3 / 20) (shellBox (3 / 20)) :=
  ShellCheck.checkShellStr_valid shellCertStr shell_cert_ok

/-- **No local packings in the shell `(rhoIn, 3 / 20]`.** -/
theorem n4_local_shell_cover :
    ∀ ω, n4LocalModel.Pack ω → nsq ω ≤ (3 / 20 : ℝ) ^ 2 → nsq ω ≤ rhoIn ^ 2 := by
  rcases n4_shell_valid with ⟨lt, hlt⟩
  exact shell_cover (by norm_num) lt hlt

/-- **Unconditional local uniqueness on the collar `InCollar`** (discharging both the center ball
    via `center_ball_unique` and the shell `[rhoIn, 3 / 20]` via `n4_shell_valid`). -/
theorem n4_local_unconditional :
    ∀ x, InCollar x → Packing4At Rstar (gaugeSquare x) →
      CongruentToVerts (sOf Rstar) (tOf Rstar) (gaugeSquare x) candVerts := by
  rcases n4_shell_valid with ⟨lt, hlt⟩
  have hout : rhoC ≤ (3 / 20 : ℝ) := by unfold rhoC; norm_num
  exact local_of_shell_and_center hout lt hlt center_ball_unique

end FourSqExact
