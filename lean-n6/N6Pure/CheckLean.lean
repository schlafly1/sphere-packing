/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The local certificate checked by the pure-Lean checker, choice (2): the pure checker with the pure-Lean interval backend (no C kernels). See N6Pure/README.md.

Not a default target, and not imported by N6 or N6/Statement.lean (`local_L25` there stays proved by the
C checker). Build it with a build with the pure backend, in its own checkout: `IV64_BACKEND=pure lake build N6PureLean`.
The `native_decide` below runs `checkGridWPureF` on the whole 78 MB tree (estimated 3 to 5 days if interpreted; less if compiled, not measured on the full tree).

What is trusted: the Lean kernel, `proveWPure_valid` (proved in realfp, standard axioms), and
`Lean.ofReduceBool` for the three `native_decide` checks (`tapes_valid`, the validator; `hex_sha_pure`, not
needed for soundness; `cert_ok_pureLean`), i.e. the Lean compiler and the compiled code of
realfp's Lean checker and its pure-Lean interval implementations (no C kernels).
The C grid checkers (`checkGridWT`, c/grid_w.c) are not used.

The first command fails the build at once if the interval backend is not the one this file is for.
-/
import N6.Local.PureValid
import N6.Local.FromCert
import N6Pure.Cert

namespace N6.LocalW.Pure

open Interval64 Interval64.Spec Interval64.KF RealFP RealFP.Grid RealFP.Grid.WPure

set_option linter.concreteInstances false

#eval show IO Unit from do
  let n ← Interval64.Directed.backendName
  let b ← Interval64.Directed.backendId ()
  IO.println s!"interval backend: {n}"
  unless b == 2 do
    throw <| IO.userError "N6PureLean needs the pure-Lean interval backend, but this build uses the C kernels. Rebuild with IV64_BACKEND=pure (in a separate checkout: it rebuilds realfp and N6), or build N6PureC instead."

set_option profiler true in
/-- The pure checker accepts the local certificate (pure-Lean interval backend). -/
theorem cert_ok_pureLean : checkGridWPureF DLV 0 hexL ((boxes bsL).map toIC) = true := by native_decide

/-- `WHolds PL` on the box, from the pure checker (`cert_L_pure` with its hypothesis discharged). -/
theorem cert_L_pureLean (ys : List ℝ) (h : InBoxes ys bsL) : WHolds PL [] ys :=
  cert_L_pure hexL cert_ok_pureLean ys h

end N6.LocalW.Pure

namespace N6

open Real SphereTriangles N6.LocalW in
/-- The statement of `local_L25` (N6/Statement.lean), proved through the pure checker instead of the C
checker. -/
theorem local_L25_pureLean (x : Fin 5 → ℝ × ℝ × ℝ)
    (hx : ∀ k, |(x k).1| ≤ deg 2.5 ∧ |(x k).2.1| ≤ deg 2.5 ∧ |(x k).2.2| ≤ deg 60)
    (P : TrianglePacking 6 cosEdgeStar) (hP : ∀ k p, (P.triangles k).v p = bodyVerts x k p) :
    x = 0 :=
  local_L25_of_cert Pure.cert_L_pureLean x hx P hP

#print axioms local_L25_pureLean

end N6
