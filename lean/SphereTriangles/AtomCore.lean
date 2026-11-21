/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Core-only (no Mathlib) integer overlap-atom checker, so that `lake exe checkatoms` links only
   the Lean runtime. Soundness: `SphereTriangles.OverlapCert.not_disjoint_of_atomCheckZ`.
   Data: vertices `A k i / D`, `B k i / D`, witness `P i / Dp` (exact unit vector: P·P = Dp²),
   radius `E / D`. -/
module


@[expose] public section

namespace AtomCore

abbrev ZV := Fin 3 → Int

def mk3 (x y z : Int) : ZV := fun i => if i.val = 0 then x else if i.val = 1 then y else z

def dotZ (u v : ZV) : Int := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def crossZ (u v : ZV) : ZV := mk3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

def triCheckZ (A : Fin 3 → ZV) (P : ZV) (D Dp E : Int) : Bool :=
  decide (E * (2 * D + E) * Dp < dotZ (crossZ (A 1) (A 2)) P) &&
  decide (E * (2 * D + E) * Dp < dotZ (crossZ (A 2) (A 0)) P) &&
  decide (E * (2 * D + E) * Dp < dotZ (crossZ (A 0) (A 1)) P)

def atomCheckZ (A B : Fin 3 → ZV) (P : ZV) (D Dp E : Int) : Bool :=
  decide (0 < D) && decide (0 < Dp) && decide (0 ≤ E) && decide (dotZ P P = Dp * Dp) &&
  triCheckZ A P D Dp E && triCheckZ B P D Dp E

end AtomCore
