/-
Toy AC-3 certificate, moved out of `SphereTriangles/GlobalCertificate.lean` because it uses
`native_decide` (it trusts the compiler, not only the kernel). Part of the non-default
library `Experimental`; nothing in the default build imports it.
-/
module

public import SphereTriangles.GlobalCertificate
public meta import SphereTriangles.GlobalCertificate

@[expose] public section

namespace SphereTriangles

/-- Example concrete 3-ring AC-3 spin-elimination certificate on `M = 6` cyclic spin bins:
    each equatorial pair `(1,2), (2,3), (3,1)` requires a cyclic shift by `+2 (mod 6)` while
    the North-Pole constraint restricts triangle 1 to bin `0`, leaving no consistent cycle
    after propagating `1 ← 2 ← 3 ← 1`. Verified by the Lean 4 kernel via `native_decide`. -/
def exampleEquatorialCycleRelation : Fin 5 → Fin 5 → Fin 6 → Fin 6 → Bool :=
  fun i j x y =>
    if (i.val == 1 && j.val == 2) || (i.val == 2 && j.val == 3) then
      y.val == (x.val + 2) % 6
    else if i.val == 3 && j.val == 1 then
      y.val == (x.val + 1) % 6
    else
      true

def exampleInitialSpinDomain : Fin 5 → Fin 6 → Bool :=
  fun i x => if i.val == 1 then x.val == 0 else true

def exampleArcSchedule : List (Fin 5 × Fin 5) :=
  [(⟨3, by decide⟩, ⟨1, by decide⟩),
   (⟨2, by decide⟩, ⟨3, by decide⟩),
   (⟨1, by decide⟩, ⟨2, by decide⟩)]

theorem example_ac3_certificate_verified :
    ac3BoolDomainEmpty
      (ac3BoolPruneSchedule exampleEquatorialCycleRelation exampleInitialSpinDomain exampleArcSchedule)
      ⟨1, by decide⟩ = true := by
  native_decide

theorem example_ac3_infeasible :
    ¬ ∃ s : Fin 5 → Fin 6,
        (∀ a b : Fin 5, a ≠ b → exampleEquatorialCycleRelation a b (s a) (s b) = true) ∧
        (∀ k : Fin 5, exampleInitialSpinDomain k (s k) = true) := by
  apply ac3BoolCertificate_sound exampleEquatorialCycleRelation exampleInitialSpinDomain
    exampleArcSchedule
  · intro p hp
    fin_cases hp <;> decide
  · exact example_ac3_certificate_verified

end SphereTriangles
