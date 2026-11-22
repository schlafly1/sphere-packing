/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.Vec
namespace N5Pilot.AC.It13
open N5Pilot.AC

def VD : VData := VDstd
def hS : Fin 3 → ℕ × ℕ := ![(1, 0), (27, 9), (27, 9)]
def hE : Fin 3 → Fin 3 → ℕ × ℕ := fun _ => ![(27, 9), (27, 9), (37, 6)]
lemma hSp : ∀ d, 0 < (hS d).1 := by decide
lemma hEp : ∀ m d, 0 < (hE m d).1 := by decide
noncomputable abbrev PP := VD.prob hS hE
def init : State := ⟨[⟨![-1099511627776, -1099511627776, -1099511627776], ![1099511627776, 1099511627776, 1099511627776]⟩], ![[⟨![-1099511627776, -1099511627776, -1099511627776], ![1099511627776, 1099511627776, 1099511627776]⟩], [⟨![-1099511627776, -1099511627776, -1099511627776], ![1099511627776, 1099511627776, 1099511627776]⟩], [⟨![-1099511627776, -1099511627776, -1099511627776], ![1099511627776, 1099511627776, 1099511627776]⟩]]⟩
end N5Pilot.AC.It13
