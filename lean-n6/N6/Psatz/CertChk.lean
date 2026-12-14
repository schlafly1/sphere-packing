/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- b5, the certificate checks (native): scalar side conditions and the positive definiteness of
B ± T for every cubic object and slice, and of M = Qs - Γ I - K d dᵀ. -/
import N6.Psatz.CertDefs

namespace N6.Psatz

open Interval64.Mat

def SrawI (m : Fin 18) (j : Fin 15) (r s : Fin 15) : QI := CmI m r s j

def objCOK (j : Fin 15) : Bool :=
  isPD (toBox (plusI (gCQ j) (kCQ j) (symI (CrawI j)))) &&
  isPD (toBox (minusI (gCQ j) (kCQ j) (symI (CrawI j))))

def objSOK (m : Fin 18) (j : Fin 15) : Bool :=
  isPD (toBox (plusI (gSQ m j) (kSQ m j) (symI (SrawI m j)))) &&
  isPD (toBox (minusI (gSQ m j) (kSQ m j) (symI (SrawI m j))))

def scalOK : Bool :=
  (List.finRange 18).all (fun m => decide (kwQ m < (lamQI m).1) && decide (0 < tQ m)) &&
  decide (0 < ndQ)

theorem scal_ok : scalOK = true := by native_decide
theorem final_ok : isPD (toBox MI) = true := by native_decide
theorem objC_ok : (List.finRange 15).all objCOK = true := by native_decide
theorem objS_ok : (List.finRange 18).all (fun m => (List.finRange 15).all (objSOK m)) = true := by
  native_decide

end N6.Psatz
