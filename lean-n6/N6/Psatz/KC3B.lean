/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- b5, data checks: kc3 enclosures, part B (split for build time). -/
import N6.Psatz.KC3A

namespace N6.Psatz

theorem kc3_okB : ((List.finRange 18).filter (¬ ·.val < 9)).all kc3OK = true := by native_decide

theorem kc3_ok (m : Fin 18) : kc3OK m = true := by
  by_cases hm : m.val < 9
  · have h := kc3_okA
    simp only [List.all_eq_true, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at h
    exact h m hm
  · have h := kc3_okB
    simp only [List.all_eq_true, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at h
    exact h m hm

theorem kc3_mem (m : Fin 18) (u u' u'' : U6) : (kc3I m u u' u'').Mem (kc3 m u u' u'') := by
  have h2 := kc3_ok m
  simp only [kc3OK, allU_iff] at h2
  rw [kc3, ← kcE_S]
  exact enclOK_mem (h2 u u' u'')

end N6.Psatz
