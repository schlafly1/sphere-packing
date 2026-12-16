/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- b5, data checks: kc3 enclosures, part A (split for build time). -/
import N6.Psatz.KC

namespace N6.Psatz

theorem kc3_okA : ((List.finRange 18).filter (·.val < 9)).all kc3OK = true := by native_decide

end N6.Psatz
