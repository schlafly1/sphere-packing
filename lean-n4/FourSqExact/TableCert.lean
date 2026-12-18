/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.TableCheck

/-! # 90×90 pair-table certificate replay (`n4-exact/table/table_90x90.cert`, 288,022 nodes)

This file isolates the single `native_decide` certificate-evaluation step for the 90×90 pair table
(`n4-exact/tab_rf_d.tab`, 8,100 cells, 4 trivial cells with `TL < 2 * rOf Rd`, 8,096 active cells,
288,022 tree nodes / 148,059 leaves, max depth 42).
All soundness theorems in `TableCheck.lean` use standard axioms only
(`[propext, Classical.choice, Quot.sound]`); only `table_cert_ok` and the theorems that invoke it
depend on `Lean.ofReduceBool` / `Lean.trustCompiler`. -/

namespace FourSqExact

/-- Raw ASCII text of `n4-exact/table/table_90x90.cert` (8,100 cells, 288,022 nodes, 148,059 leaves). -/
def tableCertStr : String := include_str "../../n4-exact/table/table_90x90.cert"

/-- The concrete 90×90 pair table `TabData` extracted from `tableCertStr` (bit-exact `float32`
    `TL[i][j] = TL_int / 2^23` entries matching `n4-exact/tab_rf_d.tab`). -/
noncomputable def n4TabData : TabData :=
  TableCheck.tabDataOfCert tableCertStr

/-- **Certificate replay (via `native_decide`):** all 8,100 cells of `table_90x90.cert` pass
    `TableCheck.checkTableCert`. -/
theorem table_cert_ok : TableCheck.checkTableCert tableCertStr = true := by
  native_decide

/-- **Unconditional soundness of the 90×90 pair table `n4TabData`** (`TableSound n4TabData`). -/
theorem n4_table_sound : TableSound n4TabData :=
  TableCheck.checkTableCert_sound tableCertStr table_cert_ok

end FourSqExact
