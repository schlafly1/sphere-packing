/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Local certificate check under `iv-gpu`: Lean's proved format-5W tree walker (`walkWFBatch`) with
the `iv-gpu` flat-tape evaluator (`evalLeafBatchGpu`, `c/iv_tape_batch.c`).
Note: `PL` has dimension `d = 18 > RFG_GPU_MAXD = 16` and uses `wleaf`, so `rfg_iv_tape_batch_gpu`
checks GPU availability and evaluates `PL`'s flat-tape leaves on its CPU flat-tape fallback.
Uses standard axioms + `native_decide` + `RealFP.Grid.VPure.gpu_tape_batch_trusted` (0 `sorry`).
Not a default target.
-/
import N6.Local.PureValid
import N6.Local.FromCert
import N6Pure.Cert
import RealFPGridXSound.WPureBatch

namespace N6.LocalW.Pure

open Interval64 Interval64.Spec Interval64.KF RealFP RealFP.Grid RealFP.Grid.WPure RealFP.Grid.VPure

set_option linter.concreteInstances false

#eval show IO Unit from do
  let n ← Interval64.Directed.backendName
  let b ← Interval64.Directed.backendId ()
  IO.println s!"interval backend: {n}"
  unless b != 2 do
    throw <| IO.userError "N6PureGpu needs the C interval kernels (not IV64_BACKEND=pure)."

def ptLVGpu : PackedW DLV := packWData DLV

set_option profiler true in
/-- The `iv-gpu` checker accepts the local certificate (run on a CUDA GPU box). -/
theorem cert_ok_gpu : checkGridWPureGpu DLV ptLVGpu 0 hexL ((boxes bsL).map toIC) = true := by
  native_decide

/-- `WHolds PL` on the box, from `iv-gpu`. -/
theorem cert_L_gpu (ys : List ℝ) (h : InBoxes ys bsL) : WHolds PL [] ys :=
  proveWPureGpu_valid DLV (WV.genWits DLV) tapes_valid ptLVGpu (by simp) (by simp) bsL 0 hexL cert_ok_gpu ys h

end N6.LocalW.Pure

namespace N6

open Real SphereTriangles N6.LocalW in
/-- The statement of `local_L25`, proved through `iv-gpu`. -/
theorem local_L25_gpu (x : Fin 5 → ℝ × ℝ × ℝ)
    (hx : ∀ k, |(x k).1| ≤ deg 2.5 ∧ |(x k).2.1| ≤ deg 2.5 ∧ |(x k).2.2| ≤ deg 60)
    (P : TrianglePacking 6 cosEdgeStar) (hP : ∀ k p, (P.triangles k).v p = bodyVerts x k p) :
    x = 0 :=
  local_L25_of_cert Pure.cert_L_gpu x hx P hP

#print axioms local_L25_gpu

end N6
