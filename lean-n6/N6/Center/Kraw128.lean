/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
A precision-128 Krawczyk check (realfp I128Kraw.lean) for (E1, E2, D) on a box of radius 1e-25
around the high-precision zero from exact.json. With uniqueness on StarBox this pins starParam
to that tiny box. The certificate reuses Y, Z of the binary64 certificate cert64.
-/
import N6.Center.Kraw
import RealFPMathlib.I128Kraw
import N6.Star

namespace N6.Center

open Interval64.KF RealFP RealFP.Roots

/-- Centre: the zero from exact.json to 33 decimals. -/
def mT : List ℚ := [1675520060318500633128410329007266 / 10 ^ 33,
  1027863342292439890691830414688457 / 10 ^ 33, 454251462302395502036300015714631 / 10 ^ 33]

/-- The tiny box of radius 1e-25 around mT. -/
def bsT : List (ℚ × ℚ) := mT.map fun m => (m - 1 / 10 ^ 25, m + 1 / 10 ^ 25)

def cert128 : I128Q.KCertQ := { m := mT, Y := cert64.Y, Z := cert64.Z, q := 1 / 4 }

theorem cert128_ok : I128Q.krawCheckQ Fs bsT cert128 = true := by native_decide

theorem subT : subBoxes bsT bs = true := by native_decide

/-- Every zero of (E1, E2, D) in bsT gives an antiprism parameter; so starParam lies in bsT. -/
theorem starParam_bsT : InBoxes [starParam.1, starParam.2.1, starParam.2.2] bsT := by
  obtain ⟨xs, hxT, hz⟩ := I128Q.kraw_existsQ cert128_ok
  have hxb : InBoxes xs bs := inBoxes_sub hxT subT
  have hlen : xs.length = 3 := by have := List.Forall₂.length_eq hxb; simpa [bs] using this
  set p : ℝ × ℝ × ℝ := (xs.getD 0 0, xs.getD 1 0, xs.getD 2 0)
  have hxs : [p.1, p.2.1, p.2.2] = xs := coords3_to xs (by simpa [bs] using hlen)
  have hb : InBoxes [p.1, p.2.1, p.2.2] bs := hxs ▸ hxb
  have d1 := domOK_sound (boxes_wf bs) (boxes_mem hb) e1 dom12_ok.1
  have d2 := domOK_sound (boxes_wf bs) (boxes_mem hb) e2 dom12_ok.2
  rw [← hxs] at hz
  simp only [AllZero, Fs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hz
  rw [e1_denote, e2_denote, dE_denote d1 d2] at hz
  have hp : IsAntiprismParam p := ⟨(inBoxes_iff_starBox p).1 hb, hz⟩
  have e : p = starParam := antiprismParam_existsUnique.unique hp starParam_spec
  rw [← e, hxs]; exact hxT

end N6.Center
