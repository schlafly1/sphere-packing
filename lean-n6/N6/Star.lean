/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
θ* and the antiprism q*(6): definitions copied from the approved statement draft
(/var/tmp/n6plan/scratch/N6Statement.lean), plus the proved enclosures of θ*.
-/
import N6.Center.Kraw
import Mathlib.Analysis.Real.Pi.Bounds

namespace N6

open Real SphereTriangles

noncomputable def starParam : ℝ × ℝ × ℝ := Classical.choose antiprismParam_existsUnique.exists
/-- θ* (radians). -/
noncomputable def thetaStar : ℝ := starParam.1
noncomputable def cosEdgeStar : ℝ := edgeCosOfAngle thetaStar

theorem starParam_spec : IsAntiprismParam starParam :=
  Classical.choose_spec antiprismParam_existsUnique.exists

theorem thetaStar_mem :
    (1675520060317 / 10 ^ 12 : ℝ) ≤ thetaStar ∧ thetaStar ≤ 1675520060320 / 10 ^ 12 :=
  ⟨starParam_spec.1.1, starParam_spec.1.2.1⟩

theorem thetaStar_deg :
    (960002279456 / 10 ^ 10 : ℝ) < thetaStar * 180 / π ∧ thetaStar * 180 / π < 960002279459 / 10 ^ 10 := by
  obtain ⟨h1, h2⟩ := thetaStar_mem
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; norm_num at *; linarith
  · rw [div_lt_iff₀ Real.pi_pos]; norm_num at *; linarith

theorem pi_div_three_lt_thetaStar : π / 3 < thetaStar := by
  have := Real.pi_lt_d2; linarith [thetaStar_mem.1]

theorem thetaStar_lt_pi : thetaStar < π := by
  have := Real.pi_gt_d2; linarith [thetaStar_mem.2]

/-- θ_t, the binary64 angle 0x3ffaceee1f66e2f6 used by the global campaign (n6_campaign_box0). -/
noncomputable def thetaT : ℝ := (((Interval64.Spec.bitsToRat? (0x3ffaceee1f66e2f6 : UInt64)).getD 0 : ℚ) : ℝ)

theorem thetaT_eq : thetaT = 3772935759425915 / 2251799813685248 := by
  have h : (Interval64.Spec.bitsToRat? (0x3ffaceee1f66e2f6 : UInt64)).getD 0 =
      3772935759425915 / 2251799813685248 := by decide +kernel
  rw [thetaT, h]; push_cast; ring

theorem thetaT_lt_thetaStar : thetaT < thetaStar := by
  rw [thetaT_eq]; linarith [thetaStar_mem.1]

/-- The C₂ axis and frames at the antiprism parameters (copied from the statement draft). -/
noncomputable def frameD3 (k : Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  let θ := starParam.1
  let t := starParam.2.1
  let φ := starParam.2.2
  let R := R0 t φ
  let r1 := rotZ (2 * π / 3)
  let r2 := rotZ (4 * π / 3)
  let c := C2 θ t φ
  ![R, r1 * R, r2 * R, c * R, r1 * c * R, r2 * c * R] k

/-- Vertex p of triangle k of q*(6). -/
noncomputable def antiprismVerts (k : Fin 6) (p : Fin 3) : Vec3 :=
  (frameD3 k).mulVec (refVerts thetaStar p)

/-- Degrees to radians. -/
noncomputable def deg (q : ℝ) : ℝ := q * π / 180

/-- Body coordinates x_k = (a_k, b_k, c_k), k = 1..5 (index k : Fin 5 is triangle k.succ);
T₀ is the reference triangle R_D3[0]·tri(θ*). -/
noncomputable def bodyVerts (x : Fin 5 → ℝ × ℝ × ℝ) (k : Fin 6) (p : Fin 3) : Vec3 :=
  Fin.cases (antiprismVerts 0 p)
    (fun j => (frameD3 j.succ * rotX (x j).1 * rotY (x j).2.1 * rotZ (x j).2.2).mulVec
      (refVerts thetaStar p)) k

end N6
