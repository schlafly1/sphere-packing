/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The D3 antiprism family: rotations, the reference triangle, the defining system (E1, E2, D) and
the Krawczyk box. Copied verbatim from the approved statement draft
/var/tmp/n6plan/scratch/N6Statement.lean (namespace N6Plan → N6). The definitions that depend on
the root (starParam, thetaStar, frameD3, antiprismVerts, …) are in N6/Star.lean.
-/

import N6.Packing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

namespace N6

open Real SphereTriangles

noncomputable def rotX (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos a, -Real.sin a; 0, Real.sin a, Real.cos a]
noncomputable def rotY (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos a, 0, Real.sin a; 0, 1, 0; -Real.sin a, 0, Real.cos a]
noncomputable def rotZ (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos a, -Real.sin a, 0; Real.sin a, Real.cos a, 0; 0, 0, 1]

/-- Vertices of tri(θ): centre e_z, vertex 0 at azimuth 0, azimuths 0°, 120°, 240°
(frames.py V0; sin R = √(2(1 - cos a)/3)). -/
noncomputable def refVerts (θ : ℝ) : Fin 3 → Vec3 :=
  let sr := Real.sqrt ((1 - edgeCosOfAngle θ) * 2 / 3)
  let cr := Real.sqrt (1 - sr ^ 2)
  ![![sr, 0, cr], ![-sr / 2, Real.sqrt 3 / 2 * sr, cr], ![-sr / 2, -(Real.sqrt 3 / 2 * sr), cr]]

/-- Frame of T₀ in the antiprism family: R₀ = Ry(t) Rz(φ). -/
noncomputable def R0 (t φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := rotY t * rotZ φ

noncomputable def T0 (θ t φ : ℝ) (p : Fin 3) : Vec3 := (R0 t φ).mulVec (refVerts θ p)

/-- E1 of exact.py / n6_local.py: vertex 1 of T₀ rotated by -120° lies on edge (1,2) of T₀. -/
noncomputable def E1 (θ t φ : ℝ) : ℝ :=
  dot (cross (T0 θ t φ 1) (T0 θ t φ 2)) ((rotZ (-(2 * π / 3))).mulVec (T0 θ t φ 1))

/-- E2 of exact.py (the C₂ contact), written literally. -/
noncomputable def E2 (θ t φ : ℝ) : ℝ :=
  let n2 := cross (T0 θ t φ 2) (T0 θ t φ 0)
  let n0 := cross (T0 θ t φ 0) (T0 θ t φ 1)
  let cg := -n2 1
  let sg := n2 0
  n0 0 * (cg / 2 - sg * Real.sqrt 3 / 2) + n0 1 * (sg / 2 + cg * Real.sqrt 3 / 2)

/-- The fold condition D = det ∂(E1, E2)/∂(t, φ). -/
noncomputable def Dfold (θ t φ : ℝ) : ℝ :=
  deriv (fun s => E1 θ s φ) t * deriv (fun s => E2 θ t s) φ -
    deriv (fun s => E1 θ t s) φ * deriv (fun s => E2 θ s φ) t

/-- The Krawczyk box (radius about 1.5e-12 rad). -/
def StarBox (p : ℝ × ℝ × ℝ) : Prop :=
  (1675520060317 / 10 ^ 12 : ℝ) ≤ p.1 ∧ p.1 ≤ 1675520060320 / 10 ^ 12 ∧
  (1027863342291 / 10 ^ 12 : ℝ) ≤ p.2.1 ∧ p.2.1 ≤ 1027863342294 / 10 ^ 12 ∧
  (454251462301 / 10 ^ 12 : ℝ) ≤ p.2.2 ∧ p.2.2 ≤ 454251462304 / 10 ^ 12

def IsAntiprismParam (p : ℝ × ℝ × ℝ) : Prop :=
  StarBox p ∧ E1 p.1 p.2.1 p.2.2 = 0 ∧ E2 p.1 p.2.1 p.2.2 = 0 ∧ Dfold p.1 p.2.1 p.2.2 = 0

/-- The C₂ axis u ∝ (n_y, -n_x, 0), n = R₀ N₀[2] (frames.py). -/
noncomputable def c2Axis (θ t φ : ℝ) : Vec3 :=
  let n := (R0 t φ).mulVec (cross (refVerts θ 2) (refVerts θ 0))
  let ρ := Real.sqrt (n 0 ^ 2 + n 1 ^ 2)
  ![n 1 / ρ, -n 0 / ρ, 0]

noncomputable def C2 (θ t φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => 2 * c2Axis θ t φ i * c2Axis θ t φ j - if i = j then 1 else 0

end N6
