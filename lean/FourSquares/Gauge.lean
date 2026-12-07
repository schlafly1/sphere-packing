/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Four squares, part 3: the test radius, the gauge coordinates, and the gauge-fixed domain.

  The nine search coordinates are `x = (θ₁, ψ₀, ψ₁, θ₂, φ₂, ψ₂, θ₃, φ₃, ψ₃)`, indices `0, …, 8`,
  exactly as in `programs/squares_cert/n4_kills.py` (`ivframe`):

  * square 0 has frame `R_z(ψ₀)`, so its centre is the north pole;
  * square 1 has frame `R_y(θ₁) R_z(ψ₁)`, so its centre is at colatitude `θ₁` on the meridian
    `φ = 0`;
  * squares 2 and 3 have frames `R_z(φₖ) R_y(θₖ) R_z(ψₖ)`.

  The Python model square has its vertices at azimuths `0, π/2, π, 3π/2` of the local frame,
  while a `RegSquare` has its vertices on the diagonals `±e₁ ± e₂`.  The Lean frame is therefore
  the Python frame followed by `R_z(π/4)`; both describe the same square.
-/
module

public import FourSquares.Tree
public meta import FourSquares.Tree
public import FourSquares.Packing
public meta import FourSquares.Packing
public import SphereTriangles.PoseCell
public meta import SphereTriangles.PoseCell
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public meta import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public meta import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Real.Pi.Bounds
public meta import Mathlib.Analysis.Real.Pi.Bounds


@[expose] public section

namespace FourSquares

open SphereTriangles SquaresN3

/-! ### Constants -/

/-- `R₀ = arctan √(1 + √5)`, the circumradius of the `D₂` packing (`cos² R₀ = √5 − 2`). -/
noncomputable def R0 : ℝ := Real.arctan (Real.sqrt (1 + Real.sqrt 5))

/-- The test circumradius: the binary64 number `0x1.12ccf7237be1bp+0 = 1.0734400235777517…`,
    the greatest binary64 lower bound of `R₀ + 1/100` (an interval fact checked outside Lean;
    see `Main.lean`). -/
noncomputable def RT : ℝ := 4834344090189339 / 2 ^ 52

/-- The inradius `r_T` of the square of circumradius `R_T`: `tan r_T = tan R_T / √2`. -/
noncomputable def rT : ℝ := Real.arctan (Real.tan RT / Real.sqrt 2)

/-- Inradius parameters at the test radius: `s_T = sin r_T`, `t_T = cos r_T`. -/
noncomputable def sT : ℝ := Real.sin rT
noncomputable def tT : ℝ := Real.cos rT

lemma RT_pos : 0 < RT := by unfold RT; positivity

lemma RT_lt_pi_div_two : RT < Real.pi / 2 := by
  have h3 := Real.pi_gt_three
  have : RT < 3 / 2 := by unfold RT; norm_num
  linarith

lemma tan_RT_pos : 0 < Real.tan RT :=
  Real.tan_pos_of_pos_of_lt_pi_div_two RT_pos RT_lt_pi_div_two

lemma sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)

lemma tT_pos : 0 < tT := by
  unfold tT rT
  rw [Real.cos_arctan]
  positivity

lemma sT_eq : sT = tT * (Real.tan RT / Real.sqrt 2) := by
  unfold sT tT rT
  rw [Real.sin_arctan, Real.cos_arctan]
  ring

lemma sT_pos : 0 < sT := by
  rw [sT_eq]
  exact mul_pos tT_pos (div_pos tan_RT_pos sqrt_two_pos)

lemma sT_sq_add_tT_sq : sT ^ 2 + tT ^ 2 = 1 := by
  unfold sT tT
  exact Real.sin_sq_add_cos_sq rT

/-! ### Gauge frames and squares -/

/-- Standard basis vectors. -/
def ex : Vec3 := ![1, 0, 0]
def ey : Vec3 := ![0, 1, 0]
def ez : Vec3 := ![0, 0, 1]

/-- The search frame of square `k` at coordinates `x` (`ivframe` in `n4_kills.py`). -/
noncomputable def searchFrame (x : Fin 9 → ℝ) : Fin 4 → Rot :=
  ![rotZ (x 1),
    (rotY (x 0)).comp (rotZ (x 2)),
    (rotZ (x 4)).comp ((rotY (x 3)).comp (rotZ (x 5))),
    (rotZ (x 7)).comp ((rotY (x 6)).comp (rotZ (x 8)))]

/-- The `RegSquare` frame: the search frame followed by a turn of `π/4` about the centre. -/
noncomputable def squareFrame (x : Fin 9 → ℝ) (k : Fin 4) : Rot :=
  (searchFrame x k).comp (rotZ (Real.pi / 4))

/-- The regular square `k` in gauge coordinates `x`: centre `G e_z`, frame `G e_x, G e_y`. -/
noncomputable def gaugeSquare (x : Fin 9 → ℝ) (k : Fin 4) : RegSquare where
  c := (squareFrame x k).app ez
  e₁ := (squareFrame x k).app ex
  e₂ := (squareFrame x k).app ey
  hc := by rw [Rot.dot_app]; simp [dot, ez]
  h₁ := by rw [Rot.dot_app]; simp [dot, ex]
  h₂ := by rw [Rot.dot_app]; simp [dot, ey]
  hc₁ := by rw [Rot.dot_app]; simp [dot, ez, ex]
  hc₂ := by rw [Rot.dot_app]; simp [dot, ez, ey]
  h₁₂ := by rw [Rot.dot_app]; simp [dot, ex, ey]

/-- A gauge-fixed configuration that the search must exclude at inradius parameters `(s, t)`:
    the four gauge squares form a packing, and `(0, 1)` is a closest pair of centres
    (`cᵢ · cⱼ ≤ cos θ₁` for every pair).  Square 1 has `c₀ · c₁ = cos θ₁`. -/
def Admissible (s t : ℝ) (x : Fin 9 → ℝ) : Prop :=
  IsPacking4 s t (gaugeSquare x) ∧
    ∀ i j : Fin 4, i ≠ j → dot (gaugeSquare x i).c (gaugeSquare x j).c ≤ Real.cos (x 0)

/-- The true gauge-fixed domain at the test radius (`n4_const.py`):
    `θ₁ ∈ [2 r_T, arccos(−1/3)]`, `ψₖ ∈ [0, π/2]`, `θ₂, θ₃ ∈ [2 r_T, π]`, `φ₂ ∈ [0, π]`,
    `φ₃ ∈ [0, 2π]`. -/
noncomputable def trueDomain : Box where
  lo := ![2 * rT, 0, 0, 2 * rT, 0, 0, 2 * rT, 0, 0]
  hi := ![Real.arccos (-1 / 3), Real.pi / 2, Real.pi / 2, Real.pi, Real.pi, Real.pi / 2,
    Real.pi, 2 * Real.pi, Real.pi / 2]

end FourSquares
