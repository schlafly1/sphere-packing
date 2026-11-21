/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.Root
/-!
# Far-frame geometry of one triangle (real numbers, no intervals)

The far search works in the `Q`-image of the model frame (`Qmap`, an improper involution) and places triangle `i`
with centre `cen t ψ` and a spin `φ`. Here:

* `pv α` is the reference vertex at colatitude 60° (`z = 1/2`) and azimuth `α`;
* `Fm t ψ` is the rotation `Rz ψ · Ry t` (it maps the north pole to `cen t ψ`);
* `fvert t ψ φ k = Fm t ψ (pv (φ − 2πk/3))` and `fnorm t ψ φ k = fvert (k+2) × fvert (k+1)` are the vertices and
  the (unnormalized) inner edge normals in the far frame;
* `Covered T t ψ φ`: every `y` strictly inside the three far normals maps by `Qmap` into the open cones of `T`.

**`tri_param`** (the parametrization lemma): every equilateral triangle with edge cosine `−1/8` whose vertex sum is
`(3/2) · Qmap (cen t ψ)` is `Covered` by `(t, ψ, φ + β)` for some spin `φ ∈ [0, 2π/3]`, for any offset `β`
(`β = 0`: standard frame; `β = ψ`: the "south" frame of the search).
**`gauge_covered`**: the gauge triangle `T₀` (vertices `vtx 0 ·` up to a cyclic shift) is `Covered` by `(0, 0, 0)`.
**`not_disjoint_of_covered`**: a common `y` for two covered triangles contradicts disjoint interiors.
-/
namespace N5Far
open Real SphereTriangles

noncomputable section

/-- reference vertex at colatitude 60° and azimuth `α` -/
def pv (α : ℝ) : Vec3 := ![√3 / 2 * cos α, √3 / 2 * sin α, 1 / 2]

/-- the rotation `Rz ψ · Ry t` -/
def Fm (t ψ : ℝ) (v : Vec3) : Vec3 :=
  ![cos ψ * cos t * v 0 - sin ψ * v 1 + cos ψ * sin t * v 2,
    sin ψ * cos t * v 0 + cos ψ * v 1 + sin ψ * sin t * v 2,
    -(sin t) * v 0 + cos t * v 2]

/-- its transpose (= inverse) -/
def FmT (t ψ : ℝ) (v : Vec3) : Vec3 :=
  ![cos ψ * cos t * v 0 + sin ψ * cos t * v 1 - sin t * v 2,
    -(sin ψ) * v 0 + cos ψ * v 1,
    cos ψ * sin t * v 0 + sin ψ * sin t * v 1 + cos t * v 2]

def fvert (t ψ φ : ℝ) (k : Fin 3) : Vec3 := Fm t ψ (pv (φ - 2 * π / 3 * (k : ℕ)))

def fnorm (t ψ φ : ℝ) (k : Fin 3) : Vec3 := cross (fvert t ψ φ (k + 2)) (fvert t ψ φ (k + 1))

/-- `Qmap y` lies in the three open cones of `T` whenever `y` lies in the three far cones of `(t, ψ, φ)` -/
def Covered (T : SphericalTriangle) (t ψ φ : ℝ) : Prop :=
  ∀ y : Vec3, (∀ k, 0 < dot (fnorm t ψ φ k) y) → ∀ k, 0 < dot (T.edgeNormal k) (N5Pilot.AC.Qmap y)

/-! ### algebraic identities -/

lemma h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma dot_cross_Q (a b y : Vec3) :
    dot (cross a b) (N5Pilot.AC.Qmap y) = dot (cross (N5Pilot.AC.Qmap b) (N5Pilot.AC.Qmap a)) y := by
  simp only [dot, cross, N5Pilot.AC.Qmap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (-y 2 * (a 0 * b 1 - a 1 * b 0) / 4) * h3

lemma QQ (v : Vec3) : N5Pilot.AC.Qmap (N5Pilot.AC.Qmap v) = v := by
  funext i; fin_cases i <;>
    simp only [N5Pilot.AC.Qmap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (v 0 / 4) * h3
  · linear_combination (v 1 / 4) * h3

lemma Q_dot (a b : Vec3) : dot (N5Pilot.AC.Qmap a) (N5Pilot.AC.Qmap b) = dot a b := by
  simp only [dot, N5Pilot.AC.Qmap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination ((a 0 * b 0 + a 1 * b 1) / 4) * h3

lemma Q_det (a b c : Vec3) :
    det3 (N5Pilot.AC.Qmap a) (N5Pilot.AC.Qmap b) (N5Pilot.AC.Qmap c) = -det3 a b c := by
  simp only [det3, dot, cross, N5Pilot.AC.Qmap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (-a 0 * b 1 * c 2 / 4 + a 0 * b 2 * c 1 / 4 + a 1 * b 0 * c 2 / 4 - a 1 * b 2 * c 0 / 4 -
    a 2 * b 0 * c 1 / 4 + a 2 * b 1 * c 0 / 4) * h3

section rot
variable (t ψ : ℝ)
local notation "ht" => Real.sin_sq_add_cos_sq t
local notation "hp" => Real.sin_sq_add_cos_sq ψ

lemma Fm_FmT (v : Vec3) : Fm t ψ (FmT t ψ v) = v := by
  funext i; fin_cases i <;>
    simp only [Fm, FmT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (cos ψ ^ 2 * v 0 + cos ψ * sin ψ * v 1) * ht + (v 0) * hp
  · linear_combination (cos ψ * sin ψ * v 0 + sin ψ ^ 2 * v 1) * ht + (v 1) * hp
  · linear_combination (v 2) * ht

lemma FmT_dot (a b : Vec3) : dot (FmT t ψ a) (FmT t ψ b) = dot a b := by
  simp only [dot, FmT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (a 0 * b 0 * cos ψ ^ 2 + a 1 * b 1 * sin ψ ^ 2 + a 2 * b 2 +
    cos ψ * sin ψ * (a 0 * b 1 + a 1 * b 0)) * ht + (a 0 * b 0 + a 1 * b 1) * hp

lemma FmT_cen : FmT t ψ (Far.cen t ψ) = ![0, 0, 1] := by
  funext i; fin_cases i <;>
    simp only [Far.cen, FmT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (cos t * sin t) * hp
  · ring
  · linear_combination ht + (sin t ^ 2) * hp

lemma FmT_cross (a b : Vec3) : cross (FmT t ψ a) (FmT t ψ b) = FmT t ψ (cross a b) := by
  funext i; fin_cases i <;>
    simp only [cross, FmT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (sin t * (-a 0 * b 1 + a 1 * b 0)) * hp
  · linear_combination (cos ψ * (-a 0 * b 2 + a 2 * b 0) + sin ψ * (-a 1 * b 2 + a 2 * b 1)) * ht
  · linear_combination (cos t * (a 0 * b 1 - a 1 * b 0)) * hp

lemma FmT_det (a b c : Vec3) : det3 (FmT t ψ a) (FmT t ψ b) (FmT t ψ c) = det3 a b c := by
  unfold det3; rw [FmT_cross, FmT_dot]

lemma FmT_add3 (a b c : Vec3) (i : Fin 3) :
    FmT t ψ a i + FmT t ψ b i + FmT t ψ c i = FmT t ψ (fun j => a j + b j + c j) i := by
  fin_cases i <;>
    simp only [FmT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

end rot

lemma Q_add3 (a b c : Vec3) :
    (fun j => N5Pilot.AC.Qmap a j + N5Pilot.AC.Qmap b j + N5Pilot.AC.Qmap c j) =
      N5Pilot.AC.Qmap (fun j => a j + b j + c j) := by
  funext i; fin_cases i <;>
    simp only [N5Pilot.AC.Qmap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

lemma Q_smul (c : ℝ) (v : Vec3) : N5Pilot.AC.Qmap (c • v) = c • N5Pilot.AC.Qmap v := by
  funext i; fin_cases i <;>
    simp only [N5Pilot.AC.Qmap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
      smul_eq_mul] <;> ring

lemma FmT_smul (t ψ c : ℝ) (v : Vec3) : FmT t ψ (c • v) = c • FmT t ψ v := by
  funext i; fin_cases i <;>
    simp only [FmT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
      smul_eq_mul] <;> ring


/-! ### special angles -/

lemma cos_2pi3 : cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
lemma sin_2pi3 : sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
lemma cos_4pi3 : cos (2 * π / 3 * 2) = -(1 / 2) := by
  rw [show 2 * π / 3 * 2 = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]
lemma sin_4pi3 : sin (2 * π / 3 * 2) = -(√3 / 2) := by
  rw [show 2 * π / 3 * 2 = π / 3 + π by ring, sin_add_pi, sin_pi_div_three]

lemma pv_eq {α α' : ℝ} (h : ∃ N : ℤ, α = α' + N * (2 * π)) : pv α = pv α' := by
  obtain ⟨N, rfl⟩ := h
  simp only [pv, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-! ### the algebra of three vertices -/

lemma tri_alg {a0 b0 z0 a1 b1 z1 a2 b2 z2 : ℝ}
    (u0 : a0 * a0 + b0 * b0 + z0 * z0 = 1) (u1 : a1 * a1 + b1 * b1 + z1 * z1 = 1)
    (u2 : a2 * a2 + b2 * b2 + z2 * z2 = 1)
    (d01 : a0 * a1 + b0 * b1 + z0 * z1 = -1 / 8) (d12 : a1 * a2 + b1 * b2 + z1 * z2 = -1 / 8)
    (d20 : a2 * a0 + b2 * b0 + z2 * z0 = -1 / 8)
    (sa : a0 + a1 + a2 = 0) (sb : b0 + b1 + b2 = 0) (sz : z0 + z1 + z2 = 3 / 2)
    (hdet : (b0 * z1 - z0 * b1) * a2 + (z0 * a1 - a0 * z1) * b2 + (a0 * b1 - b0 * a1) * z2 < 0) :
    z0 = 1 / 2 ∧ z1 = 1 / 2 ∧ z2 = 1 / 2 ∧ a0 ^ 2 + b0 ^ 2 = 3 / 4 ∧
      a1 = -(a0 / 2) + √3 / 2 * b0 ∧ b1 = -(b0 / 2) - √3 / 2 * a0 ∧
      a2 = -(a0 / 2) - √3 / 2 * b0 ∧ b2 = -(b0 / 2) + √3 / 2 * a0 := by
  have hz0 : z0 = 1 / 2 := by
    linear_combination (2 / 3) * u0 + (2 / 3) * d01 + (2 / 3) * d20 - (2 / 3) * a0 * sa - (2 / 3) * b0 * sb -
      (2 / 3) * z0 * sz
  have hz1 : z1 = 1 / 2 := by
    linear_combination (2 / 3) * u1 + (2 / 3) * d01 + (2 / 3) * d12 - (2 / 3) * a1 * sa - (2 / 3) * b1 * sb -
      (2 / 3) * z1 * sz
  have hz2 : z2 = 1 / 2 := by linear_combination sz - hz0 - hz1
  have r0 : a0 ^ 2 + b0 ^ 2 = 3 / 4 := by linear_combination u0 - (z0 + 1 / 2) * hz0
  have r1 : a1 ^ 2 + b1 ^ 2 = 3 / 4 := by linear_combination u1 - (z1 + 1 / 2) * hz1
  have p01 : a0 * a1 + b0 * b1 = -3 / 8 := by linear_combination d01 - z1 * hz0 - (1 / 2) * hz1
  have ha2 : a2 = -a0 - a1 := by linear_combination sa
  have hb2 : b2 = -b0 - b1 := by linear_combination sb
  set D := a0 * b1 - b0 * a1 with hD
  have hDneg : D < 0 := by
    have e : (b0 * z1 - z0 * b1) * a2 + (z0 * a1 - a0 * z1) * b2 + (a0 * b1 - b0 * a1) * z2 = 3 / 2 * D := by
      rw [ha2, hb2, hz0, hz1, hz2, hD]; ring
    linarith
  have hD2 : D ^ 2 = 27 / 64 := by
    have : D ^ 2 = (a0 ^ 2 + b0 ^ 2) * (a1 ^ 2 + b1 ^ 2) - (a0 * a1 + b0 * b1) ^ 2 := by rw [hD]; ring
    rw [this, r0, r1, p01]; norm_num
  have s3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hDv : D = -(3 * √3 / 8) := by
    have : (D + 3 * √3 / 8) * (D - 3 * √3 / 8) = 0 := by linear_combination hD2 - (9 / 64) * h3
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have ha1 : a1 = -(a0 / 2) + √3 / 2 * b0 := by
    linear_combination (-(4 / 3) * a1) * r0 + (4 / 3) * a0 * p01 + (-(4 / 3) * b0) * (hD.symm.trans hDv)
  have hb1 : b1 = -(b0 / 2) - √3 / 2 * a0 := by
    linear_combination (-(4 / 3) * b1) * r0 + (4 / 3) * b0 * p01 + (4 / 3) * a0 * (hD.symm.trans hDv)
  refine ⟨hz0, hz1, hz2, r0, ha1, hb1, ?_, ?_⟩
  · rw [ha2, ha1]; ring
  · rw [hb2, hb1]; ring

/-- polar angle of a planar vector of length `√3/2` -/
lemma polar {a b : ℝ} (h : a ^ 2 + b ^ 2 = 3 / 4) : ∃ φ, a = √3 / 2 * cos φ ∧ b = √3 / 2 * sin φ := by
  set z : ℂ := ⟨a, b⟩
  have hn2 : ‖z‖ ^ 2 = 3 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_mk]; linarith [h]
  have hn : ‖z‖ = √3 / 2 := by
    have s3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
    have : (‖z‖ - √3 / 2) * (‖z‖ + √3 / 2) = 0 := by linear_combination hn2 - (1 / 4) * h3
    rcases mul_eq_zero.1 this with e | e
    · linarith
    · nlinarith [norm_nonneg z]
  have hz : z ≠ 0 := by
    intro e; rw [e, norm_zero] at hn; have := Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num); linarith
  refine ⟨z.arg, ?_, ?_⟩
  · rw [Complex.cos_arg hz, hn]; field_simp; rfl
  · rw [Complex.sin_arg, hn]; field_simp; rfl

/-! ### the parametrization lemma -/

lemma edgeNormal_eq (T : SphericalTriangle) (k : Fin 3) : T.edgeNormal k = cross (T.v (k + 1)) (T.v (k + 2)) := by
  fin_cases k <;> rfl

lemma edge_of_q (T : SphericalTriangle) (t ψ φ : ℝ) (d : Fin 3)
    (hq : ∀ k, N5Pilot.AC.Qmap (T.v k) = fvert t ψ φ (k + d)) : Covered T t ψ φ := by
  intro y hy k
  rw [edgeNormal_eq, dot_cross_Q, hq, hq]
  have := hy (k + d)
  unfold fnorm at this
  have e1 : k + 2 + d = k + d + 2 := by abel
  have e2 : k + 1 + d = k + d + 1 := by abel
  rwa [e1, e2]

lemma vsum_comp (T : SphericalTriangle) : (fun j => T.v 0 j + T.v 1 j + T.v 2 j) = N5Pilot.AC.vsumT T := rfl

theorem tri_param (T : SphericalTriangle) (hT : T.IsEquilateralWithEdgeCos (-1 / 8)) (t ψ β : ℝ)
    (hc : N5Pilot.AC.vsumT T = (3 / 2 : ℝ) • N5Pilot.AC.Qmap (Far.cen t ψ)) :
    ∃ φ, 0 ≤ φ ∧ φ ≤ 2 * π / 3 ∧ Covered T t ψ (φ + β) := by
  set w : Fin 3 → Vec3 := fun k => FmT t ψ (N5Pilot.AC.Qmap (T.v k)) with hw
  have hd : ∀ k l, dot (w k) (w l) = dot (T.v k) (T.v l) := fun k l => by simp only [hw]; rw [FmT_dot, Q_dot]
  have hu : ∀ k, dot (w k) (w k) = 1 := fun k => (hd k k).trans (T.unit_vertices k)
  obtain ⟨e01, e12, e20⟩ := hT
  have hs : ∀ i, w 0 i + w 1 i + w 2 i = ![0, 0, 3 / 2] i := by
    intro i; simp only [hw]; rw [FmT_add3, Q_add3, vsum_comp, hc, Q_smul, QQ, FmT_smul, FmT_cen]
    fin_cases i <;> simp <;> norm_num
  have hdet : det3 (w 0) (w 1) (w 2) < 0 := by
    simp only [hw]; rw [FmT_det, Q_det]; linarith [T.pos_oriented]
  have u0 := hu 0; have u1 := hu 1; have u2 := hu 2
  have d01 := (hd 0 1).trans e01; have d12 := (hd 1 2).trans e12; have d20 := (hd 2 0).trans e20
  have s0 := hs 0; have s1 := hs 1; have s2 := hs 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at s0 s1 s2
  unfold dot at u0 u1 u2 d01 d12 d20
  unfold det3 dot cross at hdet
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hdet
  obtain ⟨hz0, hz1, hz2, r0, ha1, hb1, ha2, hb2⟩ :=
    tri_alg u0 u1 u2 d01 d12 d20 s0 s1 s2 (by linarith [hdet])
  obtain ⟨φ0, hc0, hs0⟩ := polar r0
  -- every far vertex is a reference vertex
  have hwk : ∀ k : Fin 3, w k = pv (φ0 - 2 * π / 3 * (k : ℕ)) := by
    intro k; funext i
    fin_cases k <;> fin_cases i <;>
      simp only [pv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, sub_zero, mul_one, cos_sub, sin_sub,
        cos_2pi3, sin_2pi3, cos_4pi3, sin_4pi3]
    all_goals first
      | (rw [hc0]) | (rw [hs0]) | (rw [hz0]) | (rw [hz1]) | (rw [hz2])
      | (rw [ha1, hc0, hs0]; ring) | (rw [hb1, hc0, hs0]; ring) | (rw [ha2, hc0, hs0]; ring)
      | (rw [hb2, hc0, hs0]; ring)
  have hq : ∀ k : Fin 3, N5Pilot.AC.Qmap (T.v k) = Fm t ψ (pv (φ0 - 2 * π / 3 * (k : ℕ))) := by
    intro k; rw [← hwk k]; simp only [hw]; rw [Fm_FmT]
  -- reduce the spin modulo 2π/3
  have hp3 : 0 < 2 * π / 3 := by positivity
  set j : ℤ := ⌊(φ0 - β) / (2 * π / 3)⌋ with hj
  set φ := φ0 - β - 2 * π / 3 * j with hφ
  have hφ0 : 0 ≤ φ := by
    have := Int.floor_le ((φ0 - β) / (2 * π / 3)); rw [← hj] at this
    have := (le_div_iff₀ hp3).1 this; rw [hφ]; linarith
  have hφ1 : φ ≤ 2 * π / 3 := by
    have := Int.lt_floor_add_one ((φ0 - β) / (2 * π / 3)); rw [← hj] at this
    have := (div_lt_iff₀ hp3).1 this; rw [hφ]; nlinarith
  refine ⟨φ, hφ0, hφ1, ?_⟩
  have hj3 : j = 3 * (j / 3) + j % 3 := by omega
  have c0 : 0 ≤ j % 3 := Int.emod_nonneg j (by norm_num)
  have c3 : j % 3 < 3 := Int.emod_lt_of_pos j (by norm_num)
  obtain ⟨n, hn⟩ : ∃ n, n = j / 3 := ⟨_, rfl⟩
  obtain ⟨c, hcc⟩ : ∃ c, c = j % 3 := ⟨_, rfl⟩
  rw [← hn, ← hcc] at hj3; rw [← hcc] at c0 c3
  have hφ0' : φ0 = φ + β + 2 * π / 3 * (3 * n + c) := by
    rw [hφ]; have : (j : ℝ) = 3 * n + c := by exact_mod_cast hj3
    rw [this]; ring
  interval_cases c
  · refine edge_of_q T t ψ (φ + β) 0 (fun k => ?_)
    rw [hq k]; unfold fvert; congr 1; apply pv_eq
    fin_cases k <;> simp <;> [exact ⟨n, by rw [hφ0']; push_cast; ring⟩;
      exact ⟨n, by rw [hφ0']; push_cast; ring⟩; exact ⟨n, by rw [hφ0']; push_cast; ring⟩]
  · refine edge_of_q T t ψ (φ + β) 2 (fun k => ?_)
    rw [hq k]; unfold fvert; congr 1; apply pv_eq
    fin_cases k <;> simp <;> [exact ⟨n + 1, by rw [hφ0']; push_cast; ring⟩;
      exact ⟨n, by rw [hφ0']; push_cast; ring⟩; exact ⟨n, by rw [hφ0']; push_cast; ring⟩]
  · refine edge_of_q T t ψ (φ + β) 1 (fun k => ?_)
    rw [hq k]; unfold fvert; congr 1; apply pv_eq
    fin_cases k <;> simp <;> [exact ⟨n + 1, by rw [hφ0']; push_cast; ring⟩;
      exact ⟨n + 1, by rw [hφ0']; push_cast; ring⟩; exact ⟨n, by rw [hφ0']; push_cast; ring⟩]

end
end N5Far
