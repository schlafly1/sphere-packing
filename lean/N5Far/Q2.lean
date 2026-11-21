/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Far.Ball
/-!
# Second-order expansion of a cell's normals (for the moving `q` witnesses)

With `n(x) = Rz ψ · Ry t · Rz φ · v` (standard frame) or `Rz ψ · Ry t · Rz ψ · Rz φ · v` (south frame) and the cell
centre `x₀`, `d = x − x₀ = (b, a, c)` (`t`, `ψ`, `φ` offsets):

  `n(x) = n(x₀) + a · Aψ × n(x₀) + b · At × n(x₀) + c · c₀ × n(x₀) + R`,  `‖R‖ ≤ ρ(a, b, c) ‖v‖`,

with `At = Rz ψ₀ e_y`, `c₀ = Rz ψ₀ Ry t₀ e_z` (the cell centre), `Aψ = e_z` (standard) or `e_z + c₀` (south), and

* standard: `ρ = q (a² + b² + c²) + |a||b| + |a||c| + |b||c|`,
* south:    `ρ = q (b² + c²) + |b||c| + 2|a||b| + κ₀|a||c| + (q |sin t₀| + (1 + cos t₀)(1 + 2|a|/3)) a²`,

where `q = 37/64 ≥ 1/√3` and `κ₀ = 2 |cos (t₀/2)|`. The proof is pure algebra: each rotation is split as
`Rz δ = 1 + δ K + Q(δ)` with `‖Q(δ) u‖ ≤ q δ² ‖u‖`, and the two `ψ`-rotations of the south frame are combined
with Rodrigues' formula (their second-order terms cancel up to `κ₀`).
-/
namespace N5Far
open Real SphereTriangles

noncomputable section

def ez : Vec3 := ![0, 0, 1]
def ey : Vec3 := ![0, 1, 0]

/-- coordinate simp set -/
macro "vsimp" : tactic => `(tactic| simp only [Rz, Ry, rz, ry, en2, dot, cross, ez, ey, Pi.sub_apply, Pi.add_apply,
  Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
  Matrix.head_cons, Matrix.tail_cons])

lemma en2_smul (c : ℝ) (v : Vec3) : en2 (c • v) = c ^ 2 * en2 v := by vsimp; ring

lemma nrm_smul (c : ℝ) (v : Vec3) : nrm (c • v) = |c| * nrm v := by
  unfold nrm; rw [en2_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma nrm_neg' (v : Vec3) : nrm (-v) = nrm v := by
  unfold nrm; congr 1; vsimp; ring

lemma nrm_sub_le (u v : Vec3) : nrm (u - v) ≤ nrm u + nrm v := by
  have := nrm_add_le u (-v); rw [nrm_neg'] at this; simpa [sub_eq_add_neg] using this

lemma nrm_cross_le (u v : Vec3) : nrm (cross u v) ≤ nrm u * nrm v := by
  apply nrm_le_of (mul_nonneg (nrm_nonneg _) (nrm_nonneg _))
  rw [mul_pow, nrm_sq, nrm_sq]
  have := lagrange u v
  have e : en2 (cross u v) = en2 u * en2 v - dot u v ^ 2 := by vsimp; ring
  nlinarith [sq_nonneg (dot u v)]

lemma Rz_zero (v : Vec3) : Rz 0 v = v := by apply vext <;> vsimp <;> simp
lemma Ry_zero (v : Vec3) : Ry 0 v = v := by apply vext <;> vsimp <;> simp

lemma Ry_Ry (a b : ℝ) (v : Vec3) : Ry a (Ry b v) = Ry (a + b) v := by
  apply vext <;> vsimp <;> simp only [cos_add, sin_add] <;> ring

lemma Ez (a : ℝ) (v : Vec3) : nrm (Rz a v - v) ≤ |a| * nrm v := by
  have := nrm_disp_Rz a 0 v; rwa [Rz_zero, sub_zero] at this

lemma Ey (a : ℝ) (v : Vec3) : nrm (Ry a v - v) ≤ |a| * nrm v := by
  have := nrm_disp_Ry a 0 v; rwa [Ry_zero, sub_zero] at this

/-! ### scalar bounds -/

lemma sin_mul_ge (a : ℝ) : a ^ 2 - a ^ 4 / 6 ≤ a * sin a := by
  have h := abs_sub_sin_le a
  have h2 : a * (a - sin a) ≤ |a| * (|a| ^ 3 / 6) := by
    calc a * (a - sin a) ≤ |a * (a - sin a)| := le_abs_self _
      _ = |a| * |a - sin a| := abs_mul _ _
      _ ≤ |a| * (|a| ^ 3 / 6) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have e : |a| * (|a| ^ 3 / 6) = a ^ 4 / 6 := by
    have : |a| ^ 4 = a ^ 4 := by rw [pow_abs]; exact abs_of_nonneg (by positivity)
    rw [show |a| * (|a| ^ 3 / 6) = |a| ^ 4 / 6 by ring, this]
  nlinarith

lemma scal_q (a : ℝ) : (cos a - 1) ^ 2 + (sin a - a) ^ 2 ≤ (37 / 64) ^ 2 * a ^ 4 := by
  have e : (cos a - 1) ^ 2 + (sin a - a) ^ 2 = 2 - 2 * cos a - 2 * (a * sin a) + a ^ 2 := by
    linear_combination sin_sq_add_cos_sq a
  rw [e]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := a)
  have h2 := sin_mul_ge a
  nlinarith [pow_two_nonneg (a ^ 2)]

lemma scal_m2 (a : ℝ) : |sin a * cos a - a| ≤ 2 / 3 * |a| ^ 3 := by
  have h := abs_sub_sin_le (2 * a)
  have e : sin a * cos a - a = -((2 * a - sin (2 * a)) / 2) := by rw [sin_two_mul]; ring
  rw [e, abs_neg, abs_div, abs_two]
  calc |2 * a - sin (2 * a)| / 2 ≤ |2 * a| ^ 3 / 6 / 2 := by gcongr
    _ = 2 / 3 * |a| ^ 3 := by rw [abs_mul, abs_two]; ring

lemma sin_sq_le' (a : ℝ) : sin a ^ 2 ≤ a ^ 2 := Real.sin_sq_le_sq

/-! ### first-order splitting of one rotation -/

lemma Qz (a : ℝ) (v : Vec3) : nrm (Rz a v - v - a • cross ez v) ≤ 37 / 64 * a ^ 2 * nrm v := by
  apply nrm_le_of (mul_nonneg (by positivity) (nrm_nonneg v))
  have e : en2 (Rz a v - v - a • cross ez v) = ((cos a - 1) ^ 2 + (sin a - a) ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    vsimp; ring
  rw [e, mul_pow, mul_pow, nrm_sq]
  have h1 := scal_q a
  have h2 : v 0 ^ 2 + v 1 ^ 2 ≤ en2 v := by unfold en2 dot; nlinarith [sq_nonneg (v 2)]
  have h3 : (a ^ 2) ^ 2 = a ^ 4 := by ring
  rw [h3]
  calc ((cos a - 1) ^ 2 + (sin a - a) ^ 2) * (v 0 ^ 2 + v 1 ^ 2) ≤ (37 / 64) ^ 2 * a ^ 4 * (v 0 ^ 2 + v 1 ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ (37 / 64) ^ 2 * a ^ 4 * en2 v := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma Qy (a : ℝ) (v : Vec3) : nrm (Ry a v - v - a • cross ey v) ≤ 37 / 64 * a ^ 2 * nrm v := by
  apply nrm_le_of (mul_nonneg (by positivity) (nrm_nonneg v))
  have e : en2 (Ry a v - v - a • cross ey v) = ((cos a - 1) ^ 2 + (sin a - a) ^ 2) * (v 0 ^ 2 + v 2 ^ 2) := by
    vsimp; ring
  rw [e, mul_pow, mul_pow, nrm_sq]
  have h1 := scal_q a
  have h2 : v 0 ^ 2 + v 2 ^ 2 ≤ en2 v := by unfold en2 dot; nlinarith [sq_nonneg (v 1)]
  have h3 : (a ^ 2) ^ 2 = a ^ 4 := by ring
  rw [h3]
  calc ((cos a - 1) ^ 2 + (sin a - a) ^ 2) * (v 0 ^ 2 + v 2 ^ 2) ≤ (37 / 64) ^ 2 * a ^ 4 * (v 0 ^ 2 + v 2 ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ (37 / 64) ^ 2 * a ^ 4 * en2 v := mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### the south `ψψ` term (Rodrigues) -/

lemma south_rod (a t : ℝ) (V : Vec3) :
    Rz a (Ry t (Rz a V)) - Ry t V - a • (cross ez (Ry t V) + Ry t (cross ez V)) =
      Ry π ((-sin t) • cross ![sin a - a, cos a - 1, 0] V +
        (1 + cos t) • (sin a ^ 2 • ![V 0, -V 1, 0] + (sin a * cos a - a) • ![V 1, V 0, 0])) := by
  have h := sin_sq_add_cos_sq a
  apply vext <;> vsimp <;> (try simp only [cos_pi, sin_pi])
  · linear_combination (V 0 * cos t) * h
  · linear_combination (V 1) * h
  · ring

lemma south_pp (a t : ℝ) (V : Vec3) :
    nrm (Rz a (Ry t (Rz a V)) - Ry t V - a • (cross ez (Ry t V) + Ry t (cross ez V))) ≤
      (37 / 64 * |sin t| + (1 + cos t) * (1 + 2 / 3 * |a|)) * a ^ 2 * nrm V := by
  rw [south_rod, nrm_Ry]
  set q : Vec3 := ![sin a - a, cos a - 1, 0]
  set P : Vec3 := ![V 0, -V 1, 0]
  set Q : Vec3 := ![V 1, V 0, 0]
  have hq : nrm q ≤ 37 / 64 * a ^ 2 := by
    apply nrm_le_of (by positivity)
    have := scal_q a
    have e : en2 q = (cos a - 1) ^ 2 + (sin a - a) ^ 2 := by simp only [q]; vsimp; ring
    rw [e]; nlinarith
  have hP : nrm P ≤ nrm V := by
    apply nrm_le_of (nrm_nonneg _); rw [nrm_sq]; simp only [P]; vsimp; nlinarith [sq_nonneg (V 2)]
  have hQ : nrm Q ≤ nrm V := by
    apply nrm_le_of (nrm_nonneg _); rw [nrm_sq]; simp only [Q]; vsimp; nlinarith [sq_nonneg (V 2)]
  have hc : 0 ≤ 1 + cos t := by linarith [neg_one_le_cos t]
  have hV := nrm_nonneg V
  have t1 : nrm ((-sin t) • cross q V) ≤ |sin t| * (37 / 64 * a ^ 2) * nrm V := by
    rw [nrm_smul, abs_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((nrm_cross_le q V).trans (mul_le_mul_of_nonneg_right hq hV)) (abs_nonneg _)
  have t2 : nrm (sin a ^ 2 • P) ≤ a ^ 2 * nrm V := by
    rw [nrm_smul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (sin_sq_le' a) hP (nrm_nonneg _) (sq_nonneg _)
  have t3 : nrm ((sin a * cos a - a) • Q) ≤ 2 / 3 * |a| * a ^ 2 * nrm V := by
    rw [nrm_smul]
    have : 2 / 3 * |a| ^ 3 = 2 / 3 * |a| * a ^ 2 := by rw [← sq_abs a]; ring
    rw [← this]; exact mul_le_mul (scal_m2 a) hQ (nrm_nonneg _) (by positivity)
  have t23 : nrm ((1 + cos t) • (sin a ^ 2 • P + (sin a * cos a - a) • Q)) ≤
      (1 + cos t) * ((1 + 2 / 3 * |a|) * a ^ 2 * nrm V) := by
    rw [nrm_smul, abs_of_nonneg hc]
    apply mul_le_mul_of_nonneg_left _ hc
    have := nrm_add_le (sin a ^ 2 • P) ((sin a * cos a - a) • Q)
    nlinarith
  have := nrm_add_le ((-sin t) • cross q V) ((1 + cos t) • (sin a ^ 2 • P + (sin a * cos a - a) • Q))
  nlinarith

/-- `‖e_z × Ry t U + Ry t (e_z × U)‖ ≤ 2 |cos (t/2)| ‖U‖` -/
lemma lin_south (t : ℝ) (U : Vec3) : nrm (cross ez (Ry t U) + Ry t (cross ez U)) ≤ 2 * |cos (t / 2)| * nrm U := by
  have e : cross ez (Ry t U) + Ry t (cross ez U) = cross ![sin t, 0, 1 + cos t] (Ry t U) := by
    have h := sin_sq_add_cos_sq t
    apply vext <;> vsimp
    · ring
    · linear_combination (-U 0) * h
    · ring
  rw [e]
  refine (nrm_cross_le _ _).trans (le_of_eq ?_)
  rw [nrm_Ry]; congr 1
  apply le_antisymm
  · apply nrm_le_of (by positivity)
    vsimp
    have := cos_half t; have s2 : sin t = 2 * sin (t / 2) * cos (t / 2) := by rw [← sin_two_mul]; ring_nf
    rw [mul_pow, sq_abs, this, s2]; nlinarith [sin_sq_add_cos_sq (t / 2)]
  · unfold nrm
    apply Real.le_sqrt_of_sq_le
    vsimp
    have := cos_half t; have s2 : sin t = 2 * sin (t / 2) * cos (t / 2) := by rw [← sin_two_mul]; ring_nf
    rw [mul_pow, sq_abs, this, s2]; nlinarith [sin_sq_add_cos_sq (t / 2)]

/-! ### linearity helpers -/

lemma Rz_smul (a c : ℝ) (v : Vec3) : Rz a (c • v) = c • Rz a v := by apply vext <;> vsimp <;> ring
lemma Ry_smul (a c : ℝ) (v : Vec3) : Ry a (c • v) = c • Ry a v := by apply vext <;> vsimp <;> ring
lemma Rz_add (a : ℝ) (u v : Vec3) : Rz a (u + v) = Rz a u + Rz a v := by apply vext <;> vsimp <;> ring
lemma Ry_add (a : ℝ) (u v : Vec3) : Ry a (u + v) = Ry a u + Ry a v := by apply vext <;> vsimp <;> ring
lemma Rz_ez (a : ℝ) : Rz a ez = ez := by apply vext <;> vsimp <;> ring
lemma Ry_ey (a : ℝ) : Ry a ey = ey := by apply vext <;> vsimp <;> ring
lemma cross_add_left (u v w : Vec3) : cross (u + v) w = cross u w + cross v w := by apply vext <;> vsimp <;> ring
lemma cross_smul_right (c : ℝ) (u v : Vec3) : cross u (c • v) = c • cross u v := by apply vext <;> vsimp <;> ring

lemma nrm_ez : nrm ez = 1 := by unfold nrm en2 dot ez; simp
lemma nrm_ey : nrm ey = 1 := by unfold nrm en2 dot ey; simp

lemma nrm_Kz (X : Vec3) : nrm (cross ez X) ≤ nrm X := by
  have := nrm_cross_le ez X; rwa [nrm_ez, one_mul] at this
lemma nrm_Ky (X : Vec3) : nrm (cross ey X) ≤ nrm X := by
  have := nrm_cross_le ey X; rwa [nrm_ey, one_mul] at this

lemma nrm_add5 (x1 x2 x3 x4 x5 : Vec3) : nrm (x1 + x2 + x3 + x4 + x5) ≤ nrm x1 + nrm x2 + nrm x3 + nrm x4 + nrm x5 := by
  have := nrm_add_le (x1 + x2 + x3 + x4) x5; have := nrm_add_le (x1 + x2 + x3) x4
  have := nrm_add_le (x1 + x2) x3; have := nrm_add_le x1 x2; linarith

lemma nrm_add6 (x1 x2 x3 x4 x5 x6 : Vec3) :
    nrm (x1 + x2 + x3 + x4 + x5 + x6) ≤ nrm x1 + nrm x2 + nrm x3 + nrm x4 + nrm x5 + nrm x6 := by
  have := nrm_add_le (x1 + x2 + x3 + x4 + x5) x6; have := nrm_add5 x1 x2 x3 x4 x5; linarith

lemma nrm_smul_le {c : ℝ} {X : Vec3} {B : ℝ} (h : nrm X ≤ B) : nrm (c • X) ≤ |c| * B := by
  rw [nrm_smul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-! ### the second-order expansions -/

/-- **standard frame** -/
theorem q2_std (a b c ψ0 t0 φ0 : ℝ) (v : Vec3) :
    nrm (Rz (ψ0 + a) (Ry (t0 + b) (Rz (φ0 + c) v)) - Rz ψ0 (Ry t0 (Rz φ0 v))
      - a • cross ez (Rz ψ0 (Ry t0 (Rz φ0 v)))
      - b • cross (Rz ψ0 ey) (Rz ψ0 (Ry t0 (Rz φ0 v)))
      - c • cross (Rz ψ0 (Ry t0 ez)) (Rz ψ0 (Ry t0 (Rz φ0 v)))) ≤
      (37 / 64 * (a ^ 2 + b ^ 2 + c ^ 2) + |a| * |b| + |a| * |c| + |b| * |c|) * nrm v := by
  set W := Rz φ0 v with hW
  set Z := Rz c W with hZ
  set Y0 := Ry t0 W with hY0
  set Y := Ry t0 (Ry b Z) with hY
  have r1 : Rz (φ0 + c) v = Z := by rw [hZ, hW, Rz_Rz, add_comm]
  have r2 : Ry (t0 + b) Z = Y := by rw [hY, Ry_Ry]
  have r3 : Rz (ψ0 + a) Y = Rz ψ0 (Rz a Y) := (Rz_Rz ψ0 a _).symm
  have l1 : cross ez (Rz ψ0 Y0) = Rz ψ0 (cross ez Y0) := by rw [← Rz_cross, Rz_ez]
  have l2 : cross (Rz ψ0 ey) (Rz ψ0 Y0) = Rz ψ0 (Ry t0 (cross ey W)) := by
    rw [Rz_cross, hY0, ← Ry_cross, Ry_ey]
  have l3 : cross (Rz ψ0 (Ry t0 ez)) (Rz ψ0 Y0) = Rz ψ0 (Ry t0 (cross ez W)) := by
    rw [Rz_cross, hY0, Ry_cross]
  rw [r1, r2, r3, l1, l2, l3]
  have e : Rz ψ0 (Rz a Y) - Rz ψ0 Y0 - a • Rz ψ0 (cross ez Y0) - b • Rz ψ0 (Ry t0 (cross ey W))
      - c • Rz ψ0 (Ry t0 (cross ez W)) =
      Rz ψ0 ((Rz a Y - Y - a • cross ez Y) + a • cross ez (Y - Y0) + Ry t0 (Ry b Z - Z - b • cross ey Z) +
        Ry t0 (b • cross ey (Z - W)) + Ry t0 (Z - W - c • cross ez W)) := by
    rw [hY, hY0, hZ]; apply vext <;> vsimp <;> ring
  rw [e, nrm_Rz]
  refine (nrm_add5 _ _ _ _ _).trans ?_
  have nW : nrm W = nrm v := by rw [hW, nrm_Rz]
  have nZ : nrm Z = nrm v := by rw [hZ, nrm_Rz, nW]
  have nY : nrm Y = nrm v := by rw [hY, nrm_Ry, nrm_Ry, nZ]
  have dZW : nrm (Z - W) ≤ |c| * nrm v := by rw [← nW]; exact Ez c W
  have dY : nrm (Y - Y0) ≤ |b| * nrm v + |c| * nrm v := by
    have e2 : Y - Y0 = Ry t0 ((Ry b Z - Z) + (Z - W)) := by rw [hY, hY0, Ry_sub]; congr 1; abel
    rw [e2, nrm_Ry]
    refine (nrm_add_le _ _).trans (add_le_add ?_ dZW)
    rw [← nZ]; exact Ey b Z
  have p1 : nrm (Rz a Y - Y - a • cross ez Y) ≤ 37 / 64 * a ^ 2 * nrm v := by rw [← nY]; exact Qz a Y
  have p2 : nrm (a • cross ez (Y - Y0)) ≤ |a| * (|b| * nrm v + |c| * nrm v) :=
    nrm_smul_le ((nrm_Kz _).trans dY)
  have p3 : nrm (Ry t0 (Ry b Z - Z - b • cross ey Z)) ≤ 37 / 64 * b ^ 2 * nrm v := by
    rw [nrm_Ry, ← nZ]; exact Qy b Z
  have p4 : nrm (Ry t0 (b • cross ey (Z - W))) ≤ |b| * (|c| * nrm v) := by
    rw [nrm_Ry]; exact nrm_smul_le ((nrm_Ky _).trans dZW)
  have p5 : nrm (Ry t0 (Z - W - c • cross ez W)) ≤ 37 / 64 * c ^ 2 * nrm v := by
    rw [nrm_Ry, ← nW]; exact Qz c W
  have hv := nrm_nonneg v
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]

/-- the derivative-like operator of the two south `ψ` rotations -/
def linS (t0 : ℝ) (U : Vec3) : Vec3 := cross ez (Ry t0 U) + Ry t0 (cross ez U)

/-- **south frame** -/
theorem q2_south (a b c ψ0 t0 φ0 : ℝ) (v : Vec3) :
    nrm (Rz (ψ0 + a) (Ry (t0 + b) (Rz (ψ0 + a) (Rz (φ0 + c) v))) - Rz ψ0 (Ry t0 (Rz ψ0 (Rz φ0 v)))
      - a • cross (ez + Rz ψ0 (Ry t0 ez)) (Rz ψ0 (Ry t0 (Rz ψ0 (Rz φ0 v))))
      - b • cross (Rz ψ0 ey) (Rz ψ0 (Ry t0 (Rz ψ0 (Rz φ0 v))))
      - c • cross (Rz ψ0 (Ry t0 ez)) (Rz ψ0 (Ry t0 (Rz ψ0 (Rz φ0 v))))) ≤
      (37 / 64 * (b ^ 2 + c ^ 2) + |b| * |c| + 2 * |a| * |b| + 2 * |cos (t0 / 2)| * |a| * |c| +
        (37 / 64 * |sin t0| + (1 + cos t0) * (1 + 2 / 3 * |a|)) * a ^ 2) * nrm v := by
  set W := Rz φ0 v with hW
  set Z := Rz c W with hZ
  set V := Rz ψ0 Z with hV
  set V0 := Rz ψ0 W with hV0
  have r1 : Rz (ψ0 + a) (Rz (φ0 + c) v) = Rz a V := by
    rw [hV, hZ, hW]; simp only [Rz_Rz]; congr 1; ring
  have r2 : Ry (t0 + b) (Rz a V) = Ry t0 (Ry b (Rz a V)) := by rw [Ry_Ry]
  have r3 : Rz (ψ0 + a) (Ry t0 (Ry b (Rz a V))) = Rz ψ0 (Rz a (Ry t0 (Ry b (Rz a V)))) := (Rz_Rz ψ0 a _).symm
  have l1 : cross (ez + Rz ψ0 (Ry t0 ez)) (Rz ψ0 (Ry t0 V0)) = Rz ψ0 (linS t0 V0) := by
    rw [cross_add_left, Rz_cross, linS, Rz_add]
    congr 1
    rw [← Rz_cross, Rz_ez]
    rw [Ry_cross]
  have l2 : cross (Rz ψ0 ey) (Rz ψ0 (Ry t0 V0)) = Rz ψ0 (Ry t0 (cross ey V0)) := by
    rw [Rz_cross, ← Ry_cross, Ry_ey]
  have l3 : cross (Rz ψ0 (Ry t0 ez)) (Rz ψ0 (Ry t0 V0)) = Rz ψ0 (Ry t0 (Rz ψ0 (cross ez W))) := by
    rw [Rz_cross, Ry_cross, hV0, ← Rz_cross, Rz_ez]
  rw [r1, r2, r3, l1, l2, l3]
  set D : Vec3 → Vec3 := fun x => Ry t0 (Ry b x) - Ry t0 x with hD
  have e : Rz ψ0 (Rz a (Ry t0 (Ry b (Rz a V)))) - Rz ψ0 (Ry t0 V0) - a • Rz ψ0 (linS t0 V0) -
      b • Rz ψ0 (Ry t0 (cross ey V0)) - c • Rz ψ0 (Ry t0 (Rz ψ0 (cross ez W))) =
      Rz ψ0 ((Rz a (Ry t0 (Rz a V)) - Ry t0 V - a • linS t0 V) +
        ((Rz a (D (Rz a V)) - D (Rz a V)) + D (Rz a V - V)) + a • linS t0 (V - V0) +
        Ry t0 (b • cross ey (V - V0)) + Ry t0 (Ry b V - V - b • cross ey V) +
        Ry t0 (Rz ψ0 (Z - W - c • cross ez W))) := by
    rw [hD, hV, hV0, hZ]; simp only [linS]; apply vext <;> vsimp <;> ring
  rw [e, nrm_Rz]
  refine (nrm_add6 _ _ _ _ _ _).trans ?_
  have nW : nrm W = nrm v := by rw [hW, nrm_Rz]
  have nZ : nrm Z = nrm v := by rw [hZ, nrm_Rz, nW]
  have nV : nrm V = nrm v := by rw [hV, nrm_Rz, nZ]
  have dZW : nrm (Z - W) ≤ |c| * nrm v := by rw [← nW]; exact Ez c W
  have dVV : nrm (V - V0) ≤ |c| * nrm v := by rw [hV, hV0, Rz_sub, nrm_Rz]; exact dZW
  have nD : ∀ x, nrm (D x) ≤ |b| * nrm x := by
    intro x; simp only [hD]; rw [Ry_sub, nrm_Ry]; exact Ey b x
  have hv := nrm_nonneg v
  have p1 : nrm (Rz a (Ry t0 (Rz a V)) - Ry t0 V - a • linS t0 V) ≤
      (37 / 64 * |sin t0| + (1 + cos t0) * (1 + 2 / 3 * |a|)) * a ^ 2 * nrm v := by
    rw [← nV]; exact south_pp a t0 V
  have p2 : nrm ((Rz a (D (Rz a V)) - D (Rz a V)) + D (Rz a V - V)) ≤ 2 * |a| * |b| * nrm v := by
    refine (nrm_add_le _ _).trans ?_
    have q1 : nrm (Rz a (D (Rz a V)) - D (Rz a V)) ≤ |a| * (|b| * nrm v) := by
      refine (Ez a _).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      have := nD (Rz a V); rwa [nrm_Rz, nV] at this
    have q2 : nrm (D (Rz a V - V)) ≤ |b| * (|a| * nrm v) := by
      refine (nD _).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      rw [← nV]; exact Ez a V
    nlinarith
  have p3 : nrm (a • linS t0 (V - V0)) ≤ |a| * (2 * |cos (t0 / 2)| * (|c| * nrm v)) :=
    nrm_smul_le ((lin_south t0 _).trans (mul_le_mul_of_nonneg_left dVV (by positivity)))
  have p4 : nrm (Ry t0 (b • cross ey (V - V0))) ≤ |b| * (|c| * nrm v) := by
    rw [nrm_Ry]; exact nrm_smul_le ((nrm_Ky _).trans dVV)
  have p5 : nrm (Ry t0 (Ry b V - V - b • cross ey V)) ≤ 37 / 64 * b ^ 2 * nrm v := by
    rw [nrm_Ry, ← nV]; exact Qy b V
  have p6 : nrm (Ry t0 (Rz ψ0 (Z - W - c • cross ez W))) ≤ 37 / 64 * c ^ 2 * nrm v := by
    rw [nrm_Ry, nrm_Rz, ← nW]; exact Qz c W
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg (cos (t0 / 2))]

end
end N5Far
