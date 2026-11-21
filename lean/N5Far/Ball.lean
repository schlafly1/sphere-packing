/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Far.Cell
/-!
# Ball (Lipschitz) enclosure of a cell's normals

The box enclosure `cellN` of the normals over a whole cell is too loose (a rotated box grows, and `dotW` pays the
`ℓ¹` norm of the witness). Here, as in the C++ search, the normals of a cell are enclosed in a Euclidean ball around
the normals at the cell's midpoint `x₀`:

  `‖n(t, ψ, φ) − n(t₀, ψ₀, φ₀)‖ ≤ (127/128) (|t − t₀| + κ |ψ − ψ₀|) + (3/4) |φ − φ₀|`,

with `κ = 1` in the standard frame and `κ = 2 |cos (t₀/2)|` in the south frame (`disp`). The proof is elementary:
`n = Rz ψ · Ry t · Rz φ · n₀` (standard) or `Rz ψ · Ry t · Rz ψ · Rz φ · n₀` (south), rotations are isometries, a
rotation by `a` vs `b` moves a vector by at most `|a − b|` times its distance from the axis, and the south `ψ`-step is
a rotation whose quaternion is computed explicitly (`south_alg`).

The checker `cellOK` then needs `w · n(x₀) > ‖w‖ · D`; it is tested as `l > 0 ∧ ‖w‖² D² < l²` with integers.
-/
namespace N5Far
open Real SphereTriangles Iv

noncomputable section

def rz (C S : ℝ) (v : Vec3) : Vec3 := ![C * v 0 - S * v 1, S * v 0 + C * v 1, v 2]
def ry (C S : ℝ) (v : Vec3) : Vec3 := ![C * v 0 + S * v 2, v 1, -S * v 0 + C * v 2]
def Rz (a : ℝ) (v : Vec3) : Vec3 := rz (cos a) (sin a) v
def Ry (a : ℝ) (v : Vec3) : Vec3 := ry (cos a) (sin a) v
def en2 (v : Vec3) : ℝ := dot v v
def nrm (v : Vec3) : ℝ := √(en2 v)

lemma en2_nonneg (v : Vec3) : 0 ≤ en2 v := by
  unfold en2 dot; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

lemma nrm_nonneg (v : Vec3) : 0 ≤ nrm v := Real.sqrt_nonneg _

lemma nrm_sq (v : Vec3) : nrm v ^ 2 = en2 v := Real.sq_sqrt (en2_nonneg v)

lemma nrm_le_of {v : Vec3} {x : ℝ} (hx : 0 ≤ x) (h : en2 v ≤ x ^ 2) : nrm v ≤ x := by
  unfold nrm; rw [← Real.sqrt_sq hx]; exact Real.sqrt_le_sqrt h

lemma vext {u v : Vec3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  funext i; fin_cases i <;> assumption

/-! ### linear algebra -/

lemma lagrange (u v : Vec3) : dot u v ^ 2 ≤ en2 u * en2 v := by
  unfold en2 dot
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 1 * v 2 - u 2 * v 1), sq_nonneg (u 0 * v 2 - u 2 * v 0)]

lemma abs_dot_le (u v : Vec3) : |dot u v| ≤ nrm u * nrm v := by
  rw [nrm, nrm, ← Real.sqrt_mul (en2_nonneg u)]
  exact Real.abs_le_sqrt (lagrange u v)

lemma nrm_add_le (u v : Vec3) : nrm (u + v) ≤ nrm u + nrm v := by
  apply nrm_le_of (add_nonneg (nrm_nonneg u) (nrm_nonneg v))
  have e : en2 (u + v) = en2 u + 2 * dot u v + en2 v := by simp only [Rz, Ry, rz, ry, en2, dot, cross, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have := abs_dot_le u v
  rw [e, add_sq, nrm_sq, nrm_sq]
  nlinarith [le_abs_self (dot u v)]

lemma en2_rz {C S : ℝ} (h : S ^ 2 + C ^ 2 = 1) (v : Vec3) : en2 (rz C S v) = en2 v := by
  simp only [Rz, Ry, rz, ry, en2, dot, cross, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linear_combination (v 0 ^ 2 + v 1 ^ 2) * h

lemma en2_ry {C S : ℝ} (h : S ^ 2 + C ^ 2 = 1) (v : Vec3) : en2 (ry C S v) = en2 v := by
  simp only [Rz, Ry, rz, ry, en2, dot, cross, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linear_combination (v 0 ^ 2 + v 2 ^ 2) * h

lemma nrm_Rz (a : ℝ) (v : Vec3) : nrm (Rz a v) = nrm v := by
  unfold nrm Rz; rw [en2_rz (sin_sq_add_cos_sq a)]

lemma nrm_Ry (a : ℝ) (v : Vec3) : nrm (Ry a v) = nrm v := by
  unfold nrm Ry; rw [en2_ry (sin_sq_add_cos_sq a)]

lemma Rz_sub (a : ℝ) (u v : Vec3) : Rz a u - Rz a v = Rz a (u - v) := by
  apply vext <;> simp only [Rz, Ry, rz, ry, en2, dot, cross, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

lemma Ry_sub (a : ℝ) (u v : Vec3) : Ry a u - Ry a v = Ry a (u - v) := by
  apply vext <;> simp only [Rz, Ry, rz, ry, en2, dot, cross, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

lemma Rz_Rz (a b : ℝ) (v : Vec3) : Rz a (Rz b v) = Rz (a + b) v := by
  apply vext <;> simp only [Rz, Ry, rz, ry, en2, dot, cross, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> simp only [cos_add, sin_add] <;> ring

lemma Rz_cross (a : ℝ) (u v : Vec3) : cross (Rz a u) (Rz a v) = Rz a (cross u v) := by
  have h := sin_sq_add_cos_sq a
  apply vext <;> simp only [Rz, Ry, rz, ry, en2, dot, cross, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · ring
  · ring
  · linear_combination (u 0 * v 1 - u 1 * v 0) * h

lemma Ry_cross (a : ℝ) (u v : Vec3) : cross (Ry a u) (Ry a v) = Ry a (cross u v) := by
  have h := sin_sq_add_cos_sq a
  apply vext <;> simp only [Rz, Ry, rz, ry, en2, dot, cross, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · ring
  · linear_combination (u 2 * v 0 - u 0 * v 2) * h
  · ring

lemma Fm_eq (t ψ : ℝ) (v : Vec3) : Fm t ψ v = Rz ψ (Ry t v) := by
  apply vext <;> simp only [Fm, Rz, Ry, rz, ry, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] <;> ring

lemma pv_Rz (α c : ℝ) : pv (α - c) = Rz α (pv (-c)) := by
  apply vext <;> simp only [pv, Rz, rz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, sub_eq_add_neg, cos_add, sin_add] <;> ring

/-! ### displacement of a rotated vector -/

lemma chord (a b : ℝ) : (cos a - cos b) ^ 2 + (sin a - sin b) ^ 2 ≤ (a - b) ^ 2 := by
  have e : (cos a - cos b) ^ 2 + (sin a - sin b) ^ 2 = 2 - 2 * cos (a - b) := by
    rw [cos_sub]; linear_combination sin_sq_add_cos_sq a + sin_sq_add_cos_sq b
  have := Real.one_sub_sq_div_two_le_cos (x := a - b)
  linarith

lemma disp_Rz (a b : ℝ) (v : Vec3) : en2 (Rz a v - Rz b v) ≤ (a - b) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
  have e : en2 (Rz a v - Rz b v) = ((cos a - cos b) ^ 2 + (sin a - sin b) ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    simp only [Rz, Ry, rz, ry, en2, dot, cross, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  rw [e]; exact mul_le_mul_of_nonneg_right (chord a b) (by positivity)

lemma disp_Ry (a b : ℝ) (v : Vec3) : en2 (Ry a v - Ry b v) ≤ (a - b) ^ 2 * en2 v := by
  have e : en2 (Ry a v - Ry b v) = ((cos a - cos b) ^ 2 + (sin a - sin b) ^ 2) * (v 0 ^ 2 + v 2 ^ 2) := by
    simp only [Rz, Ry, rz, ry, en2, dot, cross, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  rw [e]
  calc _ ≤ (a - b) ^ 2 * (v 0 ^ 2 + v 2 ^ 2) := mul_le_mul_of_nonneg_right (chord a b) (by positivity)
    _ ≤ (a - b) ^ 2 * en2 v := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _); unfold en2 dot; nlinarith [sq_nonneg (v 1)]

lemma nrm_disp_Rz (a b : ℝ) (v : Vec3) : nrm (Rz a v - Rz b v) ≤ |a - b| * nrm v := by
  apply nrm_le_of (mul_nonneg (abs_nonneg _) (nrm_nonneg _))
  rw [mul_pow, sq_abs, nrm_sq]
  refine (disp_Rz a b v).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  unfold en2 dot; nlinarith [sq_nonneg (v 2)]

lemma nrm_disp_Rz' (a b : ℝ) (v : Vec3) {ρ : ℝ} (hρ : 0 ≤ ρ) (h : v 0 ^ 2 + v 1 ^ 2 ≤ ρ ^ 2) :
    nrm (Rz a v - Rz b v) ≤ |a - b| * ρ := by
  apply nrm_le_of (mul_nonneg (abs_nonneg _) hρ)
  rw [mul_pow, sq_abs]
  exact (disp_Rz a b v).trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))

lemma nrm_disp_Ry (a b : ℝ) (v : Vec3) : nrm (Ry a v - Ry b v) ≤ |a - b| * nrm v := by
  apply nrm_le_of (mul_nonneg (abs_nonneg _) (nrm_nonneg _))
  rw [mul_pow, sq_abs, nrm_sq]; exact disp_Ry a b v

/-! ### the south `ψ`-step: `Rz h · Ry t · Rz h` vs `Ry t` (explicit quaternion) -/

lemma south_alg (ch sh c s : ℝ) (hh : sh ^ 2 + ch ^ 2 = 1) (ht : s ^ 2 + c ^ 2 = 1) (V : Vec3) :
    en2 (rz (ch ^ 2 - sh ^ 2) (2 * sh * ch) (ry (c ^ 2 - s ^ 2) (2 * s * c) (rz (ch ^ 2 - sh ^ 2) (2 * sh * ch) V))
        - ry (c ^ 2 - s ^ 2) (2 * s * c) V) =
      16 * sh ^ 2 * c ^ 2 * (1 - sh ^ 2 * c ^ 2) * en2 V -
        4 * (-2 * c * ch * s * sh * V 0 + 2 * c * s * sh ^ 2 * V 1 + 2 * c ^ 2 * ch * sh * V 2) ^ 2 := by
  simp only [Rz, Ry, rz, ry, en2, dot, cross, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination ((V 0)^2*c^4*ch^6 - (V 0)^2*c^4*ch^4*sh^2 + (V 0)^2*c^4*ch^4 - (V 0)^2*c^4*ch^2*sh^4 - 2*(V 0)^2*c^4*ch^2*sh^2 - (V 0)^2*c^4*ch^2 + (V 0)^2*c^4*sh^6 + (V 0)^2*c^4*sh^4 + 3*(V 0)^2*c^4*sh^2 - (V 0)^2*c^4 - 2*(V 0)^2*c^2*ch^6*s^2 + 2*(V 0)^2*c^2*ch^4*s^2*sh^2 - 2*(V 0)^2*c^2*ch^4*s^2 + 2*(V 0)^2*c^2*ch^2*s^2*sh^4 + 4*(V 0)^2*c^2*ch^2*s^2*sh^2 + 6*(V 0)^2*c^2*ch^2*s^2 - 2*(V 0)^2*c^2*s^2*sh^6 - 2*(V 0)^2*c^2*s^2*sh^4 - 2*(V 0)^2*c^2*s^2*sh^2 - 2*(V 0)^2*c^2*s^2 + 8*(V 0)^2*c^2*sh^2 + (V 0)^2*ch^6*s^4 - (V 0)^2*ch^4*s^4*sh^2 + (V 0)^2*ch^4*s^4 + 4*(V 0)^2*ch^4*sh^2 - (V 0)^2*ch^2*s^4*sh^4 - 2*(V 0)^2*ch^2*s^4*sh^2 - (V 0)^2*ch^2*s^4 + 4*(V 0)^2*ch^2*sh^4 + 4*(V 0)^2*ch^2*sh^2 + (V 0)^2*s^4*sh^6 + (V 0)^2*s^4*sh^4 + 3*(V 0)^2*s^4*sh^2 - (V 0)^2*s^4 - 8*(V 0)^2*s^2*sh^2 + 4*(V 0)^2*sh^2 - 4*(V 0)*(V 1)*c^4*ch^5*sh - 4*(V 0)*(V 1)*c^4*ch^3*sh + 4*(V 0)*(V 1)*c^4*ch*sh^5 + 4*(V 0)*(V 1)*c^4*ch*sh^3 + 8*(V 0)*(V 1)*c^2*ch^5*s^2*sh + 8*(V 0)*(V 1)*c^2*ch^3*s^2*sh - 8*(V 0)*(V 1)*c^2*ch*s^2*sh^5 - 8*(V 0)*(V 1)*c^2*ch*s^2*sh^3 - 16*(V 0)*(V 1)*c^2*ch*s^2*sh - 4*(V 0)*(V 1)*ch^5*s^4*sh + 4*(V 0)*(V 1)*ch^5*sh - 4*(V 0)*(V 1)*ch^3*s^4*sh + 4*(V 0)*(V 1)*ch^3*sh + 4*(V 0)*(V 1)*ch*s^4*sh^5 + 4*(V 0)*(V 1)*ch*s^4*sh^3 - 4*(V 0)*(V 1)*ch*sh^5 - 4*(V 0)*(V 1)*ch*sh^3 + 4*(V 0)*(V 2)*c^3*ch^4*s - 4*(V 0)*(V 2)*c^3*s*sh^4 - 24*(V 0)*(V 2)*c^3*s*sh^2 - 4*(V 0)*(V 2)*c^3*s - 4*(V 0)*(V 2)*c*ch^4*s^3 + 4*(V 0)*(V 2)*c*s^3*sh^4 - 8*(V 0)*(V 2)*c*s^3*sh^2 + 4*(V 0)*(V 2)*c*s^3 + 16*(V 0)*(V 2)*c*s*sh^2 + 4*(V 1)^2*c^4*ch^4*sh^2 + 4*(V 1)^2*c^4*ch^2*sh^4 + 4*(V 1)^2*c^4*ch^2*sh^2 + 4*(V 1)^2*c^4*sh^2 - 8*(V 1)^2*c^2*ch^4*s^2*sh^2 - 8*(V 1)^2*c^2*ch^2*s^2*sh^4 - 8*(V 1)^2*c^2*ch^2*s^2*sh^2 + 8*(V 1)^2*c^2*s^2*sh^2 + 8*(V 1)^2*c^2*sh^2 + (V 1)^2*ch^6 + 4*(V 1)^2*ch^4*s^4*sh^2 - (V 1)^2*ch^4*sh^2 + (V 1)^2*ch^4 + 4*(V 1)^2*ch^2*s^4*sh^4 + 4*(V 1)^2*ch^2*s^4*sh^2 - (V 1)^2*ch^2*sh^4 - 2*(V 1)^2*ch^2*sh^2 - (V 1)^2*ch^2 + 4*(V 1)^2*s^4*sh^2 - 8*(V 1)^2*s^2*sh^2 + (V 1)^2*sh^6 + (V 1)^2*sh^4 + 3*(V 1)^2*sh^2 - (V 1)^2 - 8*(V 1)*(V 2)*c^3*ch^3*s*sh - 8*(V 1)*(V 2)*c^3*ch*s*sh^3 + 8*(V 1)*(V 2)*c*ch^3*s^3*sh + 8*(V 1)*(V 2)*c*ch*s^3*sh^3 + 8*(V 1)*(V 2)*c*ch*s*sh + 16*(V 2)^2*c^4*sh^2 + 4*(V 2)^2*c^2*ch^2*s^2 + 4*(V 2)^2*c^2*s^2*sh^2 - 4*(V 2)^2*c^2*s^2) * hh + (-4*sh^2*(-3*(V 0)^2*c^2*sh^2 - (V 0)^2*c^2 + (V 0)^2*s^2*sh^2 - (V 0)^2*s^2 - (V 0)^2*sh^2 + (V 0)^2 - 4*(V 0)*(V 2)*c*s*sh^2 + 4*(V 0)*(V 2)*c*s - 3*(V 1)^2*c^2*sh^2 - (V 1)^2*c^2 + (V 1)^2*s^2*sh^2 - (V 1)^2*s^2 - (V 1)^2*sh^2 + (V 1)^2 - 4*(V 1)*(V 2)*c*ch*s*sh - 4*(V 2)^2*c^2)) * ht

lemma cos_half (x : ℝ) : cos x = cos (x / 2) ^ 2 - sin (x / 2) ^ 2 := by
  have := cos_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at this
  linear_combination this + sin_sq_add_cos_sq (x / 2)

lemma south_step (h t : ℝ) (V : Vec3) : nrm (Rz h (Ry t (Rz h V)) - Ry t V) ≤ 2 * |cos (t / 2)| * |h| * nrm V := by
  apply nrm_le_of (mul_nonneg (by positivity) (nrm_nonneg V))
  have ch2 : cos h = cos (h / 2) ^ 2 - sin (h / 2) ^ 2 := cos_half h
  have sh2 : sin h = 2 * sin (h / 2) * cos (h / 2) := by rw [← sin_two_mul]; ring_nf
  have ct2 : cos t = cos (t / 2) ^ 2 - sin (t / 2) ^ 2 := cos_half t
  have st2 : sin t = 2 * sin (t / 2) * cos (t / 2) := by rw [← sin_two_mul]; ring_nf
  unfold Rz Ry; rw [ch2, sh2, ct2, st2,
    south_alg _ _ _ _ (sin_sq_add_cos_sq (h / 2)) (sin_sq_add_cos_sq (t / 2)) V]
  have hs : sin (h / 2) ^ 2 ≤ (h / 2) ^ 2 := Real.sin_sq_le_sq
  have hc : cos (t / 2) ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq (t / 2), sq_nonneg (sin (t / 2))]
  have hsh : sin (h / 2) ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq (h / 2), sq_nonneg (cos (h / 2))]
  have hV := en2_nonneg V
  have p1 : 0 ≤ sin (h / 2) ^ 2 * cos (t / 2) ^ 2 := by positivity
  have p2 : sin (h / 2) ^ 2 * cos (t / 2) ^ 2 ≤ 1 := by nlinarith
  rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, nrm_sq]
  have : 16 * sin (h / 2) ^ 2 * cos (t / 2) ^ 2 * (1 - sin (h / 2) ^ 2 * cos (t / 2) ^ 2) * en2 V ≤
      2 ^ 2 * cos (t / 2) ^ 2 * h ^ 2 * en2 V := by
    have q : 16 * sin (h / 2) ^ 2 * cos (t / 2) ^ 2 * (1 - sin (h / 2) ^ 2 * cos (t / 2) ^ 2) ≤
        2 ^ 2 * cos (t / 2) ^ 2 * h ^ 2 := by
      have a1 : 16 * sin (h / 2) ^ 2 * cos (t / 2) ^ 2 * (1 - sin (h / 2) ^ 2 * cos (t / 2) ^ 2) ≤
          16 * sin (h / 2) ^ 2 * cos (t / 2) ^ 2 := by nlinarith
      have a2 : 16 * sin (h / 2) ^ 2 * cos (t / 2) ^ 2 ≤ 16 * (h / 2) ^ 2 * cos (t / 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      nlinarith
    exact mul_le_mul_of_nonneg_right q hV
  nlinarith [sq_nonneg (-2 * cos (t / 2) * cos (h / 2) * sin (t / 2) * sin (h / 2) * V 0 +
    2 * cos (t / 2) * sin (t / 2) * sin (h / 2) ^ 2 * V 1 + 2 * cos (t / 2) ^ 2 * cos (h / 2) * sin (h / 2) * V 2)]

lemma south_step' (ψ ψ0 t0 : ℝ) (Y : Vec3) :
    nrm (Rz ψ (Ry t0 (Rz ψ Y)) - Rz ψ0 (Ry t0 (Rz ψ0 Y))) ≤ 2 * |cos (t0 / 2)| * |ψ - ψ0| * nrm Y := by
  have r : Rz ψ (Ry t0 (Rz ψ Y)) = Rz ψ0 (Rz (ψ - ψ0) (Ry t0 (Rz (ψ - ψ0) (Rz ψ0 Y)))) := by
    rw [Rz_Rz, Rz_Rz, show ψ0 + (ψ - ψ0) = ψ by ring, show ψ - ψ0 + ψ0 = ψ by ring]
  rw [r, Rz_sub, nrm_Rz]
  refine (south_step _ _ _).trans (le_of_eq ?_)
  rw [nrm_Rz]

/-! ### the reference normals -/

def n0 (k : Fin 3) : Vec3 := cross (pv (-(2 * π / 3 * ((k + 2 : Fin 3) : ℕ)))) (pv (-(2 * π / 3 * ((k + 1 : Fin 3) : ℕ))))

lemma fnorm_eq (t ψ α : ℝ) (k : Fin 3) : fnorm t ψ α k = Rz ψ (Ry t (Rz α (n0 k))) := by
  unfold fnorm fvert n0
  rw [Fm_eq, Fm_eq, Rz_cross, Ry_cross, pv_Rz α, pv_Rz α, Rz_cross]

lemma cross_pv_bounds {a b : ℝ} (h : cos (a - b) = -(1 / 2)) :
    (cross (pv a) (pv b)) 0 ^ 2 + (cross (pv a) (pv b)) 1 ^ 2 ≤ (3 / 4) ^ 2 ∧ en2 (cross (pv a) (pv b)) ≤ (127 / 128) ^ 2 := by
  have e1 : (cross (pv a) (pv b)) 0 ^ 2 + (cross (pv a) (pv b)) 1 ^ 2 = 3 / 16 * (2 - 2 * cos (a - b)) := by
    simp only [cross, pv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [cos_sub]
    have := h3
    linear_combination (3 / 16) * (sin_sq_add_cos_sq a + sin_sq_add_cos_sq b) +
      ((sin a - sin b) ^ 2 / 16 + (cos a - cos b) ^ 2 / 16) * this
  have e2 : (cross (pv a) (pv b)) 2 = 3 / 4 * sin (b - a) := by
    simp only [cross, pv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [sin_sub]; linear_combination (cos a * sin b - sin a * cos b) / 4 * h3
  have hs : sin (b - a) ^ 2 = 3 / 4 := by
    have hc : cos (b - a) = -(1 / 2) := by rw [← neg_sub, cos_neg]; exact h
    have := sin_sq_add_cos_sq (b - a); rw [hc] at this; linarith
  rw [h] at e1
  refine ⟨by rw [e1]; norm_num, ?_⟩
  have : en2 (cross (pv a) (pv b)) = ((cross (pv a) (pv b)) 0 ^ 2 + (cross (pv a) (pv b)) 1 ^ 2) +
    (cross (pv a) (pv b)) 2 ^ 2 := by unfold en2 dot; ring
  rw [this, e1, e2, mul_pow, hs]; norm_num

lemma n0_bounds (k : Fin 3) : (n0 k) 0 ^ 2 + (n0 k) 1 ^ 2 ≤ (3 / 4) ^ 2 ∧ en2 (n0 k) ≤ (127 / 128) ^ 2 := by
  unfold n0; apply cross_pv_bounds
  have c1 : cos (2 * π / 3) = -(1 / 2) := cos_2pi3
  have c2 : cos (2 * π / 3 * 2) = -(1 / 2) := cos_4pi3
  fin_cases k
  · simp only [Fin.zero_eta, zero_add, Fin.isValue]
    have : -(2 * π / 3 * (((2 : Fin 3) : ℕ) : ℝ)) - -(2 * π / 3 * (((1 : Fin 3) : ℕ) : ℝ)) = -(2 * π / 3) := by
      (try simp) <;> (try ring)
    rw [this, cos_neg, c1]
  · have : -(2 * π / 3 * ((((1 : Fin 3) + 2 : Fin 3) : ℕ) : ℝ)) - -(2 * π / 3 * ((((1 : Fin 3) + 1 : Fin 3) : ℕ) : ℝ))
        = 2 * π / 3 * 2 := by
      (try simp) <;> (try ring)
    simpa [this] using c2
  · have : -(2 * π / 3 * ((((2 : Fin 3) + 2 : Fin 3) : ℕ) : ℝ)) - -(2 * π / 3 * ((((2 : Fin 3) + 1 : Fin 3) : ℕ) : ℝ))
        = -(2 * π / 3) := by
      (try simp) <;> (try ring)
    simpa [this, cos_neg] using c1

lemma nrm_n0 (k : Fin 3) : nrm (n0 k) ≤ 127 / 128 := nrm_le_of (by norm_num) (n0_bounds k).2

/-- **displacement bound** for the normals of a cell -/
theorem disp (s : Bool) (t t0 ψ ψ0 φ φ0 : ℝ) (k : Fin 3) :
    nrm (fnorm t ψ (φ + beta s ψ) k - fnorm t0 ψ0 (φ0 + beta s ψ0) k) ≤
      127 / 128 * (|t - t0| + (if s then 2 * |cos (t0 / 2)| else 1) * |ψ - ψ0|) + 3 / 4 * |φ - φ0| := by
  have hn := nrm_n0 k
  have hρ := (n0_bounds k).1
  cases s
  · simp only [beta, ite_false, add_zero, Bool.false_eq_true, one_mul]
    rw [fnorm_eq, fnorm_eq]
    set X := Rz φ (n0 k); set X0 := Rz φ0 (n0 k)
    have e : Rz ψ (Ry t X) - Rz ψ0 (Ry t0 X0) =
        (Rz ψ (Ry t X - Ry t0 X)) + ((Rz ψ (Ry t0 X) - Rz ψ0 (Ry t0 X)) + Rz ψ0 (Ry t0 (X - X0))) := by
      simp only [← Rz_sub, ← Ry_sub]; abel
    rw [e]
    have a1 : nrm (Rz ψ (Ry t X - Ry t0 X)) ≤ |t - t0| * (127 / 128) := by
      rw [nrm_Rz]; refine (nrm_disp_Ry _ _ _).trans ?_
      rw [nrm_Rz]; exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
    have a2 : nrm (Rz ψ (Ry t0 X) - Rz ψ0 (Ry t0 X)) ≤ |ψ - ψ0| * (127 / 128) := by
      refine (nrm_disp_Rz _ _ _).trans ?_
      rw [nrm_Ry, nrm_Rz]; exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
    have a3 : nrm (Rz ψ0 (Ry t0 (X - X0))) ≤ |φ - φ0| * (3 / 4) := by
      rw [nrm_Rz, nrm_Ry]; exact nrm_disp_Rz' _ _ _ (by norm_num) hρ
    have := nrm_add_le (Rz ψ (Ry t X - Ry t0 X)) ((Rz ψ (Ry t0 X) - Rz ψ0 (Ry t0 X)) + Rz ψ0 (Ry t0 (X - X0)))
    have := nrm_add_le (Rz ψ (Ry t0 X) - Rz ψ0 (Ry t0 X)) (Rz ψ0 (Ry t0 (X - X0)))
    linarith
  · simp only [beta, ite_true]
    rw [fnorm_eq, fnorm_eq, add_comm φ ψ, add_comm φ0 ψ0, ← Rz_Rz, ← Rz_Rz]
    set Y := Rz φ (n0 k); set Y0 := Rz φ0 (n0 k)
    have e : Rz ψ (Ry t (Rz ψ Y)) - Rz ψ0 (Ry t0 (Rz ψ0 Y0)) =
        (Rz ψ (Ry t (Rz ψ Y) - Ry t0 (Rz ψ Y))) + ((Rz ψ (Ry t0 (Rz ψ Y)) - Rz ψ0 (Ry t0 (Rz ψ0 Y))) +
          Rz ψ0 (Ry t0 (Rz ψ0 (Y - Y0)))) := by
      simp only [← Rz_sub, ← Ry_sub]; abel
    rw [e]
    have hY : nrm Y ≤ 127 / 128 := by rw [nrm_Rz]; exact hn
    have a1 : nrm (Rz ψ (Ry t (Rz ψ Y) - Ry t0 (Rz ψ Y))) ≤ |t - t0| * (127 / 128) := by
      rw [nrm_Rz]; refine (nrm_disp_Ry _ _ _).trans ?_
      rw [nrm_Rz]; exact mul_le_mul_of_nonneg_left hY (abs_nonneg _)
    have a2 : nrm (Rz ψ (Ry t0 (Rz ψ Y)) - Rz ψ0 (Ry t0 (Rz ψ0 Y))) ≤
        2 * |cos (t0 / 2)| * |ψ - ψ0| * (127 / 128) := by
      refine (south_step' _ _ _ _).trans ?_
      exact mul_le_mul_of_nonneg_left hY (by positivity)
    have a3 : nrm (Rz ψ0 (Ry t0 (Rz ψ0 (Y - Y0)))) ≤ |φ - φ0| * (3 / 4) := by
      rw [nrm_Rz, nrm_Ry, nrm_Rz]; exact nrm_disp_Rz' _ _ _ (by norm_num) hρ
    have := nrm_add_le (Rz ψ (Ry t (Rz ψ Y) - Ry t0 (Rz ψ Y)))
      ((Rz ψ (Ry t0 (Rz ψ Y)) - Rz ψ0 (Ry t0 (Rz ψ0 Y))) + Rz ψ0 (Ry t0 (Rz ψ0 (Y - Y0))))
    have := nrm_add_le (Rz ψ (Ry t0 (Rz ψ Y)) - Rz ψ0 (Ry t0 (Rz ψ0 Y))) (Rz ψ0 (Ry t0 (Rz ψ0 (Y - Y0))))
    nlinarith [abs_nonneg (t - t0), abs_nonneg (ψ - ψ0), abs_nonneg (cos (t0 / 2))]

/-! ### the integer ball test -/

lemma frameI_south' (s : Bool) (T Ψ : Iv) : (frameI s T Ψ).south = s := by cases s <;> rfl









lemma R_mono {a b : Int} : R a ≤ R b ↔ a ≤ b :=
  ⟨fun h => by by_contra c; exact absurd h (not_le.2 (R_lt_R (not_le.1 c))), R_le_R⟩

lemma midr_sound {I : Iv} {x : ℝ} (h : I.Mem x) : |x - R (midr I).1| ≤ R (midr I).2 ∧ 0 ≤ (midr I).2 := by
  obtain ⟨h1, h2⟩ := h
  have hl : I.lo ≤ I.hi := R_mono.1 (h1.trans h2)
  have a : (midr I).1 - I.lo ≤ (midr I).2 := le_max_left _ _
  have b : I.hi - (midr I).1 ≤ (midr I).2 := le_max_right _ _
  refine ⟨abs_le.2 ⟨?_, ?_⟩, by unfold midr at *; omega⟩
  · have := R_le_R a; rw [R_sub] at this; linarith
  · have := R_le_R b; rw [R_sub] at this; linarith

lemma iabs_sound {I : Iv} {x : ℝ} (h : I.Mem x) : |x| ≤ R (iabs I) := by
  obtain ⟨h1, h2⟩ := h
  have a : -I.lo ≤ iabs I := by unfold iabs; split_ifs <;> omega
  have b : I.hi ≤ iabs I := by unfold iabs; split_ifs <;> omega
  have ra := R_le_R a; have rb := R_le_R b; rw [R_neg] at ra
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma kap_sound (s : Bool) (mt : Int) : (if s then 2 * |cos (R mt / 2)| else 1) ≤ R (kapI s mt) := by
  cases s
  · simp [kapI, R_S]
  · simp only [kapI, ite_true]
    have := iabs_sound (mem_sincosIv (mem_divInt (mem_pt mt) (d := 2) (by norm_num))).2
    push_cast at this
    have e : R (2 * iabs (sincosIv (divInt (pt mt) 2)).2) = 2 * R (iabs (sincosIv (divInt (pt mt) 2)).2) := by
      unfold R; push_cast; ring
    rw [e]; linarith

lemma R_cdiv (a d : Int) (hd : 0 < d) : R a / d ≤ R (cdiv a d) := by
  unfold R
  have := le_cdiv a d hd
  have hS := S_pos
  rw [div_div, mul_comm, ← div_div]
  exact div_le_div_of_nonneg_right this hS.le

lemma ballD_sound (s : Bool) {T Ψ Φ : Iv} {t ψ φ : ℝ} (ht : T.Mem t) (hψ : Ψ.Mem ψ) (hφ : Φ.Mem φ) :
    127 / 128 * (|t - R (midr T).1| + (if s then 2 * |cos (R (midr T).1 / 2)| else 1) * |ψ - R (midr Ψ).1|) +
      3 / 4 * |φ - R (midr Φ).1| ≤ R (ballD s T Ψ Φ) := by
  obtain ⟨at_, -⟩ := midr_sound ht
  obtain ⟨aψ, rψ0⟩ := midr_sound hψ
  obtain ⟨aφ, -⟩ := midr_sound hφ
  have k := kap_sound s (midr T).1
  have k0 : 0 ≤ (if s then 2 * |cos (R (midr T).1 / 2)| else (1 : ℝ)) := by split_ifs <;> positivity
  have m1 : (if s then 2 * |cos (R (midr T).1 / 2)| else 1) * |ψ - R (midr Ψ).1| ≤
      R (cdiv (kapI s (midr T).1 * (midr Ψ).2) S) := by
    refine le_trans ?_ (R_cdiv_S _)
    rw [← R_mul_R]
    exact mul_le_mul k aψ (abs_nonneg _) (k0.trans k)
  have m2 := R_cdiv (127 * ((midr T).2 + cdiv (kapI s (midr T).1 * (midr Ψ).2) S)) 128 (by norm_num)
  have m3 := R_cdiv (3 * (midr Φ).2) 4 (by norm_num)
  have e1 : R (127 * ((midr T).2 + cdiv (kapI s (midr T).1 * (midr Ψ).2) S)) =
      127 * (R (midr T).2 + R (cdiv (kapI s (midr T).1 * (midr Ψ).2) S)) := by unfold R; push_cast; ring
  have e2 : R (3 * (midr Φ).2) = 3 * R (midr Φ).2 := by unfold R; push_cast; ring
  rw [e1] at m2; rw [e2] at m3
  unfold ballD ballDK; rw [R_add]; push_cast at m2 m3
  linarith

lemma en2_wv (w : W) : en2 (wv w) = ((wn2 w : Int) : ℝ) := by
  simp only [en2, dot, wv, wn2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]; push_cast; ring

lemma okV_sound {V : V3I} {c n : Vec3} (hc : V.Mem c) {w : W} {D : Int} (hD : nrm (n - c) ≤ R D)
    (h : okV V w D = true) : 0 < dot n (wv w) := by
  simp only [okV, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hq⟩ := h
  set l := (dotW V w).lo
  have hdc := (mem_dotW hc w).1
  have split : dot n (wv w) = dot c (wv w) + dot (n - c) (wv w) := by
    simp only [dot, Pi.sub_apply]; ring
  have cs := abs_dot_le (n - c) (wv w)
  have hw : nrm (wv w) = √((wn2 w : Int) : ℝ) := by rw [nrm, en2_wv]
  have hw0 : 0 ≤ √((wn2 w : Int) : ℝ) := Real.sqrt_nonneg _
  -- `l > D √wn2`
  have key : (D : ℝ) * √((wn2 w : Int) : ℝ) < l := by
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    rcases le_or_gt D 0 with hD0 | hD0
    · have : (D : ℝ) ≤ 0 := by exact_mod_cast hD0
      nlinarith
    · have hq' : ((wn2 w : Int) : ℝ) * ((D : ℝ) * D) < (l : ℝ) * l := by exact_mod_cast hq
      have hs := Real.sq_sqrt (show (0 : ℝ) ≤ ((wn2 w : Int) : ℝ) by
        have := en2_nonneg (wv w); rwa [en2_wv] at this)
      have hD' : (0 : ℝ) < D := by exact_mod_cast hD0
      nlinarith [mul_nonneg hD'.le hw0]
  have hS0 := S_pos.ne'
  have hRl : R l * S = l := by unfold R; field_simp
  have hRD : R D * S = D := by unfold R; field_simp
  have key' : R D * √((wn2 w : Int) : ℝ) < R l := by
    have hS := S_pos
    by_contra c; push Not at c
    have := mul_le_mul_of_nonneg_right c hS.le
    nlinarith
  rw [split]
  have : dot (n - c) (wv w) ≥ -(R D * √((wn2 w : Int) : ℝ)) := by
    rw [← hw]
    have := neg_abs_le (dot (n - c) (wv w))
    have := mul_le_mul_of_nonneg_right hD (nrm_nonneg (wv w))
    linarith
  linarith

theorem cellOKc_sound {s : Bool} {T Ψ Φ : Iv} {t ψ φ : ℝ} (ht : T.Mem t) (hψ : Ψ.Mem ψ) (hφ : Φ.Mem φ) {w : W}
    (h : cellOKc s T Ψ Φ w = true) : ∀ k, 0 < dot (fnorm t ψ (φ + beta s ψ) k) (wv w) := by
  have hN := mem_cellN (mem_frameI s (mem_pt (midr T).1) (mem_pt (midr Ψ).1)) (mem_pt (midr Φ).1)
  rw [frameI_south'] at hN
  have hD : ∀ k, nrm (fnorm t ψ (φ + beta s ψ) k -
      fnorm (R (midr T).1) (R (midr Ψ).1) (R (midr Φ).1 + beta s (R (midr Ψ).1)) k) ≤ R (ballD s T Ψ Φ) :=
    fun k => (disp s _ _ _ _ _ _ k).trans (ballD_sound s ht hψ hφ)
  simp only [cellOKc, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  intro k; fin_cases k
  · exact okV_sound hN.1 (hD 0) h0
  · exact okV_sound hN.2.1 (hD 1) h1
  · exact okV_sound hN.2.2 (hD 2) h2

end
end N5Far
