/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  hRed box replay: full ε-cell pose lemma for the relative pose B = Ry(d)·Rz(σ)·T₀ (and A = Rz(β)·T₀),
  including rounding of the rational mid-pose data. This is exactly the cell radius
  ε = hd/2 + sinR·w (+ rounding) used by the former atom exporter `n5_export_atoms.py`.
-/
module

public import SphereTriangles.PoseCell
public meta import SphereTriangles.PoseCell
public import SphereTriangles.OverlapCert
public meta import SphereTriangles.OverlapCert


@[expose] public section

namespace SphereTriangles
open OverlapCert

/-- Squared triangle inequality. -/
lemma dist_add_sq {a b : Vec3} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : dot a a ≤ s ^ 2) (hb : dot b b ≤ t ^ 2) :
    dot (fun i => a i + b i) (fun i => a i + b i) ≤ (s + t) ^ 2 := by
  have hab := abs_dot_le hs ht ha hb
  have e : dot (fun i => a i + b i) (fun i => a i + b i) = dot a a + 2 * dot a b + dot b b := by
    simp only [dot]; ring
  rw [e]; nlinarith [(abs_le.1 hab).2]

/-- Moving the y-rotation angle by `a - b` moves `x` by squared distance ≤ `(a-b)²·(x₀²+x₂²)`. -/
theorem rotY_dist_sq (a b : ℝ) (x : Vec3) :
    dot (fun i => (rotY a).app x i - (rotY b).app x i) (fun i => (rotY a).app x i - (rotY b).app x i)
      ≤ (a - b) ^ 2 * (x 0 ^ 2 + x 2 ^ 2) := by
  have key : dot (fun i => (rotY a).app x i - (rotY b).app x i)
      (fun i => (rotY a).app x i - (rotY b).app x i)
      = 2 * (1 - Real.cos (a - b)) * (x 0 ^ 2 + x 2 ^ 2) := by
    simp only [dot, rotY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Real.cos_sub]
    linear_combination (x 0 ^ 2 + x 2 ^ 2) * (Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b)
  rw [key]
  have hc : 1 - (a - b) ^ 2 / 2 ≤ Real.cos (a - b) := Real.one_sub_sq_div_two_le_cos
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]

/-- `rotY d` is an isometry on differences (it is linear). -/
lemma rotY_sub_dot (d : ℝ) (u v : Vec3) :
    dot (fun i => (rotY d).app u i - (rotY d).app v i) (fun i => (rotY d).app u i - (rotY d).app v i)
      = dot (fun i => u i - v i) (fun i => u i - v i) := by
  simp only [dot, rotY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination ((u 0 - v 0) ^ 2 + (u 2 - v 2) ^ 2) * Real.sin_sq_add_cos_sq d

lemma rotZ_dist_sq' (a b : ℝ) (x : Vec3) :
    dot (fun i => (rotZ a).app x i - (rotZ b).app x i) (fun i => (rotZ a).app x i - (rotZ b).app x i)
      ≤ (a - b) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := rotZ_dist_sq a b x

/-- **Pose-cell lemma for B.** Let `x` be a unit vertex of T₀ with `x₀²+x₁² ≤ S²` (S = sin R),
    `|d - d₀| ≤ hd`, `|σ - σ₀| ≤ w`, and let `q` be rational data within `ρ` of the mid-pose vertex
    `Ry(d₀)Rz(σ₀)x`. Then the actual vertex `Ry(d)Rz(σ)x` is within `hd + S·w + ρ` of `q`. -/
theorem poseB_vertex {x q : Vec3} {d d₀ σ σ₀ hd w S ρ : ℝ}
    (hx : dot x x = 1) (hS : 0 ≤ S) (hxS : x 0 ^ 2 + x 1 ^ 2 ≤ S ^ 2)
    (hhd : 0 ≤ hd) (hw : 0 ≤ w) (hρ : 0 ≤ ρ)
    (hdd : |d - d₀| ≤ hd) (hss : |σ - σ₀| ≤ w)
    (hq : dot (fun i => (rotY d₀).app ((rotZ σ₀).app x) i - q i)
              (fun i => (rotY d₀).app ((rotZ σ₀).app x) i - q i) ≤ ρ ^ 2) :
    dot (fun i => (rotY d).app ((rotZ σ).app x) i - q i)
        (fun i => (rotY d).app ((rotZ σ).app x) i - q i) ≤ (hd + S * w + ρ) ^ 2 := by
  set y := (rotZ σ).app x
  set y₀ := (rotZ σ₀).app x
  -- step 1: change d (y is a unit vector, so its (0,2)-mass ≤ 1)
  have hy : dot y y = 1 := by rw [(rotZ σ).dot_app]; exact hx
  have h1 : dot (fun i => (rotY d).app y i - (rotY d₀).app y i)
      (fun i => (rotY d).app y i - (rotY d₀).app y i) ≤ hd ^ 2 := by
    refine (rotY_dist_sq d d₀ y).trans ?_
    have hm : y 0 ^ 2 + y 2 ^ 2 ≤ 1 := by
      have : dot y y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by simp only [dot]; ring
      nlinarith [sq_nonneg (y 1)]
    have hd2 : (d - d₀) ^ 2 ≤ hd ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdd 2
    nlinarith [sq_nonneg (d - d₀), sq_nonneg (y 0), sq_nonneg (y 2)]
  -- step 2: change σ under the fixed rotation Ry(d₀)
  have h2 : dot (fun i => (rotY d₀).app y i - (rotY d₀).app y₀ i)
      (fun i => (rotY d₀).app y i - (rotY d₀).app y₀ i) ≤ (S * w) ^ 2 := by
    rw [rotY_sub_dot]
    refine (rotZ_dist_sq' σ σ₀ x).trans ?_
    have hs2 : (σ - σ₀) ^ 2 ≤ w ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hss 2
    calc (σ - σ₀) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) ≤ w ^ 2 * S ^ 2 :=
          mul_le_mul hs2 hxS (by positivity) (sq_nonneg w)
      _ = (S * w) ^ 2 := by ring
  have h12 := dist_add_sq hhd (by positivity) h1 h2
  have h123 := dist_add_sq (by positivity) hρ h12 hq
  convert h123 using 2 <;> funext i <;> ring

/-- **Pose-cell lemma for A = Rz(β)T₀** (no distance coordinate). -/
theorem poseA_vertex {x q : Vec3} {β β₀ w S ρ : ℝ}
    (hS : 0 ≤ S) (hxS : x 0 ^ 2 + x 1 ^ 2 ≤ S ^ 2) (hw : 0 ≤ w) (hρ : 0 ≤ ρ)
    (hbb : |β - β₀| ≤ w)
    (hq : dot (fun i => (rotZ β₀).app x i - q i) (fun i => (rotZ β₀).app x i - q i) ≤ ρ ^ 2) :
    dot (fun i => (rotZ β).app x i - q i) (fun i => (rotZ β).app x i - q i) ≤ (S * w + ρ) ^ 2 := by
  have h1 : dot (fun i => (rotZ β).app x i - (rotZ β₀).app x i)
      (fun i => (rotZ β).app x i - (rotZ β₀).app x i) ≤ (S * w) ^ 2 := by
    refine (rotZ_dist_sq' β β₀ x).trans ?_
    have hs2 : (β - β₀) ^ 2 ≤ w ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbb 2
    calc (β - β₀) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) ≤ w ^ 2 * S ^ 2 :=
          mul_le_mul hs2 hxS (by positivity) (sq_nonneg w)
      _ = (S * w) ^ 2 := by ring
  have h := dist_add_sq (by positivity) hρ h1 hq
  convert h using 2 <;> funext i <;> ring

end SphereTriangles
