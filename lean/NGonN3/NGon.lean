/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Regular spherical `n`-gons.

A regular spherical `n`-gon of circumradius `R` is given by a positively oriented orthonormal frame
`(a, b, c)` (a rotation). Its center is `c` and its vertices are
  `v_k = cos R · c + sin R · (cos θ_k · a + sin θ_k · b)`,   `θ_k = 2πk/n`,   `k ∈ ℤ`
(indices are taken in `ℤ`; `v_{k+n} = v_k`). The (unnormalized) inward edge normals are
`N_k = v_k × v_{k+1}`; the closed `n`-gon is the intersection of `S²` with the closed half-spaces
`⟨N_k, x⟩ ≥ 0`, and the open `n`-gon uses strict inequalities.

Main formulas (`φ_k = θ_k + π/n` is the direction of the midpoint of edge `k`):
* `N_k = 2 sin R sin(π/n) · G(-cos R cos φ_k, -cos R sin φ_k, sin R cos(π/n))` (`normal_eq`);
* `⟨N_i, N_j⟩ = λ² (cos² R cos(2π(j-i)/n) + sin² R cos²(π/n))` (`normal_dot_normal`);
* `⟨N_m, v_k⟩ = λ sin R cos R (cos(π/n) - cos((2(k-m)-1)π/n)) ≥ 0` (`normal_dot_vertex_nonneg`);
* `⟨N_m, c⟩ = λ sin R cos(π/n) > 0`.
-/
module

public import NGonN3.Trig
public meta import NGonN3.Trig

@[expose] public section

namespace NGonN3

noncomputable section

open Real

/-- The angle `θ_k = 2πk/n` of vertex `k`. -/
def theta (n : ℕ) (k : ℤ) : ℝ := 2 * π * k / n

/-- The angle `φ_k = θ_k + π/n` of the midpoint of edge `k` (from `v_k` to `v_{k+1}`). -/
def phi (n : ℕ) (k : ℤ) : ℝ := theta n k + π / n

/-- `cos(π/n)`. -/
def cn (n : ℕ) : ℝ := cos (π / n)

/-- `sin(π/n)`. -/
def sn (n : ℕ) : ℝ := sin (π / n)

/-- The vertex `k` of the standard regular `n`-gon (center the north pole `e_z`). -/
def stdVertex (n : ℕ) (R : ℝ) (k : ℤ) : Vec3 :=
  ![sin R * cos (theta n k), sin R * sin (theta n k), cos R]

/-- The direction of the inward normal of edge `k` of the standard `n`-gon. -/
def nvec (n : ℕ) (R : ℝ) (k : ℤ) : Vec3 :=
  ![-(cos R * cos (phi n k)), -(cos R * sin (phi n k)), sin R * cn n]

/-- The scale `λ = 2 sin R sin(π/n)` of the raw normals: `N_k = λ · nvec k`. -/
def lam (n : ℕ) (R : ℝ) : ℝ := 2 * sin R * sn n

/-- The north pole. -/
def ez : Vec3 := ![0, 0, 1]

lemma theta_succ (n : ℕ) (k : ℤ) : theta n (k + 1) = phi n k + π / n := by
  simp only [theta, phi]; push_cast; ring

lemma theta_eq_phi (n : ℕ) (k : ℤ) : theta n k = phi n k - π / n := by
  unfold phi; ring

lemma theta_add (n : ℕ) (k s : ℤ) : theta n (k + s) = theta n k + theta n s := by
  unfold theta; push_cast; ring

lemma theta_add_mul (n : ℕ) (hn : n ≠ 0) (k q : ℤ) :
    theta n (k + n * q) = theta n k + q * (2 * π) := by
  unfold theta; push_cast; field_simp

/-- The raw normals of the standard `n`-gon: `v_k × v_{k+1} = λ · nvec k`. -/
lemma std_cross (n : ℕ) (R : ℝ) (k : ℤ) :
    cross (stdVertex n R k) (stdVertex n R (k + 1)) = lam n R • nvec n R k := by
  have hφ := sin_sq_add_cos_sq (phi n k)
  funext i
  induction i using fin3_cases' <;>
    simp only [cross, stdVertex, nvec, lam, sn, cn, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul] <;>
    rw [theta_succ, theta_eq_phi] <;> simp only [cos_add, sin_add, cos_sub, sin_sub]
  · ring
  · ring
  · linear_combination (2 * sin R ^ 2 * sin (π / n) * cos (π / n)) * hφ

lemma stdVertex_dot (n : ℕ) (R : ℝ) (i j : ℤ) :
    dot (stdVertex n R i) (stdVertex n R j) =
      cos R ^ 2 + sin R ^ 2 * cos (theta n j - theta n i) := by
  simp only [dot, stdVertex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, cos_sub]
  ring

lemma stdVertex_unit (n : ℕ) (R : ℝ) (k : ℤ) : dot (stdVertex n R k) (stdVertex n R k) = 1 := by
  rw [stdVertex_dot, sub_self, cos_zero]; linarith [sin_sq_add_cos_sq R]

lemma ez_dot_stdVertex (n : ℕ) (R : ℝ) (k : ℤ) : dot ez (stdVertex n R k) = cos R := by
  simp [dot, ez, stdVertex]

/-- Inner products of normal directions: `cos² R cos(2π(j-i)/n) + sin² R cos²(π/n)`. -/
lemma nvec_dot (n : ℕ) (R : ℝ) (i j : ℤ) :
    dot (nvec n R i) (nvec n R j) =
      cos R ^ 2 * cos (2 * π * ((j - i : ℤ) : ℝ) / n) + sin R ^ 2 * cn n ^ 2 := by
  have e : 2 * π * ((j - i : ℤ) : ℝ) / n = phi n j - phi n i := by
    unfold phi theta; push_cast; ring
  rw [e, cos_sub]
  simp only [dot, nvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

lemma nvec_dot_stdVertex (n : ℕ) (R : ℝ) (m k : ℤ) :
    dot (nvec n R m) (stdVertex n R k) =
      sin R * cos R * (cn n - cos (((2 * (k - m) - 1 : ℤ) : ℝ) * π / n)) := by
  have e : ((2 * (k - m) - 1 : ℤ) : ℝ) * π / n = theta n k - phi n m := by
    unfold phi theta; push_cast; ring
  rw [e, cos_sub]
  simp only [dot, nvec, stdVertex, cn, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

lemma nvec_dot_ez (n : ℕ) (R : ℝ) (m : ℤ) : dot (nvec n R m) ez = sin R * cn n := by
  simp [dot, nvec, ez]

/-! ### Positivity facts -/

lemma cn_pos {n : ℕ} (hn : 3 ≤ n) : 0 < cn n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  apply cos_pos_of_mem_Ioo
  constructor
  · have : 0 < π / n := by positivity
    linarith [pi_pos]
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pi_pos]

lemma sn_pos {n : ℕ} (hn : 3 ≤ n) : 0 < sn n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [pi_pos]

lemma cn_sq_add_sn_sq (n : ℕ) : cn n ^ 2 + sn n ^ 2 = 1 := by
  unfold cn sn; linarith [sin_sq_add_cos_sq (π / n)]

lemma cn_lt_one {n : ℕ} (hn : 3 ≤ n) : cn n < 1 := by
  have h := sn_pos hn
  have h2 := cn_sq_add_sn_sq n
  have h3 := cn_pos hn
  nlinarith

/-- `cos(π/n) ≥ 1/2` for `n ≥ 3`. -/
lemma half_le_cn {n : ℕ} (hn : 3 ≤ n) : 1 / 2 ≤ cn n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold cn
  rw [← cos_pi_div_three]
  apply cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [pi_pos]

lemma trig_pos {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2) : 0 < sin R ∧ 0 < cos R :=
  ⟨sin_pos_of_pos_of_lt_pi hR0 (by linarith [pi_pos]), cos_pos_of_mem_Ioo ⟨by linarith, hR1⟩⟩

lemma lam_pos {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2) : 0 < lam n R := by
  unfold lam; have := sn_pos hn; have := (trig_pos hR0 hR1).1; positivity

/-! ### Regular `n`-gons -/

/-- A regular spherical `n`-gon of circumradius `R`, given by its frame `(a, b, c)`. -/
structure RegularNGon (n : ℕ) (R : ℝ) where
  frame : Frame

namespace RegularNGon

variable {n : ℕ} {R : ℝ} (P : RegularNGon n R)

/-- The center `c`. -/
def center : Vec3 := P.frame.c

/-- The vertex `v_k = cos R · c + sin R · (cos θ_k · a + sin θ_k · b)`. -/
def vertex (k : ℤ) : Vec3 := P.frame.act (stdVertex n R k)

/-- The raw inward normal `N_k = v_k × v_{k+1}` of edge `k`. -/
def normal (k : ℤ) : Vec3 := cross (P.vertex k) (P.vertex (k + 1))

/-- The closed spherical `n`-gon. -/
def closedRegion : Set Vec3 := {x | x ∈ UnitSphere ∧ ∀ k, 0 ≤ dot (P.normal k) x}

/-- The open spherical `n`-gon (its interior on `S²`). -/
def openInterior : Set Vec3 := {x | x ∈ UnitSphere ∧ ∀ k, 0 < dot (P.normal k) x}

/-- The dual cone `P* = {u : ⟨u, v_k⟩ ≥ 0 for all k}`. -/
def dualCone : Set Vec3 := {u | ∀ k, 0 ≤ dot u (P.vertex k)}

lemma center_eq_act : P.center = P.frame.act ez := by
  funext i; simp [center, Frame.act, comb, ez]

lemma normal_eq (k : ℤ) : P.normal k = lam n R • P.frame.act (nvec n R k) := by
  unfold normal vertex
  rw [← Frame.act_cross, std_cross, Frame.act_smul]

lemma vertex_unit (k : ℤ) : dot (P.vertex k) (P.vertex k) = 1 := by
  unfold vertex; rw [Frame.act_dot, stdVertex_unit]

lemma center_unit : dot P.center P.center = 1 := P.frame.cc

lemma center_dot_vertex (k : ℤ) : dot P.center (P.vertex k) = cos R := by
  rw [center_eq_act]; unfold vertex; rw [Frame.act_dot, ez_dot_stdVertex]

/-- Gram matrix of the raw normals. -/
lemma normal_dot_normal (i j : ℤ) :
    dot (P.normal i) (P.normal j) =
      lam n R ^ 2 * (cos R ^ 2 * cos (2 * π * ((j - i : ℤ) : ℝ) / n) + sin R ^ 2 * cn n ^ 2) := by
  rw [normal_eq, normal_eq, dot_smul_left, dot_smul_right, Frame.act_dot, nvec_dot]; ring

lemma normal_dot_vertex (m k : ℤ) :
    dot (P.normal m) (P.vertex k) =
      lam n R * (sin R * cos R * (cn n - cos (((2 * (k - m) - 1 : ℤ) : ℝ) * π / n))) := by
  rw [normal_eq, dot_smul_left]; unfold vertex; rw [Frame.act_dot, nvec_dot_stdVertex]

lemma normal_dot_center (m : ℤ) : dot (P.normal m) P.center = lam n R * (sin R * cn n) := by
  rw [normal_eq, dot_smul_left, center_eq_act, Frame.act_dot, nvec_dot_ez]

/-- Convexity: every vertex lies in every closed half-space `⟨N_m, x⟩ ≥ 0`. -/
lemma normal_dot_vertex_nonneg (hn : 3 ≤ n) (hR0 : 0 < R) (hR1 : R < π / 2) (m k : ℤ) :
    0 ≤ dot (P.normal m) (P.vertex k) := by
  rw [normal_dot_vertex]
  obtain ⟨hs, hc⟩ := trig_pos hR0 hR1
  have hl := lam_pos hn hR0 hR1
  have hodd : Odd (2 * (k - m) - 1) := ⟨k - m - 1, by ring⟩
  have := cos_odd_le n (by omega) _ hodd
  have : 0 ≤ cn n - cos (((2 * (k - m) - 1 : ℤ) : ℝ) * π / n) := by unfold cn; linarith
  positivity

lemma normal_dot_center_pos (hn : 3 ≤ n) (hR0 : 0 < R) (hR1 : R < π / 2) (m : ℤ) :
    0 < dot (P.normal m) P.center := by
  rw [normal_dot_center]
  have := lam_pos hn hR0 hR1; have := (trig_pos hR0 hR1).1; have := cn_pos hn
  positivity

/-- Periodicity of the labels. -/
lemma vertex_add_mul (hn : n ≠ 0) (k q : ℤ) : P.vertex (k + n * q) = P.vertex k := by
  unfold vertex stdVertex
  rw [theta_add_mul n hn, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma normal_add_mul (hn : n ≠ 0) (k q : ℤ) : P.normal (k + n * q) = P.normal k := by
  unfold normal
  rw [vertex_add_mul P hn, show k + n * q + 1 = k + 1 + n * q by ring, vertex_add_mul P hn]

/-! ### Rotations and relabelings -/

/-- The image of an `n`-gon under the rotation `G`. -/
def rotate (G : Frame) : RegularNGon n R := ⟨G.comp P.frame⟩

lemma vertex_rotate (G : Frame) (k : ℤ) : (P.rotate G).vertex k = G.act (P.vertex k) := by
  unfold vertex rotate; rw [Frame.act_comp]

lemma normal_rotate (G : Frame) (k : ℤ) : (P.rotate G).normal k = G.act (P.normal k) := by
  unfold normal; rw [vertex_rotate, vertex_rotate, Frame.act_cross]

lemma center_rotate (G : Frame) : (P.rotate G).center = G.act P.center := rfl

/-- The same `n`-gon with its vertex labels shifted by `s`: `v_k ↦ v_{k+s}`. -/
def shift (s : ℤ) : RegularNGon n R := ⟨P.frame.comp (rotZ (theta n s))⟩

lemma rotZ_act_stdVertex (k s : ℤ) :
    (rotZ (theta n s)).act (stdVertex n R k) = stdVertex n R (k + s) := by
  funext i
  induction i using fin3_cases' <;>
    simp only [Frame.act, comb, rotZ, stdVertex, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, theta_add, cos_add, sin_add] <;>
    ring

lemma vertex_shift (s k : ℤ) : (P.shift s).vertex k = P.vertex (k + s) := by
  unfold vertex shift; rw [Frame.act_comp, rotZ_act_stdVertex]

lemma normal_shift (s k : ℤ) : (P.shift s).normal k = P.normal (k + s) := by
  unfold normal; rw [vertex_shift, vertex_shift, show k + 1 + s = k + s + 1 by ring]

lemma center_shift (s : ℤ) : (P.shift s).center = P.center := by
  rw [center_eq_act, center_eq_act]; unfold shift; rw [Frame.act_comp]
  funext i; induction i using fin3_cases' <;> simp [Frame.act, comb, rotZ, ez]

end RegularNGon

/-- The standard `n`-gon (center the north pole). -/
def stdNGon (n : ℕ) (R : ℝ) : RegularNGon n R := ⟨frameId⟩

lemma stdNGon_normal (n : ℕ) (R : ℝ) (k : ℤ) : (stdNGon n R).normal k = lam n R • nvec n R k := by
  rw [RegularNGon.normal_eq]; unfold stdNGon; rw [act_frameId]

lemma stdNGon_center (n : ℕ) (R : ℝ) : (stdNGon n R).center = ez := by
  funext i; induction i using fin3_cases' <;> simp [RegularNGon.center, stdNGon, frameId, ez]

/-- Two `n`-gons have disjoint interiors. -/
def DisjointInteriors {n : ℕ} {R : ℝ} (P Q : RegularNGon n R) : Prop :=
  Disjoint P.openInterior Q.openInterior

/-- A packing of three congruent regular spherical `n`-gons of circumradius `R`: their open
interiors are pairwise disjoint. -/
structure ThreeNGonPacking (n : ℕ) (R : ℝ) where
  poly : Fin 3 → RegularNGon n R
  disjoint : ∀ i j, i ≠ j → DisjointInteriors (poly i) (poly j)

end

end NGonN3
