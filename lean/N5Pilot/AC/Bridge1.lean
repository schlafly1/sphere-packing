/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.VXPose
/-! Far -> Euler bridge, part 1: rotations as structures, angle from a unit vector, ZYX Euler decomposition. -/
namespace N5Pilot.AC
open N5Pilot N5Pilot.Geom
noncomputable section

macro "rot_tac" : tactic => `(tactic| (
  first
  | ring
  | linear_combination (exp := 1) 0
  | (have h := Real.sin_sq_add_cos_sq ‹ℝ›; first
      | ring
      | linear_combination h
      | linear_combination (-1 : ℝ) * h)))

/-! ### the three coordinate rotations -/
section
variable (t s c : ℝ) (u v : V3 ℝ)

lemma Rz_dot : Geom.dot (Rz t u) (Rz t v) = Geom.dot u v := by
  have h := Real.sin_sq_add_cos_sq t
  simp only [Rz, Geom.dot]; linear_combination (u.x * v.x + u.y * v.y) * h
lemma Ry_dot : Geom.dot (Ry t u) (Ry t v) = Geom.dot u v := by
  have h := Real.sin_sq_add_cos_sq t
  simp only [Ry, Geom.dot]; linear_combination (u.x * v.x + u.z * v.z) * h
lemma Rx_dot : Geom.dot (Rx t u) (Rx t v) = Geom.dot u v := by
  have h := Real.sin_sq_add_cos_sq t
  simp only [Rx, Geom.dot]; linear_combination (u.y * v.y + u.z * v.z) * h

lemma Rz_inv : Rz (-t) (Rz t v) = v := by
  have h := Real.sin_sq_add_cos_sq t
  rcases v with ⟨x, y, z⟩
  simp only [Rz, Real.cos_neg, Real.sin_neg, V3.mk.injEq]
  exact ⟨by linear_combination x * h, by linear_combination y * h, trivial⟩
lemma Ry_inv : Ry (-t) (Ry t v) = v := by
  have h := Real.sin_sq_add_cos_sq t
  rcases v with ⟨x, y, z⟩
  simp only [Ry, Real.cos_neg, Real.sin_neg, V3.mk.injEq]
  exact ⟨by linear_combination x * h, trivial, by linear_combination z * h⟩
lemma Rx_inv : Rx (-t) (Rx t v) = v := by
  have h := Real.sin_sq_add_cos_sq t
  rcases v with ⟨x, y, z⟩
  simp only [Rx, Real.cos_neg, Real.sin_neg, V3.mk.injEq]
  exact ⟨trivial, by linear_combination y * h, by linear_combination z * h⟩
lemma Rz_inv' : Rz t (Rz (-t) v) = v := by simpa using Rz_inv (-t) v
lemma Ry_inv' : Ry t (Ry (-t) v) = v := by simpa using Ry_inv (-t) v
lemma Rx_inv' : Rx t (Rx (-t) v) = v := by simpa using Rx_inv (-t) v

lemma Rz_add_ang : Rz (s + t) v = Rz s (Rz t v) := by
  simp only [Rz, Real.cos_add, Real.sin_add, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | ring
lemma Rx_add_ang : Rx (s + t) v = Rx s (Rx t v) := by
  simp only [Rx, Real.cos_add, Real.sin_add, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | ring

lemma Rz_vadd : Rz t (Geom.vadd u v) = Geom.vadd (Rz t u) (Rz t v) := by
  simp only [Rz, Geom.vadd, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | ring
lemma Ry_vadd : Ry t (Geom.vadd u v) = Geom.vadd (Ry t u) (Ry t v) := by
  simp only [Ry, Geom.vadd, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | ring
lemma Rx_vadd : Rx t (Geom.vadd u v) = Geom.vadd (Rx t u) (Rx t v) := by
  simp only [Rx, Geom.vadd, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | ring
end

/-! ### rotations as a structure -/
structure RotV where
  app : V3 ℝ → V3 ℝ
  add : ∀ u v, app (Geom.vadd u v) = Geom.vadd (app u) (app v)
  smul' : ∀ (c : ℝ) v, app (smul c v) = smul c (app v)
  dot' : ∀ u v, Geom.dot (app u) (app v) = Geom.dot u v
  cross' : ∀ u v, Geom.cross (app u) (app v) = app (Geom.cross u v)

def RotV.rz (t : ℝ) : RotV := ⟨Rz t, Rz_vadd t, fun c v => Rz_smul t c v, Rz_dot t, fun u v => (Rz_cross t u v).symm⟩
def RotV.ry (t : ℝ) : RotV := ⟨Ry t, Ry_vadd t, fun c v => Ry_smul t c v, Ry_dot t, fun u v => (Ry_cross t u v).symm⟩
def RotV.rx (t : ℝ) : RotV := ⟨Rx t, Rx_vadd t, fun c v => Rx_smul t c v, Rx_dot t, fun u v => (Rx_cross t u v).symm⟩
def RotV.comp (A B : RotV) : RotV :=
  ⟨fun v => A.app (B.app v), fun u v => by rw [B.add, A.add], fun c v => by rw [B.smul', A.smul'],
   fun u v => by rw [A.dot', B.dot'], fun u v => by rw [A.cross', B.cross']⟩

def ex : V3 ℝ := ⟨1, 0, 0⟩
def ey : V3 ℝ := ⟨0, 1, 0⟩
def ez : V3 ℝ := ⟨0, 0, 1⟩

lemma decompV (v : V3 ℝ) : v = Geom.vadd (Geom.vadd (smul v.x ex) (smul v.y ey)) (smul v.z ez) := by
  rcases v with ⟨x, y, z⟩; simp [Geom.vadd, smul, ex, ey, ez]

lemma RotV.lin (M : RotV) (v : V3 ℝ) :
    M.app v = Geom.vadd (Geom.vadd (smul v.x (M.app ex)) (smul v.y (M.app ey))) (smul v.z (M.app ez)) := by
  conv_lhs => rw [decompV v]
  rw [M.add, M.add, M.smul', M.smul', M.smul']

/-! ### an angle from a point of the unit circle, in [-π, π] -/
lemma angle_of (g0 g1 : ℝ) (h : g0 ^ 2 + g1 ^ 2 = 1) :
    ∃ b, -Real.pi ≤ b ∧ b ≤ Real.pi ∧ Real.cos b = g0 ∧ Real.sin b = g1 := by
  have h0 : -1 ≤ g0 ∧ g0 ≤ 1 := by constructor <;> nlinarith [sq_nonneg g1]
  have hs : Real.sin (Real.arccos g0) = |g1| := by
    rw [Real.sin_arccos, show 1 - g0 ^ 2 = g1 ^ 2 by linarith]; exact Real.sqrt_sq_eq_abs g1
  rcases le_or_gt 0 g1 with hg | hg
  · refine ⟨Real.arccos g0, by linarith [Real.arccos_nonneg g0, Real.pi_pos], Real.arccos_le_pi _,
      Real.cos_arccos h0.1 h0.2, by rw [hs, abs_of_nonneg hg]⟩
  · refine ⟨-Real.arccos g0, by linarith [Real.arccos_le_pi g0], by linarith [Real.arccos_nonneg g0, Real.pi_pos],
      by rw [Real.cos_neg, Real.cos_arccos h0.1 h0.2], by rw [Real.sin_neg, hs, abs_of_neg hg]; ring⟩

lemma abs_le_half_pi_of_cos {a : ℝ} (ha : -Real.pi ≤ a ∧ a ≤ Real.pi) (hc : 0 ≤ Real.cos a) :
    |a| ≤ Real.pi / 2 := by
  by_contra hlt; push_neg at hlt
  have h1 : |a| ≤ Real.pi := abs_le.mpr ⟨ha.1, ha.2⟩
  have := Real.cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith [Real.pi_pos])
  rw [Real.cos_abs] at this; linarith

/-! ### ZYX Euler decomposition -/
theorem zyx (M : RotV) : ∃ a b c : ℝ, (-Real.pi ≤ a ∧ a ≤ Real.pi) ∧ (-(Real.pi / 2) ≤ b ∧ b ≤ Real.pi / 2) ∧
    (-Real.pi ≤ c ∧ c ≤ Real.pi) ∧ Real.cos a * Real.cos b = (M.app ex).x ∧ 0 ≤ Real.cos b ∧
    ∀ v, M.app v = Rz a (Ry b (Rx c v)) := by
  set f := M.app ex with hf
  have f1 : f.x ^ 2 + f.y ^ 2 + f.z ^ 2 = 1 := by
    have := M.dot' ex ex; rw [← hf] at this; simp only [Geom.dot, ex] at this; nlinarith
  have hz : -1 ≤ -f.z ∧ -f.z ≤ 1 := by constructor <;> nlinarith [sq_nonneg f.x, sq_nonneg f.y]
  set b := Real.arcsin (-f.z) with hb
  have sb : Real.sin b = -f.z := Real.sin_arcsin hz.1 hz.2
  have cb0 : 0 ≤ Real.cos b := Real.cos_arcsin_nonneg _
  have cb2 : Real.cos b ^ 2 = f.x ^ 2 + f.y ^ 2 := by
    have := Real.sin_sq_add_cos_sq b; rw [sb] at this; nlinarith
  -- the angle a
  obtain ⟨a, ha, hfa⟩ : ∃ a, (-Real.pi ≤ a ∧ a ≤ Real.pi) ∧
      Real.cos a * Real.cos b = f.x ∧ Real.sin a * Real.cos b = f.y := by
    rcases lt_or_eq_of_le cb0 with hpos | hzero
    · obtain ⟨a, a1, a2, ca, sa⟩ := angle_of (f.x / Real.cos b) (f.y / Real.cos b) (by
        rw [div_pow, div_pow, ← add_div, ← cb2]; field_simp)
      exact ⟨a, ⟨a1, a2⟩, by rw [ca]; field_simp, by rw [sa]; field_simp⟩
    · have hx : f.x = 0 := by nlinarith [sq_nonneg f.x, sq_nonneg f.y]
      have hy : f.y = 0 := by nlinarith [sq_nonneg f.x, sq_nonneg f.y]
      exact ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by rw [← hzero, hx]; ring,
        by rw [← hzero, hy]; ring⟩
  obtain ⟨hca, hsa⟩ := hfa
  -- N0 = Ry(-b) Rz(-a) M fixes ex
  let N0 : RotV := (RotV.ry (-b)).comp ((RotV.rz (-a)).comp M)
  have hN0 : ∀ v, N0.app v = Ry (-b) (Rz (-a) (M.app v)) := fun v => rfl
  have hNx : N0.app ex = ex := by
    rw [hN0, ← hf]
    have h1 := Real.sin_sq_add_cos_sq a; have h2 := Real.sin_sq_add_cos_sq b
    rcases f with ⟨x, y, z⟩
    simp only at hca hsa sb
    simp only [Rz, Ry, ex, Real.cos_neg, Real.sin_neg, V3.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hca, ← hsa, show z = -Real.sin b by linarith]
      linear_combination Real.cos b ^ 2 * h1 + h2
    · rw [← hca, ← hsa]; ring
    · rw [← hca, ← hsa, show z = -Real.sin b by linarith]
      linear_combination Real.sin b * Real.cos b * h1
  set g := N0.app ey with hg
  have gx : g.x = 0 := by
    have := N0.dot' ex ey; rw [hNx, ← hg] at this; simpa [Geom.dot, ex, ey] using this
  have g1 : g.y ^ 2 + g.z ^ 2 = 1 := by
    have := N0.dot' ey ey; rw [← hg] at this; simp only [Geom.dot, ey, gx] at this; nlinarith
  obtain ⟨c, hc1, hc2, cc, sc⟩ := angle_of g.y g.z g1
  have hNz : N0.app ez = Geom.cross ex g := by
    rw [show ez = Geom.cross ex ey by simp [Geom.cross, ex, ey, ez], ← N0.cross', hNx]
  have hNv : ∀ v, N0.app v = Rx c v := by
    intro v
    rw [N0.lin, hNx, ← hg, hNz]
    rcases v with ⟨x, y, z⟩; rcases g with ⟨gx', gy, gz⟩
    simp only at gx cc sc
    simp only [Geom.vadd, smul, Rx, Geom.cross, ex, V3.mk.injEq, gx, cc, sc]
    refine ⟨by ring, by ring, by ring⟩
  refine ⟨a, b, c, ha, ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩, ⟨hc1, hc2⟩, hca, cb0,
    fun v => ?_⟩
  have := hNv v
  rw [hN0] at this
  rw [← this, Ry_inv', Rz_inv']

#print axioms zyx
end
end N5Pilot.AC
