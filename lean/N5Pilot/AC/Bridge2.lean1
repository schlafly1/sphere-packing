/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.Bridge1
/-! Far -> Euler bridge, part 2: an equilateral triangle (edge cosine -1/8, positively oriented) centred on the
x-axis (resp. the -z axis) is a rotation about that axis of the E (resp. S) reference triangle; the 120° symmetries. -/
namespace N5Pilot.AC
open N5Pilot N5Pilot.Geom
noncomputable section

lemma s3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
lemma cos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
lemma sin_2pi3 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- the E reference triangle is invariant under Rx(120°) (vertex p ↦ p+1) -/
lemma Rx120_vtx2 : Rx (2 * Real.pi / 3) (vtx 2 0) = vtx 2 1 ∧ Rx (2 * Real.pi / 3) (vtx 2 1) = vtx 2 2 ∧
    Rx (2 * Real.pi / 3) (vtx 2 2) = vtx 2 0 := by
  have h := s3sq
  simp only [Rx, vtx, cos_2pi3, sin_2pi3, V3.mk.injEq]
  refine ⟨⟨trivial, ?_, ?_⟩, ⟨trivial, ?_, ?_⟩, ⟨trivial, ?_, ?_⟩⟩ <;> linarith [h]
/-- the S reference triangle is invariant under Rz(120°) (vertex p ↦ p+2) -/
lemma Rz120_vtx1 : Rz (2 * Real.pi / 3) (vtx 1 0) = vtx 1 2 ∧ Rz (2 * Real.pi / 3) (vtx 1 1) = vtx 1 0 ∧
    Rz (2 * Real.pi / 3) (vtx 1 2) = vtx 1 1 := by
  have h := s3sq
  simp only [Rz, vtx, cos_2pi3, sin_2pi3, V3.mk.injEq]
  refine ⟨⟨?_, ?_, trivial⟩, ⟨?_, ?_, trivial⟩, ⟨?_, ?_, trivial⟩⟩ <;> linarith [h]

/-- **E planar lemma.** -/
theorem planarE (v0 v1 v2 : V3 ℝ) (h00 : Geom.dot v0 v0 = 1) (h11 : Geom.dot v1 v1 = 1) (h22 : Geom.dot v2 v2 = 1)
    (h01 : Geom.dot v0 v1 = -1 / 8) (h12 : Geom.dot v1 v2 = -1 / 8) (h20 : Geom.dot v2 v0 = -1 / 8)
    (hdet : 0 < Geom.dot (Geom.cross v0 v1) v2)
    (hsx : v0.x + v1.x + v2.x = 3 / 2) (hsy : v0.y + v1.y + v2.y = 0) (hsz : v0.z + v1.z + v2.z = 0) :
    ∃ θ, (-Real.pi ≤ θ ∧ θ ≤ Real.pi) ∧
      v0 = Rx θ (vtx 2 0) ∧ v1 = Rx θ (vtx 2 1) ∧ v2 = Rx θ (vtx 2 2) := by
  set s := Real.sqrt 3 with hs
  have hs3 : s ^ 2 = 3 := s3sq
  have hsp : 0 < s := s3pos
  rcases v0 with ⟨x0, y0, z0⟩; rcases v1 with ⟨x1, y1, z1⟩; rcases v2 with ⟨x2, y2, z2⟩
  simp only [Geom.dot, Geom.cross] at *
  have hx0 : x0 = 1 / 2 := by linear_combination (2 / 3 : ℝ) * (h00 + h01 + h20 - x0 * hsx - y0 * hsy - z0 * hsz)
  have hx1 : x1 = 1 / 2 := by linear_combination (2 / 3 : ℝ) * (h11 + h01 + h12 - x1 * hsx - y1 * hsy - z1 * hsz)
  have hx2 : x2 = 1 / 2 := by linear_combination (2 / 3 : ℝ) * (h22 + h12 + h20 - x2 * hsx - y2 * hsy - z2 * hsz)
  have hy2 : y2 = -y0 - y1 := by linarith
  have hz2 : z2 = -z0 - z1 := by linarith
  subst hx0 hx1 hx2 hy2 hz2
  have r0 : y0 ^ 2 + z0 ^ 2 = 3 / 4 := by linarith
  have r1 : y1 ^ 2 + z1 ^ 2 = 3 / 4 := by linarith
  have q01 : y0 * y1 + z0 * z1 = -3 / 8 := by linarith
  have hD : 0 < y0 * z1 - z0 * y1 := by nlinarith
  have hD2 : (y0 * z1 - z0 * y1) ^ 2 = 27 / 64 := by
    have : (y0 * y1 + z0 * z1) ^ 2 + (y0 * z1 - z0 * y1) ^ 2 = (y0 ^ 2 + z0 ^ 2) * (y1 ^ 2 + z1 ^ 2) := by ring
    rw [q01, r0, r1] at this; linarith
  have hDv : y0 * z1 - z0 * y1 = 3 * s / 8 := by
    have : (y0 * z1 - z0 * y1 - 3 * s / 8) * (y0 * z1 - z0 * y1 + 3 * s / 8) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · nlinarith
  have hy1 : y1 = -y0 / 2 - s / 2 * z0 := by
    have e : y1 * (y0 ^ 2 + z0 ^ 2) = y0 * (y0 * y1 + z0 * z1) - z0 * (y0 * z1 - z0 * y1) := by ring
    rw [r0, q01, hDv] at e; linarith
  have hz1 : z1 = -z0 / 2 + s / 2 * y0 := by
    have e : z1 * (y0 ^ 2 + z0 ^ 2) = z0 * (y0 * y1 + z0 * z1) + y0 * (y0 * z1 - z0 * y1) := by ring
    rw [r0, q01, hDv] at e; linarith
  obtain ⟨θ, t1, t2, hc, hsn⟩ := angle_of (2 * y0 / s) (2 * z0 / s) (by
    rw [div_pow, div_pow, ← add_div, hs3]; nlinarith)
  have ey : y0 = s / 2 * Real.cos θ := by rw [hc]; field_simp
  have ez : z0 = s / 2 * Real.sin θ := by rw [hsn]; field_simp
  refine ⟨θ, ⟨t1, t2⟩, ?_, ?_, ?_⟩ <;> simp only [Rx, vtx, V3.mk.injEq] <;> refine ⟨by norm_num, ?_, ?_⟩
  · rw [ey]; ring
  · rw [ez]; ring
  · rw [hy1, ey, ez]; linear_combination (-(Real.sin θ) / 4) * hs3
  · rw [hz1, ey, ez]; linear_combination (Real.cos θ / 4) * hs3
  · rw [hy1, ey, ez]; linear_combination (Real.sin θ / 4) * hs3
  · rw [hz1, ey, ez]; linear_combination (-(Real.cos θ) / 4) * hs3

/-- **S planar lemma.** -/
theorem planarS (v0 v1 v2 : V3 ℝ) (h00 : Geom.dot v0 v0 = 1) (h11 : Geom.dot v1 v1 = 1) (h22 : Geom.dot v2 v2 = 1)
    (h01 : Geom.dot v0 v1 = -1 / 8) (h12 : Geom.dot v1 v2 = -1 / 8) (h20 : Geom.dot v2 v0 = -1 / 8)
    (hdet : 0 < Geom.dot (Geom.cross v0 v1) v2)
    (hsx : v0.x + v1.x + v2.x = 0) (hsy : v0.y + v1.y + v2.y = 0) (hsz : v0.z + v1.z + v2.z = -3 / 2) :
    ∃ θ, v0 = Rz θ (vtx 1 0) ∧ v1 = Rz θ (vtx 1 1) ∧ v2 = Rz θ (vtx 1 2) := by
  set s := Real.sqrt 3 with hs
  have hs3 : s ^ 2 = 3 := s3sq
  have hsp : 0 < s := s3pos
  rcases v0 with ⟨x0, y0, z0⟩; rcases v1 with ⟨x1, y1, z1⟩; rcases v2 with ⟨x2, y2, z2⟩
  simp only [Geom.dot, Geom.cross] at *
  have hz0 : z0 = -1 / 2 := by linear_combination (-2 / 3 : ℝ) * (h00 + h01 + h20 - x0 * hsx - y0 * hsy - z0 * hsz)
  have hz1 : z1 = -1 / 2 := by linear_combination (-2 / 3 : ℝ) * (h11 + h01 + h12 - x1 * hsx - y1 * hsy - z1 * hsz)
  have hz2 : z2 = -1 / 2 := by linear_combination (-2 / 3 : ℝ) * (h22 + h12 + h20 - x2 * hsx - y2 * hsy - z2 * hsz)
  have hx2 : x2 = -x0 - x1 := by linarith
  have hy2 : y2 = -y0 - y1 := by linarith
  subst hz0 hz1 hz2 hx2 hy2
  have r0 : x0 ^ 2 + y0 ^ 2 = 3 / 4 := by linarith
  have r1 : x1 ^ 2 + y1 ^ 2 = 3 / 4 := by linarith
  have q01 : x0 * x1 + y0 * y1 = -3 / 8 := by linarith
  have hD : x0 * y1 - y0 * x1 < 0 := by nlinarith
  have hD2 : (x0 * y1 - y0 * x1) ^ 2 = 27 / 64 := by
    have : (x0 * x1 + y0 * y1) ^ 2 + (x0 * y1 - y0 * x1) ^ 2 = (x0 ^ 2 + y0 ^ 2) * (x1 ^ 2 + y1 ^ 2) := by ring
    rw [q01, r0, r1] at this; linarith
  have hDv : x0 * y1 - y0 * x1 = -(3 * s / 8) := by
    have : (x0 * y1 - y0 * x1 + 3 * s / 8) * (x0 * y1 - y0 * x1 - 3 * s / 8) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · nlinarith
  have hx1 : x1 = -x0 / 2 + s / 2 * y0 := by
    have e : x1 * (x0 ^ 2 + y0 ^ 2) = x0 * (x0 * x1 + y0 * y1) - y0 * (x0 * y1 - y0 * x1) := by ring
    rw [r0, q01, hDv] at e; linarith
  have hy1 : y1 = -y0 / 2 - s / 2 * x0 := by
    have e : y1 * (x0 ^ 2 + y0 ^ 2) = y0 * (x0 * x1 + y0 * y1) + x0 * (x0 * y1 - y0 * x1) := by ring
    rw [r0, q01, hDv] at e; linarith
  obtain ⟨θ, -, -, hc, hsn⟩ := angle_of (x0 + s / 3 * y0) (y0 - s / 3 * x0) (by
    have : (x0 + s / 3 * y0) ^ 2 + (y0 - s / 3 * x0) ^ 2 = (x0 ^ 2 + y0 ^ 2) * (1 + s ^ 2 / 9) := by ring
    rw [this, r0, hs3]; norm_num)
  have ex' : x0 = 3 / 4 * Real.cos θ - s / 4 * Real.sin θ := by
    rw [hc, hsn]; linear_combination (-(x0) / 12) * hs3
  have ey' : y0 = 3 / 4 * Real.sin θ + s / 4 * Real.cos θ := by
    rw [hc, hsn]; linear_combination (-(y0) / 12) * hs3
  refine ⟨θ, ?_, ?_, ?_⟩ <;> simp only [Rz, vtx, V3.mk.injEq] <;> refine ⟨?_, ?_, by norm_num⟩
  · rw [ex']; ring
  · rw [ey']; ring
  · rw [hx1, ex', ey']; linear_combination (Real.cos θ / 8) * hs3
  · rw [hy1, ex', ey']; linear_combination (Real.sin θ / 8) * hs3
  · rw [hx1, ex', ey']; linear_combination (-(Real.cos θ) / 8) * hs3
  · rw [hy1, ex', ey']; linear_combination (-(Real.sin θ) / 8) * hs3

#print axioms planarE
#print axioms planarS
end
end N5Pilot.AC
