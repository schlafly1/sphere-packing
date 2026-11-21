/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Far.Geo
/-!
# Gauge triangle, the overlap contradiction, and the south frame
-/
namespace N5Far
open Real SphereTriangles

noncomputable section

lemma Fm_zero (v : Vec3) : Fm 0 0 v = v := by
  funext i; fin_cases i <;> simp [Fm]

lemma Q_vtx0 (p : Fin 3) :
    N5Pilot.AC.Qmap (N5Pilot.AC.toVec (N5Pilot.Geom.vtx 0 p)) = fvert 0 0 0 p := by
  unfold fvert; rw [Fm_zero]
  funext i
  fin_cases p <;> fin_cases i <;>
    simp [N5Pilot.AC.Qmap, N5Pilot.AC.toVec, N5Pilot.Geom.vtx, pv, cos_neg, sin_neg, cos_2pi3, sin_2pi3,
      cos_4pi3, sin_4pi3, h3] <;> ring_nf <;> simp [h3] <;> norm_num

/-- the gauge triangle `T₀` is covered by the spin-0 cell at the pole -/
theorem gauge_covered (T : SphericalTriangle)
    (hg : ∃ k : Fin 3, ∀ p : Fin 3, T.v (p + k) = N5Pilot.AC.toVec (N5Pilot.Geom.vtx 0 p)) : Covered T 0 0 0 := by
  obtain ⟨k0, hk⟩ := hg
  refine edge_of_q T 0 0 0 (-k0) (fun k => ?_)
  have := hk (k - k0); rw [sub_add_cancel] at this
  rw [this, Q_vtx0, sub_eq_add_neg]

lemma dot_smul_right (c : ℝ) (a b : Vec3) : dot a (c • b) = c * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

/-- two triangles whose cones contain a common `Qmap y` have overlapping interiors -/
theorem not_disjoint {T₁ T₂ : SphericalTriangle} {y : Vec3}
    (h₁ : ∀ k, 0 < dot (T₁.edgeNormal k) (N5Pilot.AC.Qmap y))
    (h₂ : ∀ k, 0 < dot (T₂.edgeNormal k) (N5Pilot.AC.Qmap y)) : ¬ DisjointInteriors T₁ T₂ := by
  intro hD
  set z := N5Pilot.AC.Qmap y
  have hz : 0 < dot z z := by
    by_contra hcon; push Not at hcon
    have e : dot z z = 0 := le_antisymm hcon (by unfold dot; nlinarith [mul_self_nonneg (z 0), mul_self_nonneg (z 1), mul_self_nonneg (z 2)])
    unfold dot at e
    have a0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
    have a1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
    have a2 : z 2 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
    have := h₁ 0; unfold dot at this; rw [a0, a1, a2] at this; simp at this
  set c := 1 / √(dot z z)
  have hc : 0 < c := by positivity
  have hu : dot (c • z) (c • z) = 1 := by
    rw [dot_smul_right, dot_comm', dot_smul_right]
    have := Real.sq_sqrt hz.le
    simp only [c]; field_simp; linarith
  have m : ∀ T : SphericalTriangle, (∀ k, 0 < dot (T.edgeNormal k) z) → c • z ∈ T.openInterior :=
    fun T h => ⟨hu, fun k => by rw [dot_smul_right]; exact mul_pos hc (h k)⟩
  exact Set.disjoint_left.1 hD (m T₁ h₁) (m T₂ h₂)
where
  dot_comm' : ∀ a b : Vec3, dot a b = dot b a := fun a b => by unfold dot; ring

/-- the far search's "south" frame `Rz ψ · Ry t · Rz ψ`, written with half-angles `C = cos (t/2)`,
`S = sin (t/2)` so that every `ψ`-dependent entry carries a factor `C` (small near the south pole) -/
def Ms (t ψ : ℝ) (v : Vec3) : Vec3 :=
  ![(2 * cos (t / 2) ^ 2 * cos ψ ^ 2 - 1) * v 0 + (-(2 * cos (t / 2) ^ 2 * sin ψ * cos ψ)) * v 1 +
      2 * sin (t / 2) * cos (t / 2) * cos ψ * v 2,
    2 * cos (t / 2) ^ 2 * sin ψ * cos ψ * v 0 + (1 - 2 * cos (t / 2) ^ 2 * sin ψ ^ 2) * v 1 +
      2 * sin (t / 2) * cos (t / 2) * sin ψ * v 2,
    -(2 * sin (t / 2) * cos (t / 2) * cos ψ) * v 0 + 2 * sin (t / 2) * cos (t / 2) * sin ψ * v 1 +
      (2 * cos (t / 2) ^ 2 - 1) * v 2]

lemma Ms_pv (t ψ α : ℝ) : Ms t ψ (pv α) = Fm t ψ (pv (α + ψ)) := by
  have ct : cos t = 2 * cos (t / 2) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
  have st : sin t = 2 * sin (t / 2) * cos (t / 2) := by rw [← sin_two_mul]; ring_nf
  have hp := Real.sin_sq_add_cos_sq ψ
  funext i; fin_cases i <;>
    simp only [Ms, Fm, pv, ct, st, cos_add, sin_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (cos α * √3 / 2) * hp
  · linear_combination (-(√3 * sin α / 2)) * hp
  · ring

/-- south-frame vertices: `fvertS t ψ φ' k = fvert t ψ (φ' + ψ) k` -/
def fvertS (t ψ φ : ℝ) (k : Fin 3) : Vec3 := Ms t ψ (pv (φ - 2 * π / 3 * (k : ℕ)))

lemma fvertS_eq (t ψ φ : ℝ) (k : Fin 3) : fvertS t ψ φ k = fvert t ψ (φ + ψ) k := by
  unfold fvertS fvert; rw [Ms_pv]; congr 2; ring

end
end N5Far
