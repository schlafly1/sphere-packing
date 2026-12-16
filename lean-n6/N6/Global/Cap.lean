/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
a2, inscribed caps. For tri(c) the inradius r has cos² r = 2(1+2c)/(3(1+c)), so
cos 2r = (1+5c)/(3(1+c)). The open cap of radius r about the centre lies in the open interior,
so two triangles of a packing have centres u, u' with ⟨u, u'⟩ ≤ cos 2r (centre distance ≥ 2r).
-/
import N6.Global.Pose

namespace N6.Global

open Real SphereTriangles Matrix

/-- cos 2r for tri(c). -/
noncomputable def cos2r (c : ℝ) : ℝ := (1 + 5 * c) / (3 * (1 + c))

/-- tri(c) as a spherical triangle. -/
noncomputable def triT (c : ℝ) (hc : -1 / 2 < c ∧ c < 1) : SphericalTriangle where
  v := triC c
  unit_vertices k := by rw [triC_gram hc.1.le hc.2.le]; simp
  pos_oriented := triC_det hc.1 hc.2

/-- The north pole e_z, centre of tri(c). -/
def ez : Vec3 := ![0, 0, 1]

theorem cap_aux {s k y2 a : ℝ} (hs : 0 < s) (hk : 0 ≤ k) (hy2 : 0 < y2) (ha : a ^ 2 ≤ 4 * (1 - y2 ^ 2))
    (hz : 4 * k ^ 2 < y2 ^ 2 * (s ^ 2 + 4 * k ^ 2)) : 0 < s * y2 + k * a := by
  have hA : 0 < s * y2 := mul_pos hs hy2
  have hsq : (k * a) ^ 2 < (s * y2) ^ 2 := by
    have : (k * a) ^ 2 ≤ k ^ 2 * (4 * (1 - y2 ^ 2)) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left ha (sq_nonneg k)
    nlinarith
  nlinarith [sq_nonneg (s * y2 - k * a)]

/-- The open inscribed cap lies in the open interior of tri(c). -/
theorem cap_mem {c : ℝ} (hc : -1 / 2 < c ∧ c < 1) {y : Vec3} (hy : dot y y = 1) (hz : 0 < y 2)
    (hz2 : 2 * (1 + 2 * c) < 3 * (1 + c) * y 2 ^ 2) : y ∈ (triT c hc).openInterior := by
  refine ⟨hy, fun j => ?_⟩
  have hs0 : 0 < Real.sqrt ((1 - c) * 2 / 3) := Real.sqrt_pos.mpr (by linarith [hc.2])
  have hs : Real.sqrt ((1 - c) * 2 / 3) ^ 2 = (1 - c) * 2 / 3 := Real.sq_sqrt (by linarith [hc.2])
  have hk : Real.sqrt (1 - Real.sqrt ((1 - c) * 2 / 3) ^ 2) ^ 2 =
      1 - Real.sqrt ((1 - c) * 2 / 3) ^ 2 := Real.sq_sqrt (by rw [hs]; linarith [hc.1])
  have hk0 : 0 ≤ Real.sqrt (1 - Real.sqrt ((1 - c) * 2 / 3) ^ 2) := Real.sqrt_nonneg _
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hyy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by simp only [dot] at hy; linarith
  rw [edgeNormal_eq]
  simp only [triT, triC]
  generalize Real.sqrt ((1 - c) * 2 / 3) = s at hs hk hs0 hk0 ⊢
  generalize Real.sqrt (1 - s ^ 2) = k at hk hk0 ⊢
  generalize Real.sqrt 3 = t at h3 h30 ⊢
  have hzz : 4 * k ^ 2 < y 2 ^ 2 * (s ^ 2 + 4 * k ^ 2) := by
    rw [hk, hs]; nlinarith
  have hts : 0 < t * s / 2 := by positivity
  fin_cases j <;> simp [dot, cross]
  · have := cap_aux hs0 hk0 hz (a := 2 * y 0) (by nlinarith [sq_nonneg (y 1)]) hzz
    have e : t * s * k * y 0 + t * s ^ 2 / 2 * y 2 = (t * s / 2) * (s * y 2 + k * (2 * y 0)) := by ring
    nlinarith [mul_pos hts this]
  · have ha : (-y 0 + t * y 1) ^ 2 ≤ 4 * (1 - y 2 ^ 2) := by
      have e : 4 * (1 - y 2 ^ 2) - (-y 0 + t * y 1) ^ 2 = (t * y 0 + y 1) ^ 2 := by
        linear_combination (-4) * hyy - (y 0 ^ 2 + y 1 ^ 2) * h3
      nlinarith [sq_nonneg (t * y 0 + y 1)]
    have := cap_aux hs0 hk0 hz ha hzz
    have e2 : (t * s / 2) * (s * y 2 + k * (-y 0 + t * y 1)) =
        (t * s / 2) * s * y 2 - (t * s / 2) * k * y 0 + 3 / 2 * s * k * y 1 := by
      linear_combination (s * k * y 1 / 2) * h3
    nlinarith [mul_pos hts this, e2]
  · have ha : (-y 0 - t * y 1) ^ 2 ≤ 4 * (1 - y 2 ^ 2) := by
      have e : 4 * (1 - y 2 ^ 2) - (-y 0 - t * y 1) ^ 2 = (t * y 0 - y 1) ^ 2 := by
        linear_combination (-4) * hyy - (y 0 ^ 2 + y 1 ^ 2) * h3
      nlinarith [sq_nonneg (t * y 0 - y 1)]
    have := cap_aux hs0 hk0 hz ha hzz
    have e2 : (t * s / 2) * (s * y 2 + k * (-y 0 - t * y 1)) =
        (t * s / 2) * s * y 2 - (t * s / 2) * k * y 0 - 3 / 2 * s * k * y 1 := by
      linear_combination (-(s * k * y 1 / 2)) * h3
    nlinarith [mul_pos hts this, e2]

/-- A triangle posed as Q·tri(c) contains y when Qᵀ y lies in tri(c). -/
theorem mem_of_pose {c : ℝ} (hc : -1 / 2 < c ∧ c < 1) (T : SphericalTriangle)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsRot Q) (hT : ∀ p, T.v p = Q *ᵥ triC c p) {y : Vec3}
    (hy : Qᵀ *ᵥ y ∈ (triT c hc).openInterior) : y ∈ T.openInterior := by
  refine ⟨?_, fun k => ?_⟩
  · have := hy.1
    show dot y y = 1
    rw [← (isRot_transpose hQ).dot]; exact this
  · have h := hy.2 k
    rw [edgeNormal_eq, hT, hT, hQ.cross, ← dot_mulVec_transpose]
    rw [edgeNormal_eq] at h
    exact h

theorem tz_eq (Q : Matrix (Fin 3) (Fin 3) ℝ) (y : Vec3) : (Qᵀ *ᵥ y) 2 = dot (Q *ᵥ ez) y := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, dot, ez] <;> ring

theorem cos2r_gt {c : ℝ} (hc : -1 / 2 < c ∧ c < 1) : -1 < cos2r c := by
  unfold cos2r
  have h : 0 < 3 * (1 + c) := by linarith [hc.1]
  rw [lt_div_iff₀ h]; linarith [hc.1]

/-- Two posed triangles with disjoint interiors have centres at distance ≥ 2r. -/
theorem centre_dot_le {c : ℝ} (T1 T2 : SphericalTriangle) {Q1 Q2 : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ1 : IsRot Q1) (hQ2 : IsRot Q2) (h1 : ∀ p, T1.v p = Q1 *ᵥ triC c p)
    (h2 : ∀ p, T2.v p = Q2 *ᵥ triC c p) (hc : -1 / 2 < c ∧ c < 1) (hd : DisjointInteriors T1 T2) :
    dot (Q1 *ᵥ ez) (Q2 *ᵥ ez) ≤ cos2r c := by
  by_contra hlt
  push Not at hlt
  set u1 := Q1 *ᵥ ez
  set u2 := Q2 *ᵥ ez
  set d := dot u1 u2
  have hu1 : dot u1 u1 = 1 := by rw [hQ1.dot]; simp [ez, dot]
  have hu2 : dot u2 u2 = 1 := by rw [hQ2.dot]; simp [ez, dot]
  have hd1 : 0 < 1 + d := by linarith [cos2r_gt hc]
  set N := Real.sqrt (2 + 2 * d)
  have hN : 0 < N := Real.sqrt_pos.mpr (by linarith)
  have hN2 : N ^ 2 = 2 + 2 * d := Real.sq_sqrt (by linarith)
  set y := (1 / N) • (u1 + u2)
  have sym : dot u2 u1 = d := by simp only [d, dot]; ring
  have hy : dot y y = 1 := by
    have : dot y y = (1 / N) ^ 2 * (dot u1 u1 + 2 * d + dot u2 u2) := by
      simp only [y, d, dot, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [this, hu1, hu2, div_pow, hN2]; field_simp <;> ring
  have hyu : ∀ u, dot u y = (1 / N) * (dot u u1 + dot u u2) := fun u => by
    simp only [y, dot, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hc3 : 0 < 3 * (1 + c) := by linarith [hc.1]
  have hlt' : 4 * (1 + 2 * c) < 3 * (1 + c) * (1 + d) := by
    unfold cos2r at hlt; rw [div_lt_iff₀ hc3] at hlt; nlinarith
  have key : ∀ u, dot u y = (1 + d) / N → 0 < dot u y ∧
      2 * (1 + 2 * c) < 3 * (1 + c) * dot u y ^ 2 := by
    intro u hu
    rw [hu]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, hN2]
    have h22 : (1 + d) ^ 2 / (2 + 2 * d) = (1 + d) / 2 := by field_simp <;> ring
    rw [h22]; nlinarith
  have k1 := key u1 (by rw [hyu, hu1]; field_simp <;> ring)
  have k2 := key u2 (by rw [hyu, hu2, sym]; field_simp <;> ring)
  have m1 : y ∈ T1.openInterior := mem_of_pose hc T1 hQ1 h1
    (cap_mem hc (by rw [(isRot_transpose hQ1).dot]; exact hy) (by rw [tz_eq]; exact k1.1)
      (by rw [tz_eq]; exact k1.2))
  have m2 : y ∈ T2.openInterior := mem_of_pose hc T2 hQ2 h2
    (cap_mem hc (by rw [(isRot_transpose hQ2).dot]; exact hy) (by rw [tz_eq]; exact k2.1)
      (by rw [tz_eq]; exact k2.2))
  exact Set.disjoint_left.mp hd m1 m2

end N6.Global
