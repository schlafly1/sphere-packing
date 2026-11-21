/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Classification of an optimal packing of eight octants.

After one triangle is pulled to the standard basis, the ray just outside the positive
quadrant is owned either by the adjacent octant or by an edge-triangle with apex `-e₀`.
Iterating that dichotomy produces a pole, the opposite hemisphere is a twist about that
pole, and a corner-to-corner packing forces the twist to be a multiple of a right angle.
-/
module

public import SphereTriangles.N8Hemi
public meta import SphereTriangles.N8Hemi


@[expose] public section

namespace SphereTriangles

open SphericalTriangle

noncomputable section

namespace N8

def negBasis (i : Fin 3) : Vec3 := fun t => -(basisVec i) t

lemma cross_e2_xy (p : Vec3) (hp2 : p 2 = 0) :
    cross (basisVec 2) p = ![-p 1, p 0, 0] := by
  ext i
  fin_cases i <;> simp [cross, basisVec, Matrix.vecHead, Matrix.vecTail, hp2]

lemma nonneg_quad (a b c : ℝ)
    (h : ∀ N : ℕ, ∃ n, N ≤ n ∧ 0 ≤ a + b / ((n : ℝ) + 1) + c / ((n : ℝ) + 1) ^ 2) :
    0 ≤ a := by
  by_contra ha
  push_neg at ha
  let ε : ℝ := -a / (2 * (|b| + |c| + 1))
  have hε : 0 < ε := by
    have : 0 < -a := by linarith
    positivity
  have hε1 : 0 < min ε 1 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε1
  obtain ⟨n, hnN, hn⟩ := h N
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ 1 / ((N : ℝ) + 1) := by
    rw [hδ]
    apply one_div_le_one_div_of_le
    · positivity
    · exact_mod_cast (Nat.succ_le_succ hnN)
  have hδlt : δ < min ε 1 := lt_of_le_of_lt hδle hN
  have hδltε : δ < ε := lt_of_lt_of_le hδlt (min_le_left _ _)
  have hδlt1 : δ < 1 := lt_of_lt_of_le hδlt (min_le_right _ _)
  have hδsq : δ ^ 2 ≤ δ := by nlinarith [hδpos, hδlt1]
  have hsum : a + b * δ + c * δ ^ 2 < 0 := by
    have hb : b * δ ≤ |b| * δ := by nlinarith [le_abs_self b, hδpos]
    have hc : c * δ ^ 2 ≤ |c| * δ ^ 2 := by nlinarith [le_abs_self c, sq_nonneg δ]
    have hcδ : |c| * δ ^ 2 ≤ |c| * δ := by nlinarith [hδsq, abs_nonneg c]
    have hcap : (|b| + |c|) * δ < -a / 2 := by
      have hden : 0 < 2 * (|b| + |c| + 1) := by positivity
      have hεabs : ε * (|b| + |c|) ≤ -a / 2 := by
        unfold ε
        rw [div_mul_eq_mul_div]
        rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
        nlinarith [abs_nonneg b, abs_nonneg c]
      nlinarith [hδltε, abs_nonneg b, abs_nonneg c]
    have hbound : b * δ + c * δ ^ 2 ≤ (|b| + |c|) * δ := by nlinarith [hb, hc, hcδ]
    linarith [hbound, hcap, ha]
  have hrewrite : a + b / ((n : ℝ) + 1) + c / ((n : ℝ) + 1) ^ 2 =
      a + b * δ + c * δ ^ 2 := by
    rw [hδ, div_pow]
    ring
  linarith [hn, hsum, hrewrite]

/-- Point `(-1/(n+1)², 1/(n+1), 1)`, just off the ray `e₁` on the side `x < 0`. -/
def probePast (n : ℕ) : Vec3 :=
  ![ -1 / (((n : ℝ) + 1) * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), 1 ]

lemma probePast_0 (n : ℕ) : probePast n 0 = -1 / (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
  simp [probePast]

lemma probePast_1 (n : ℕ) : probePast n 1 = 1 / ((n : ℝ) + 1) := by
  simp [probePast]

lemma probePast_2 (n : ℕ) : probePast n 2 = 1 := by
  simp [probePast]

lemma probePast_x_neg (n : ℕ) : probePast n 0 < 0 := by
  rw [probePast_0]
  have : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 1) := by positivity
  exact div_neg_of_neg_of_pos (by norm_num) this

lemma dot_probePast (v : Vec3) (n : ℕ) :
    dot v (probePast n) =
      v 0 * (-1 / (((n : ℝ) + 1) * ((n : ℝ) + 1))) + v 1 * (1 / ((n : ℝ) + 1)) + v 2 := by
  simp only [dot, probePast_0, probePast_1, probePast_2]
  ring

lemma frequent_probe (P : EightTrianglePacking 0) :
    ∃ i, ∀ N : ℕ, ∃ n, N ≤ n ∧ probePast n ∈ closedCone (P.triangles i) := by
  choose f hf using fun n : ℕ => closedCone_cover P (probePast n)
  obtain ⟨i, hi⟩ := pigeon8 f
  refine ⟨i, ?_⟩
  intro N
  obtain ⟨n, hn, hn'⟩ := hi N
  exact ⟨n, hn, by simpa [hn'] using hf n⟩

lemma probe_limit_nonneg {v : Vec3}
    (h : ∀ N : ℕ, ∃ n, N ≤ n ∧ 0 ≤ dot v (probePast n)) : 0 ≤ v 2 := by
  apply nonneg_quad (v 2) (v 1) (-v 0)
  intro N
  obtain ⟨n, hn, hd⟩ := h N
  refine ⟨n, hn, ?_⟩
  rw [dot_probePast] at hd
  have hpow : ((n : ℝ) + 1) ^ 2 = ((n : ℝ) + 1) * ((n : ℝ) + 1) := by ring
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, hpow, add_comm, add_left_comm,
    add_assoc, sub_eq_add_neg] using hd

/-- A direction in the open first quadrant and in the open quadrant of `(p, Jp)`. -/
lemma witness_quadrants (p0 p1 : ℝ) (hp0 : 0 < p0) :
    ∃ t : ℝ, 0 < t ∧ 0 < p0 + t * p1 ∧ 0 < -p1 + t * p0 := by
  by_cases hp1 : p1 ≤ 0
  · let den : ℝ := 2 * (|p1| + 1)
    have hden : 0 < den := by unfold den; positivity
    refine ⟨p0 / den, div_pos hp0 hden, ?_, ?_⟩
    · have hnum : 0 < p0 * den + p0 * p1 := by
        have hlow : p0 * den + p0 * p1 ≥ p0 * (|p1| + 2) := by
          unfold den
          nlinarith [neg_abs_le p1]
        have hpos : 0 < p0 * (|p1| + 2) := by positivity
        linarith
      have hdiv : 0 < (p0 * den + p0 * p1) / den := div_pos hnum hden
      have hfrac : (p0 * den + p0 * p1) / den = p0 + (p0 / den) * p1 := by
        field_simp
      linarith
    · have ht : 0 < p0 / den := div_pos hp0 hden
      nlinarith [hp1, ht, hp0]
  · push_neg at hp1
    refine ⟨p1 / p0 + 1, by positivity, ?_, ?_⟩
    · have hnum : 0 < p0 * p0 + (p1 + p0) * p1 := by nlinarith
      have hfrac : p0 + (p1 / p0 + 1) * p1 = (p0 * p0 + (p1 + p0) * p1) / p0 := by
        field_simp
      rw [hfrac]
      exact div_pos hnum hp0
    have : -p1 + (p1 / p0 + 1) * p0 = p0 := by field_simp; ring
    linarith

/-- A direction in the open first quadrant and in an open half-plane that meets it. -/
lemma witness_halfplane (r0 r1 : ℝ) (h : 0 < r0 ∨ 0 < r1) :
    ∃ t : ℝ, 0 < t ∧ 0 < r0 + t * r1 := by
  by_cases h1 : 0 < r1
  · by_cases h0 : 0 ≤ r0
    · exact ⟨1, by norm_num, by nlinarith⟩
    · push_neg at h0
      refine ⟨(-r0) / r1 + 1, ?_, ?_⟩
      · have hr0n : 0 < -r0 := by linarith
        have : 0 < (-r0) / r1 := div_pos hr0n h1
        linarith
      · have : r0 + ((-r0) / r1 + 1) * r1 = r1 := by field_simp; ring
        linarith
  · have hr0 : 0 < r0 := by
      cases h with
      | inl h => exact h
      | inr h => exact absurd h (not_lt_of_ge (le_of_not_gt h1))
    push_neg at h1
    let den : ℝ := 2 * (|r1| + 1)
    have hden : 0 < den := by unfold den; positivity
    refine ⟨r0 / den, div_pos hr0 hden, ?_⟩
    have hnum : 0 < r0 * den + r0 * r1 := by
      have hlow : r0 * den + r0 * r1 ≥ r0 * (|r1| + 2) := by
        unfold den
        nlinarith [neg_abs_le r1]
      have hpos : 0 < r0 * (|r1| + 2) := by positivity
      linarith
    have hdiv : 0 < (r0 * den + r0 * r1) / den := div_pos hnum hden
    have hfrac : (r0 * den + r0 * r1) / den = r0 + (r0 / den) * r1 := by
      field_simp
    linarith

lemma leg_of_e2 {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0) (k : Fin 3)
    (hk : T.v k = basisVec 2) :
    dot (T.v (k + 1)) (basisVec 2) = 0 ∧
      cross (basisVec 2) (T.v (k + 1)) = T.v (k + 2) ∧
      dot (T.v (k + 1)) (T.v (k + 1)) = 1 := by
  rcases k with ⟨v, hv⟩
  interval_cases v
  · have hk0 : (⟨0, hv⟩ : Fin 3) = 0 := Fin.ext (by simp)
    rw [hk0] at hk
    refine ⟨?_, ?_, T.unit_vertices 1⟩
    · rw [← hk]; exact orth_off hT (by decide : (1 : Fin 3) ≠ 0)
    · have hcross := cross_octant_01 hT
      rw [hk] at hcross
      simpa using hcross
  · have hk1 : (⟨1, hv⟩ : Fin 3) = 1 := Fin.ext (by simp)
    rw [hk1] at hk
    refine ⟨?_, ?_, T.unit_vertices 2⟩
    · rw [← hk]; exact orth_off hT (by decide : (2 : Fin 3) ≠ 1)
    · have hcross := cross_octant_12 hT
      -- cross v1 v2 = v0, and v1 = e2, so cross e2 v2 = v0 = T.v (1+2)
      rw [hk] at hcross
      simpa using hcross
  · have hk2 : (⟨2, hv⟩ : Fin 3) = 2 := Fin.ext (by simp)
    rw [hk2] at hk
    refine ⟨?_, ?_, T.unit_vertices 0⟩
    · rw [← hk]; exact orth_off hT (by decide : (0 : Fin 3) ≠ 2)
    · have hcross := cross_octant_20 hT
      rw [hk] at hcross
      simpa using hcross

lemma dot_leg_probe {p : Vec3} (hp2 : p 2 = 0) (n : ℕ) :
    dot p (probePast n) = p 1 / ((n : ℝ) + 1) + p 0 * (-1 / (((n : ℝ) + 1) * ((n : ℝ) + 1))) := by
  rw [dot_probePast, hp2]
  ring

lemma dot_jleg_probe {p : Vec3} (hp2 : p 2 = 0) (n : ℕ) :
    dot (cross (basisVec 2) p) (probePast n) =
      p 0 / ((n : ℝ) + 1) + p 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
  have hc : cross (basisVec 2) p = ![-p 1, p 0, 0] := cross_e2_xy p hp2
  have h0 : (cross (basisVec 2) p) 0 = -p 1 := by rw [hc]; simp
  have h1 : (cross (basisVec 2) p) 1 = p 0 := by rw [hc]; simp
  have h2 : (cross (basisVec 2) p) 2 = 0 := by rw [hc]; simp
  simp only [dot, h0, h1, h2, probePast_0, probePast_1, probePast_2]
  ring

lemma fin3_cycle (k j : Fin 3) : j = k ∨ j = k + 1 ∨ j = k + 2 := by
  fin_cases k <;> fin_cases j <;> simp

lemma cross_e2_e1 : cross (basisVec 2) (basisVec 1) = negBasis 0 := by
  ext i
  fin_cases i <;> simp [cross, basisVec, negBasis, Matrix.vecHead, Matrix.vecTail]

lemma eq_negBasis0 {r : Vec3} (h0 : r 0 = -1) (h1 : r 1 = 0) (h2 : r 2 = 0) :
    r = negBasis 0 := by
  ext i
  fin_cases i <;> simp [negBasis, basisVec, Matrix.vecHead, Matrix.vecTail, h0, h1, h2]

lemma third_of_ne (a b : Fin 3) (h : a ≠ b) :
    ∃ k, k ≠ a ∧ k ≠ b ∧ ∀ j, j = a ∨ j = b ∨ j = k := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl h
  · exact ⟨2, by decide, by decide, fun j => by fin_cases j <;> simp⟩
  · exact ⟨1, by decide, by decide, fun j => by fin_cases j <;> simp⟩
  · exact ⟨2, by decide, by decide, fun j => by fin_cases j <;> simp⟩
  · exact absurd rfl h
  · exact ⟨0, by decide, by decide, fun j => by fin_cases j <;> simp⟩
  · exact ⟨1, by decide, by decide, fun j => by fin_cases j <;> simp⟩
  · exact ⟨0, by decide, by decide, fun j => by fin_cases j <;> simp⟩
  · exact absurd rfl h

/-- Clearing the two probe inequalities gives the hypotheses of `pin_partner`. -/
lemma probe_to_pin (p : Vec3) (hp2 : p 2 = 0) {n : ℕ}
    (hL : 0 ≤ dot p (probePast n)) (hJ : 0 ≤ dot (cross (basisVec 2) p) (probePast n)) :
    0 ≤ -p 0 / ((n : ℝ) + 1) + p 1 ∧ 0 ≤ p 0 + p 1 / ((n : ℝ) + 1) := by
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hden2 : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 1) := by positivity
  have hLs : 0 ≤ p 1 / ((n : ℝ) + 1) + p 0 * (-1 / (((n : ℝ) + 1) * ((n : ℝ) + 1))) := by
    rw [← dot_leg_probe hp2 n]; exact hL
  have hJs : 0 ≤ p 0 / ((n : ℝ) + 1) + p 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
    rw [← dot_jleg_probe hp2 n]; exact hJ
  have hLmul : 0 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) *
      (p 1 / ((n : ℝ) + 1) + p 0 * (-1 / (((n : ℝ) + 1) * ((n : ℝ) + 1)))) :=
    mul_nonneg (le_of_lt hden2) hLs
  have hJmul : 0 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) *
      (p 0 / ((n : ℝ) + 1) + p 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1))) :=
    mul_nonneg (le_of_lt hden2) hJs
  have hLid : ((n : ℝ) + 1) * ((n : ℝ) + 1) *
      (p 1 / ((n : ℝ) + 1) + p 0 * (-1 / (((n : ℝ) + 1) * ((n : ℝ) + 1)))) =
      p 1 * ((n : ℝ) + 1) - p 0 := by field_simp; try ring
  have hJid : ((n : ℝ) + 1) * ((n : ℝ) + 1) *
      (p 0 / ((n : ℝ) + 1) + p 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1))) =
      p 0 * ((n : ℝ) + 1) + p 1 := by field_simp; try ring
  have hLclear : 0 ≤ p 1 * ((n : ℝ) + 1) - p 0 := by
    rw [hLid] at hLmul
    exact hLmul
  have hJclear : 0 ≤ p 0 * ((n : ℝ) + 1) + p 1 := by
    rw [hJid] at hJmul
    exact hJmul
  refine ⟨?_, ?_⟩
  · have hdiv : 0 ≤ (p 1 * ((n : ℝ) + 1) - p 0) / ((n : ℝ) + 1) := div_nonneg hLclear (le_of_lt hden)
    have hid : (p 1 * ((n : ℝ) + 1) - p 0) / ((n : ℝ) + 1) = -p 0 / ((n : ℝ) + 1) + p 1 := by
      field_simp; try ring
    linarith
  · have hdiv : 0 ≤ (p 0 * ((n : ℝ) + 1) + p 1) / ((n : ℝ) + 1) := div_nonneg hJclear (le_of_lt hden)
    have hid : (p 0 * ((n : ℝ) + 1) + p 1) / ((n : ℝ) + 1) = p 0 + p 1 / ((n : ℝ) + 1) := by
      field_simp; try ring
    linarith

lemma leg_nonpos (P : EightTrianglePacking 0) (i0 i : Fin 8)
    (hstd : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (hine : i ≠ i0) {k : Fin 3} (hk : (P.triangles i).v k = basisVec 2)
    (hcross : cross (basisVec 2) ((P.triangles i).v (k + 1)) = (P.triangles i).v (k + 2))
    (hp2 : ((P.triangles i).v (k + 1)) 2 = 0) :
    ((P.triangles i).v (k + 1)) 0 ≤ 0 := by
  set p : Vec3 := (P.triangles i).v (k + 1)
  by_contra hp
  push_neg at hp
  obtain ⟨t, ht, hdp, hdj⟩ := witness_quadrants (p 0) (p 1) hp
  let x : Vec3 := ![1, t, 1]
  have hx0 : dot (basisVec 0) x = 1 := by simp [basis_coord, x]
  have hx1 : dot (basisVec 1) x = t := by simp [basis_coord, x]
  have hx2 : dot (basisVec 2) x = 1 := by simp [basis_coord, x]
  have hxstd : x ∈ openCone (P.triangles i0) := by
    rw [mem_openCone_iff (P.equilateral i0)]
    intro m
    rcases hstd.1 m with hm | hm | hm
    · rw [hm, hx0]; norm_num
    · rw [hm, hx1]; exact ht
    · rw [hm, hx2]; norm_num
  have x0 : x 0 = 1 := by simp [x]
  have x1 : x 1 = t := by simp [x]
  have x2 : x 2 = 1 := by simp [x]
  have hxp : dot p x = p 0 + t * p 1 := by
    simp only [dot, x0, x1, x2, hp2]
    ring
  have hxj : dot (cross (basisVec 2) p) x = -p 1 + t * p 0 := by
    have hc := cross_e2_xy p hp2
    have c0 : (cross (basisVec 2) p) 0 = -p 1 := by rw [hc]; simp
    have c1 : (cross (basisVec 2) p) 1 = p 0 := by rw [hc]; simp
    have c2 : (cross (basisVec 2) p) 2 = 0 := by rw [hc]; simp
    simp only [dot, c0, c1, c2, x0, x1, x2]
    ring
  have hxT : x ∈ openCone (P.triangles i) := by
    rw [mem_openCone_iff (P.equilateral i)]
    intro m
    rcases fin3_cycle k m with hm | hm | hm
    · rw [hm, hk, hx2]; norm_num
    · rw [hm, hxp]; linarith
    · rw [hm, ← hcross, hxj]; linarith
  have hdis := openCone_of_packing_disjoint P hine
  exact Set.disjoint_left.mp hdis hxT hxstd

lemma past_e1_vertex (P : EightTrianglePacking 0) (i0 i : Fin 8)
    (hstd : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (hine : i ≠ i0) {k : Fin 3}
    (hk : (P.triangles i).v k = basisVec 2)
    (horth : dot ((P.triangles i).v (k + 1)) (basisVec 2) = 0)
    (hcross : cross (basisVec 2) ((P.triangles i).v (k + 1)) = (P.triangles i).v (k + 2))
    (hunit : dot ((P.triangles i).v (k + 1)) ((P.triangles i).v (k + 1)) = 1)
    (hi : ∀ N : ℕ, ∃ n, N ≤ n ∧ probePast n ∈ closedCone (P.triangles i)) :
    HasVertices (P.triangles i) (basisVec 2) (basisVec 1) (negBasis 0) := by
  set p : Vec3 := (P.triangles i).v (k + 1)
  have hp2 : p 2 = 0 := by
    have hcomm : dot (basisVec 2) p = 0 := by rw [dot_comm]; exact horth
    rw [basis_coord] at hcomm
    exact hcomm
  have hp0 : p 0 ≤ 0 := leg_nonpos P i0 i hstd hine hk hcross hp2
  have hdir : ∀ N : ℕ, ∃ n, N ≤ n ∧
      0 ≤ -p 0 / ((n : ℝ) + 1) + p 1 ∧ 0 ≤ p 0 + p 1 / ((n : ℝ) + 1) := by
    intro N
    obtain ⟨n, hn, hmem⟩ := hi N
    rw [mem_closedCone_iff (P.equilateral i)] at hmem
    have hL := hmem (k + 1)
    have hJ := hmem (k + 2)
    rw [← hcross] at hJ
    exact ⟨n, hn, probe_to_pin p hp2 hL hJ⟩
  have hp : p = basisVec 1 := pin_partner p hunit hp2 hp0 hdir
  have hthird : (P.triangles i).v (k + 2) = negBasis 0 := by
    rw [← hcross, hp, cross_e2_e1]
  refine ⟨?_, ⟨k, hk⟩, ⟨k + 1, hp⟩, ⟨k + 2, hthird⟩⟩
  intro j
  rcases fin3_cycle k j with hj | hj | hj
  · rw [hj, hk]; exact Or.inl rfl
  · rw [hj]; exact Or.inr (Or.inl (by simpa [p] using hp))
  · rw [hj, hthird]; exact Or.inr (Or.inr rfl)

lemma dot_lin (u v w : Vec3) (δ : ℝ) :
    dot u (fun i => v i + δ * w i) = dot u v + δ * dot u w := by
  simp only [dot]
  ring

lemma half_budget {α M d δ : ℝ} (hα : 0 ≤ α) (hM : 0 < M) (hd : 0 ≤ d) (hdM : d ≤ M)
    (hδ : δ ≤ α / (2 * M)) : δ * d ≤ α / 2 := by
  have hden : 0 < 2 * M := by positivity
  have hmul : δ * d ≤ (α / (2 * M)) * d := by nlinarith
  have hfrac : (α / (2 * M)) * d ≤ α / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hα, hdM]
  linarith

lemma dot_comb2 (n a b : Vec3) (x y : ℝ) :
    dot n (fun i => x * a i + y * b i) = x * dot n a + y * dot n b := by
  simp only [dot]
  ring

set_option maxHeartbeats 1500000 in
lemma past_e1_edge (P : EightTrianglePacking 0) (i0 i : Fin 8)
    (hstd : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (hine : i ≠ i0)
    (hedge : OnOpenEdge (P.triangles i) (basisVec 2))
    (hi : ∀ N : ℕ, ∃ n, N ≤ n ∧ probePast n ∈ closedCone (P.triangles i)) :
    ∃ k, (P.triangles i).v k = negBasis 0 := by
  obtain ⟨a, b, hab, α, β, hα, hβ, _, hcomb⟩ := hedge
  obtain ⟨k, hka, hkb, hcover⟩ := third_of_ne a b hab
  set T := P.triangles i
  set r := T.v k
  have hrepr : basisVec 2 = fun t => α * (T.v a) t + β * (T.v b) t := funext hcomb
  have hda0 : dot (T.v a) (basisVec 2) = α := by
    rw [hrepr, dot_comb2, T.unit_vertices a, orth_off (P.equilateral i) hab]
    ring
  have hdb0 : dot (T.v b) (basisVec 2) = β := by
    rw [hrepr, dot_comb2, T.unit_vertices b]
    have hba : dot (T.v b) (T.v a) = 0 := by
      rw [dot_comm]; exact orth_off (P.equilateral i) hab
    rw [hba]
    ring
  have hr_orth : dot r (basisVec 2) = 0 := by
    rw [hrepr, dot_comb2, orth_off (P.equilateral i) hka, orth_off (P.equilateral i) hkb]
    ring
  have hr2 : r 2 = 0 := by
    have hcomm : dot (basisVec 2) r = 0 := by rw [dot_comm]; exact hr_orth
    rw [basis_coord] at hcomm
    exact hcomm
  have hrunit : dot r r = 1 := T.unit_vertices k
  have hr1 : 0 ≤ r 1 :=
    nonneg_of_arbitrarily_small (r 1) (-r 0) (by
      intro N
      obtain ⟨n, hn, hmem⟩ := hi N
      rw [mem_closedCone_iff (P.equilateral i)] at hmem
      refine ⟨n, hn, ?_⟩
      have hd := hmem k
      have hden : 0 < (n : ℝ) + 1 := by positivity
      have hscaled : 0 ≤ ((n : ℝ) + 1) * dot r (probePast n) :=
        mul_nonneg (le_of_lt hden) hd
      have hid : ((n : ℝ) + 1) * dot r (probePast n) =
          r 1 + (1 / ((n : ℝ) + 1)) * (-r 0) := by
        rw [dot_probePast, hr2]
        field_simp; try ring
      linarith)
  have hr_nonpos : r 0 ≤ 0 ∧ r 1 ≤ 0 := by
    by_contra hbad
    push_neg at hbad
    have hpos : 0 < r 0 ∨ 0 < r 1 := by
      rcases lt_or_ge 0 (r 0) with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (hbad h0)
    obtain ⟨t, ht, hhalf⟩ := witness_halfplane (r 0) (r 1) hpos
    let y : Vec3 := ![1, t, 0]
    have hy0 : y 0 = 1 := by simp [y]
    have hy1 : y 1 = t := by simp [y]
    have hy2 : y 2 = 0 := by simp [y]
    have hry : dot r y = r 0 + t * r 1 := by
      simp only [dot, hy0, hy1, hy2, hr2]; ring
    let M : ℝ := |dot (T.v a) y| + |dot (T.v b) y| + 1
    have hM : 0 < M := by positivity
    let δ : ℝ := min (α / (2 * M)) (β / (2 * M))
    have hδ : 0 < δ := lt_min (div_pos hα (by positivity)) (div_pos hβ (by positivity))
    let x : Vec3 := fun s => (basisVec 2) s + δ * y s
    have hx0 : x 0 = δ := by simp [x, hy0, basisVec]
    have hx1 : x 1 = δ * t := by simp [x, hy1, basisVec]
    have hx2 : x 2 = 1 := by simp [x, hy2, basisVec]
    have hxstd : x ∈ openCone (P.triangles i0) := by
      rw [mem_openCone_iff (P.equilateral i0)]
      intro m
      rcases hstd.1 m with hm | hm | hm
      · rw [hm, basis_coord, hx0]; exact hδ
      · rw [hm, basis_coord, hx1]; positivity
      · rw [hm, basis_coord, hx2]; norm_num
    have hle_a : |dot (T.v a) y| ≤ M := by
      have : |dot (T.v a) y| ≤ |dot (T.v a) y| + |dot (T.v b) y| + 1 := by
        linarith [abs_nonneg (dot (T.v b) y)]
      simpa [M] using this
    have hle_b : |dot (T.v b) y| ≤ M := by
      have : |dot (T.v b) y| ≤ |dot (T.v a) y| + |dot (T.v b) y| + 1 := by
        linarith [abs_nonneg (dot (T.v a) y)]
      simpa [M] using this
    have hcap_a : δ * |dot (T.v a) y| ≤ α / 2 :=
      half_budget (le_of_lt hα) hM (abs_nonneg _) hle_a (min_le_left _ _)
    have hcap_b : δ * |dot (T.v b) y| ≤ β / 2 :=
      half_budget (le_of_lt hβ) hM (abs_nonneg _) hle_b (min_le_right _ _)
    have hda : 0 < dot (T.v a) x := by
      have hid : dot (T.v a) x = α + δ * dot (T.v a) y := by
        simpa [x, hda0] using dot_lin (T.v a) (basisVec 2) y δ
      have hlow : α + δ * dot (T.v a) y ≥ α - δ * |dot (T.v a) y| := by
        nlinarith [neg_abs_le (dot (T.v a) y)]
      linarith [hα, hcap_a]
    have hdb : 0 < dot (T.v b) x := by
      have hid : dot (T.v b) x = β + δ * dot (T.v b) y := by
        simpa [x, hdb0] using dot_lin (T.v b) (basisVec 2) y δ
      have hlow : β + δ * dot (T.v b) y ≥ β - δ * |dot (T.v b) y| := by
        nlinarith [neg_abs_le (dot (T.v b) y)]
      linarith [hβ, hcap_b]
    have hdr : 0 < dot r x := by
      have hid : dot r x = δ * dot r y := by
        simpa [x, hr_orth] using dot_lin r (basisVec 2) y δ
      rw [hid, hry]
      positivity
    have hxT : x ∈ openCone T := by
      rw [mem_openCone_iff (P.equilateral i)]
      intro m
      rcases hcover m with hm | hm | hm
      · rw [hm]; exact hda
      · rw [hm]; exact hdb
      · rw [hm]; exact hdr
    have hdis := openCone_of_packing_disjoint P hine
    exact Set.disjoint_left.mp hdis hxT hxstd
  have hr1' : r 1 = 0 := le_antisymm hr_nonpos.2 hr1
  have hr0 : r 0 = -1 := by
    have hsq : r 0 * r 0 + r 1 * r 1 + r 2 * r 2 = 1 := by simpa [dot] using hrunit
    nlinarith [hr_nonpos.1, hr1', hr2]
  exact ⟨k, eq_negBasis0 hr0 hr1' hr2⟩

/-- Owner of the probe just outside the positive quadrant. -/
theorem past_e1_owner (P : EightTrianglePacking 0) (i0 : Fin 8)
    (hstd : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2)) :
    ∃ i, i ≠ i0 ∧
      (HasVertices (P.triangles i) (basisVec 2) (basisVec 1) (negBasis 0) ∨
        OnOpenEdge (P.triangles i) (basisVec 2) ∧
          ∃ k, (P.triangles i).v k = negBasis 0) := by
  obtain ⟨i, hi⟩ := frequent_probe P
  have hnot : ∀ n, probePast n ∉ closedCone (P.triangles i0) := by
    intro n hn
    rw [hasVertices_closedCone_std (P.equilateral i0) hstd] at hn
    exact not_le_of_gt (probePast_x_neg n) hn.1
  have hine : i ≠ i0 := by
    intro h
    subst h
    obtain ⟨n, _, hn⟩ := hi 0
    exact hnot n hn
  have hlim : ∀ k, 0 ≤ ((P.triangles i).v k) 2 := by
    intro k
    apply probe_limit_nonneg
    intro N
    obtain ⟨n, hn, hmem⟩ := hi N
    rw [mem_closedCone_iff (P.equilateral i)] at hmem
    exact ⟨n, hn, hmem k⟩
  have he2cone : basisVec 2 ∈ closedCone (P.triangles i) := by
    rw [mem_closedCone_iff (P.equilateral i)]
    intro k
    have hdot : 0 ≤ dot (basisVec 2) ((P.triangles i).v k) := by
      rw [basis_coord]; exact hlim k
    rw [dot_comm]; exact hdot
  have he2unit : dot (basisVec 2) (basisVec 2) = 1 := by simp [basisVec, dot]
  have he2open : basisVec 2 ∉ openCone (P.triangles i) := by
    obtain ⟨k0, hk0⟩ := hstd.2.2.2
    rw [← hk0]
    exact vertex_not_mem_openCone P i0 i k0
  rcases support_edge_or_vertex (P.equilateral i) he2cone he2unit he2open with hvert | hedge
  · refine ⟨i, hine, Or.inl ?_⟩
    rcases hvert with hk | hk | hk
    · have hleg := leg_of_e2 (P.equilateral i) (0 : Fin 3) hk.symm
      exact past_e1_vertex P i0 i hstd hine hk.symm hleg.1 hleg.2.1 hleg.2.2 hi
    · have hleg := leg_of_e2 (P.equilateral i) (1 : Fin 3) hk.symm
      exact past_e1_vertex P i0 i hstd hine hk.symm hleg.1 hleg.2.1 hleg.2.2 hi
    · have hleg := leg_of_e2 (P.equilateral i) (2 : Fin 3) hk.symm
      exact past_e1_vertex P i0 i hstd hine hk.symm hleg.1 hleg.2.1 hleg.2.2 hi
  · refine ⟨i, hine, Or.inr ⟨hedge, past_e1_edge P i0 i hstd hine hedge hi⟩⟩

lemma preimage_pull (F : ONBFrame) (v : Vec3) : preimage F (pullVertex F v) = v := by
  funext j
  have h := expand_onb F.q0 F.q1 F.q2 v F.h00 F.h11 F.h22 F.h01 F.h02 F.h12 j
  have h0 : (pullVertex F v) 0 = dot F.q0 v := by simp [pullVertex, Matrix.vecHead, Matrix.vecTail]
  have h1 : (pullVertex F v) 1 = dot F.q1 v := by simp [pullVertex, Matrix.vecHead, Matrix.vecTail]
  have h2 : (pullVertex F v) 2 = dot F.q2 v := by simp [pullVertex, Matrix.vecHead, Matrix.vecTail]
  simp only [preimage, h0, h1, h2, preimage_idx0, preimage_idx1, preimage_idx2]
  linarith

lemma preimage_lin (F : ONBFrame) (α β : ℝ) (u v : Vec3) :
    preimage F (fun s => α * u s + β * v s) =
      fun t => α * preimage F u t + β * preimage F v t := by
  funext t
  simp only [preimage, preimage_idx0, preimage_idx1, preimage_idx2]
  ring

lemma hasVertices_of_pull (F : ONBFrame) {T : SphericalTriangle} {a b c : Vec3}
    (h : HasVertices (pullTri F T) a b c) :
    HasVertices T (preimage F a) (preimage F b) (preimage F c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    rcases h.1 k with hk | hk | hk
    · left
      have hk' : pullVertex F (T.v k) = a := by simpa [pullTri] using hk
      rw [← preimage_pull F (T.v k), hk']
    · right; left
      have hk' : pullVertex F (T.v k) = b := by simpa [pullTri] using hk
      rw [← preimage_pull F (T.v k), hk']
    · right; right
      have hk' : pullVertex F (T.v k) = c := by simpa [pullTri] using hk
      rw [← preimage_pull F (T.v k), hk']
  · obtain ⟨k, hk⟩ := h.2.1
    have hk' : pullVertex F (T.v k) = a := by simpa [pullTri] using hk
    exact ⟨k, by rw [← preimage_pull F (T.v k), hk']⟩
  · obtain ⟨k, hk⟩ := h.2.2.1
    have hk' : pullVertex F (T.v k) = b := by simpa [pullTri] using hk
    exact ⟨k, by rw [← preimage_pull F (T.v k), hk']⟩
  · obtain ⟨k, hk⟩ := h.2.2.2
    have hk' : pullVertex F (T.v k) = c := by simpa [pullTri] using hk
    exact ⟨k, by rw [← preimage_pull F (T.v k), hk']⟩

lemma hasVertices_pull (F : ONBFrame) {T : SphericalTriangle} {a b c : Vec3}
    (h : HasVertices T a b c) :
    HasVertices (pullTri F T) (pullVertex F a) (pullVertex F b) (pullVertex F c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    rcases h.1 k with hk | hk | hk
    · left; simp [pullTri, hk]
    · right; left; simp [pullTri, hk]
    · right; right; simp [pullTri, hk]
  · obtain ⟨k, hk⟩ := h.2.1
    exact ⟨k, by simp [pullTri, hk]⟩
  · obtain ⟨k, hk⟩ := h.2.2.1
    exact ⟨k, by simp [pullTri, hk]⟩
  · obtain ⟨k, hk⟩ := h.2.2.2
    exact ⟨k, by simp [pullTri, hk]⟩

lemma onOpenEdge_of_pull (F : ONBFrame) {T : SphericalTriangle} {x : Vec3}
    (h : OnOpenEdge (pullTri F T) x) : OnOpenEdge T (preimage F x) := by
  obtain ⟨i, j, hij, α, β, hα, hβ, hsq, hcomb⟩ := h
  refine ⟨i, j, hij, α, β, hα, hβ, hsq, ?_⟩
  intro t
  have hx : x = fun s => α * (pullTri F T).v i s + β * (pullTri F T).v j s := funext hcomb
  have hlin := preimage_lin F α β ((pullTri F T).v i) ((pullTri F T).v j)
  have hpre : preimage F x = fun s => α * preimage F ((pullTri F T).v i) s +
      β * preimage F ((pullTri F T).v j) s := by rw [hx, hlin]
  have hi : preimage F ((pullTri F T).v i) = T.v i := by
    simpa [pullTri] using preimage_pull F (T.v i)
  have hj : preimage F ((pullTri F T).v j) = T.v j := by
    simpa [pullTri] using preimage_pull F (T.v j)
  have ht := congr_fun hpre t
  rw [hi, hj] at ht
  exact ht

lemma pull_basis (F : ONBFrame) :
    pullVertex F F.q0 = basisVec 0 ∧ pullVertex F F.q1 = basisVec 1 ∧
      pullVertex F F.q2 = basisVec 2 := by
  have h10 : dot F.q1 F.q0 = 0 := by rw [dot_comm]; exact F.h01
  have h20 : dot F.q2 F.q0 = 0 := by rw [dot_comm]; exact F.h02
  have h21 : dot F.q2 F.q1 = 0 := by rw [dot_comm]; exact F.h12
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i
    · simp [pullVertex, basisVec, Matrix.vecHead, Matrix.vecTail, F.h00]
    · simp [pullVertex, basisVec, Matrix.vecHead, Matrix.vecTail, h10]
    · simp [pullVertex, basisVec, Matrix.vecHead, Matrix.vecTail, h20]
  · ext i; fin_cases i
    · simp [pullVertex, basisVec, Matrix.vecHead, Matrix.vecTail, F.h01]
    · simp [pullVertex, basisVec, Matrix.vecHead, Matrix.vecTail, F.h11]
    · simp [pullVertex, basisVec, Matrix.vecHead, Matrix.vecTail]; exact h21
  · ext i; fin_cases i
    · simp [pullVertex, basisVec, Matrix.vecHead, Matrix.vecTail, F.h02]
    · simp [pullVertex, basisVec, Matrix.vecHead, Matrix.vecTail]; exact F.h12
    · simp [pullVertex, basisVec, Matrix.vecHead, Matrix.vecTail, F.h22]


end N8

end

end SphereTriangles
