/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Link of a vertex in an optimal eight-triangle packing, and the passage from a pole to a
twisted octahedron.
-/
module

public import SphereTriangles.N8ClassProof
public meta import SphereTriangles.N8ClassProof


@[expose] public section

namespace SphereTriangles

open SphericalTriangle

noncomputable section

namespace N8

/-! ### Pigeonhole and open edges -/

lemma pigeon8 (f : ℕ → Fin 8) : ∃ i, ∀ N, ∃ n, N ≤ n ∧ f n = i := by
  by_contra h
  push_neg at h
  choose N hN using h
  classical
  let M : ℕ := Finset.sup Finset.univ N
  have hM : ∀ i, N i ≤ M := fun i => Finset.le_sup (Finset.mem_univ i)
  exact absurd rfl (hN (f M) M (hM (f M)))

def OnOpenEdge (T : SphericalTriangle) (x : Vec3) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α ^ 2 + β ^ 2 = 1 ∧
    ∀ t, x t = α * (T.v i) t + β * (T.v j) t

def HasVertices (T : SphericalTriangle) (a b c : Vec3) : Prop :=
  (∀ k, T.v k = a ∨ T.v k = b ∨ T.v k = c) ∧
  (∃ k, T.v k = a) ∧ (∃ k, T.v k = b) ∧ (∃ k, T.v k = c)

lemma hasVertices_symm_ab {T : SphericalTriangle} {a b c : Vec3}
    (h : HasVertices T a b c) : HasVertices T b a c := by
  refine ⟨?_, h.2.2.1, h.2.1, h.2.2.2⟩
  intro k
  rcases h.1 k with h | h | h <;> simp [h]

lemma hasVertices_cycle {T : SphericalTriangle} {a b c : Vec3}
    (h : HasVertices T a b c) : HasVertices T b c a := by
  refine ⟨?_, h.2.2.1, h.2.2.2, h.2.1⟩
  intro k
  rcases h.1 k with h | h | h <;> simp [h]

lemma eq_vertex_of_coords {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    {x : Vec3} (h0 : dot (T.v 0) x = 0) (h1 : dot (T.v 1) x = 0) (h2 : dot (T.v 2) x = 1) :
    x = T.v 2 := by
  funext t
  have ht := congr_fun (coords_recompose hT x) t
  rw [h0, h1, h2] at ht
  simp at ht
  exact ht

lemma eq_vertex0_of_coords {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    {x : Vec3} (h0 : dot (T.v 0) x = 1) (h1 : dot (T.v 1) x = 0) (h2 : dot (T.v 2) x = 0) :
    x = T.v 0 := by
  funext t
  have ht := congr_fun (coords_recompose hT x) t
  rw [h0, h1, h2] at ht
  simp at ht
  exact ht

lemma eq_vertex1_of_coords {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    {x : Vec3} (h0 : dot (T.v 0) x = 0) (h1 : dot (T.v 1) x = 1) (h2 : dot (T.v 2) x = 0) :
    x = T.v 1 := by
  funext t
  have ht := congr_fun (coords_recompose hT x) t
  rw [h0, h1, h2] at ht
  simp at ht
  exact ht

lemma support_edge_or_vertex {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    {x : Vec3} (hx : x ∈ closedCone T) (hunit : dot x x = 1)
    (hnot : x ∉ openCone T) :
    (x = T.v 0 ∨ x = T.v 1 ∨ x = T.v 2) ∨ OnOpenEdge T x := by
  rw [mem_closedCone_iff hT] at hx
  rw [mem_openCone_iff hT] at hnot
  push_neg at hnot
  have hn := norm_from_coords hT x
  rw [hunit] at hn
  set c0 := dot (T.v 0) x
  set c1 := dot (T.v 1) x
  set c2 := dot (T.v 2) x
  have n0 : 0 ≤ c0 := hx 0
  have n1 : 0 ≤ c1 := hx 1
  have n2 : 0 ≤ c2 := hx 2
  have hsq : c0 ^ 2 + c1 ^ 2 + c2 ^ 2 = 1 := by
    simpa [c0, c1, c2] using hn.symm
  by_cases z0 : c0 = 0 <;> by_cases z1 : c1 = 0 <;> by_cases z2 : c2 = 0
  · exfalso; nlinarith
  · left; right; right
    have : c2 = 1 := by nlinarith
    exact eq_vertex_of_coords hT z0 z1 this
  · left; right; left
    have hc1 : c1 = 1 := by nlinarith
    exact eq_vertex1_of_coords hT z0 hc1 z2
  · right
    have hp1 : 0 < c1 := lt_of_le_of_ne n1 (Ne.symm z1)
    have hp2 : 0 < c2 := lt_of_le_of_ne n2 (Ne.symm z2)
    refine ⟨1, 2, by decide, c1, c2, hp1, hp2, ?_, ?_⟩
    · nlinarith
    · intro t
      have ht := congr_fun (coords_recompose hT x) t
      rw [show dot (T.v 0) x = c0 from rfl, show dot (T.v 1) x = c1 from rfl,
        show dot (T.v 2) x = c2 from rfl, z0] at ht
      simpa [mul_comm] using ht
  · left; left
    have hc0 : c0 = 1 := by nlinarith
    exact eq_vertex0_of_coords hT hc0 z1 z2
  · right
    have hp0 : 0 < c0 := lt_of_le_of_ne n0 (Ne.symm z0)
    have hp2 : 0 < c2 := lt_of_le_of_ne n2 (Ne.symm z2)
    refine ⟨0, 2, by decide, c0, c2, hp0, hp2, ?_, ?_⟩
    · nlinarith
    · intro t
      have ht := congr_fun (coords_recompose hT x) t
      rw [show dot (T.v 0) x = c0 from rfl, show dot (T.v 1) x = c1 from rfl,
        show dot (T.v 2) x = c2 from rfl, z1] at ht
      --  c0 * v0 + 0 * v1 + c2 * v2
      have : x t = c0 * T.v 0 t + c2 * T.v 2 t := by nlinarith
      simpa [mul_comm] using this
  · right
    have hp0 : 0 < c0 := lt_of_le_of_ne n0 (Ne.symm z0)
    have hp1 : 0 < c1 := lt_of_le_of_ne n1 (Ne.symm z1)
    refine ⟨0, 1, by decide, c0, c1, hp0, hp1, ?_, ?_⟩
    · nlinarith
    · intro t
      have ht := congr_fun (coords_recompose hT x) t
      rw [show dot (T.v 0) x = c0 from rfl, show dot (T.v 1) x = c1 from rfl,
        show dot (T.v 2) x = c2 from rfl, z2] at ht
      have : x t = c0 * T.v 0 t + c1 * T.v 1 t := by nlinarith
      simpa [mul_comm] using this
  · exfalso
    obtain ⟨k, hk⟩ := hnot
    rcases k with ⟨v, hv⟩
    interval_cases v
    · have e : (⟨0, hv⟩ : Fin 3) = 0 := Fin.ext (by simp)
      rw [e] at hk
      linarith [lt_of_le_of_ne n0 (Ne.symm z0)]
    · have e : (⟨1, hv⟩ : Fin 3) = 1 := Fin.ext (by simp)
      rw [e] at hk
      linarith [lt_of_le_of_ne n1 (Ne.symm z1)]
    · have e : (⟨2, hv⟩ : Fin 3) = 2 := Fin.ext (by simp)
      rw [e] at hk
      linarith [lt_of_le_of_ne n2 (Ne.symm z2)]

/-! ### Sectors around a vertex -/

lemma nonneg_of_small (a b : ℝ) (h : ∀ ε : ℝ, 0 < ε → 0 ≤ a + ε * b) : 0 ≤ a := by
  by_contra ha
  push_neg at ha
  let ε : ℝ := -a / (2 * (|b| + 1))
  have hε : 0 < ε := by
    have : 0 < -a := by linarith
    positivity
  have hup : ε * b ≤ ε * |b| := by
    nlinarith [le_abs_self b, hε]
  have hbound : ε * |b| ≤ -a / 2 := by
    unfold ε
    have hden : 0 < 2 * (|b| + 1) := by positivity
    rw [div_mul_eq_mul_div]
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg b]
  have hsum : a + ε * b ≤ a / 2 := by nlinarith [hup, hbound]
  have := h ε hε
  linarith [hsum, ha]

lemma nonneg_of_arbitrarily_small (a b : ℝ)
    (h : ∀ N : ℕ, ∃ n, N ≤ n ∧ 0 ≤ a + (1 / ((n : ℝ) + 1)) * b) : 0 ≤ a := by
  by_contra ha
  push_neg at ha
  let ε0 : ℝ := -a / (2 * (|b| + 1))
  have hε0 : 0 < ε0 := by
    have : 0 < -a := by linarith
    positivity
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε0
  obtain ⟨n, hnN, hn⟩ := h N
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδdef
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ 1 / ((N : ℝ) + 1) := by
    unfold δ
    apply one_div_le_one_div_of_le
    · positivity
    · exact_mod_cast (Nat.succ_le_succ hnN)
  have hδlt : δ < ε0 := lt_of_le_of_lt hδle hN
  have hup : δ * b ≤ δ * |b| := by nlinarith [le_abs_self b, hδpos]
  have hcap : δ * |b| < -a / 2 := by
    have hden : 0 < 2 * (|b| + 1) := by positivity
    have hεabs : ε0 * |b| ≤ -a / 2 := by
      unfold ε0
      rw [div_mul_eq_mul_div]
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg b]
    nlinarith [hδlt, abs_nonneg b]
  have hsum : a + δ * b < a / 2 := by nlinarith [hup, hcap]
  linarith [hn, hsum, ha]

lemma cross_octant_01 {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0) :
    cross (T.v 0) (T.v 1) = T.v 2 := by
  apply eq_of_sub_norm_zero
  have hn := cross_norm_sq (T.v 0) (T.v 1)
  rw [T.unit_vertices 0, T.unit_vertices 1, orth_off hT (by decide : (0 : Fin 3) ≠ 1)] at hn
  have hd : dot (cross (T.v 0) (T.v 1)) (T.v 2) = 1 := by
    simpa [dot_cross_third] using octant_det_eq_one hT
  rw [dot_sub_self, hn, T.unit_vertices 2, hd]
  ring

lemma cross_octant_12 {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0) :
    cross (T.v 1) (T.v 2) = T.v 0 := by
  apply eq_of_sub_norm_zero
  have hn := cross_norm_sq (T.v 1) (T.v 2)
  rw [T.unit_vertices 1, T.unit_vertices 2, orth_off hT (by decide : (1 : Fin 3) ≠ 2)] at hn
  have hd : dot (cross (T.v 1) (T.v 2)) (T.v 0) = 1 := by
    have hdet := octant_det_eq_one hT
    have hc : det3 (T.v 1) (T.v 2) (T.v 0) = det3 (T.v 0) (T.v 1) (T.v 2) := by
      rw [det3_cycle, det3_cycle]
    simpa [dot_cross_third, hc] using hdet
  rw [dot_sub_self, hn, T.unit_vertices 0, hd]
  ring

lemma cross_octant_20 {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0) :
    cross (T.v 2) (T.v 0) = T.v 1 := by
  apply eq_of_sub_norm_zero
  have hn := cross_norm_sq (T.v 2) (T.v 0)
  rw [T.unit_vertices 2, T.unit_vertices 0, orth_off hT (by decide : (2 : Fin 3) ≠ 0)] at hn
  have hd : dot (cross (T.v 2) (T.v 0)) (T.v 1) = 1 := by
    have hdet := octant_det_eq_one hT
    have hc : det3 (T.v 0) (T.v 1) (T.v 2) = det3 (T.v 2) (T.v 0) (T.v 1) := by
      rw [det3_cycle, det3_cycle]
    simpa [dot_cross_third, hc] using hdet
  rw [dot_sub_self, hn, T.unit_vertices 1, hd]
  ring

/-- Some triangle contains `w + ε y` for a sequence of arbitrarily small `ε > 0`. -/
lemma frequent_cone (P : EightTrianglePacking 0) (w y : Vec3) :
    ∃ i, ∀ N : ℕ, ∃ n, N ≤ n ∧
      w + (1 / ((n : ℝ) + 1)) • y ∈ closedCone (P.triangles i) := by
  choose f hf using fun n : ℕ => closedCone_cover P (w + (1 / ((n : ℝ) + 1)) • y)
  obtain ⟨i, hi⟩ := pigeon8 f
  refine ⟨i, ?_⟩
  intro N
  obtain ⟨n, hn, hn'⟩ := hi N
  exact ⟨n, hn, by simpa [hn'] using hf n⟩

lemma frequent_dot_nonneg (P : EightTrianglePacking 0) {i : Fin 8} {w y v : Vec3}
    (h : ∀ N : ℕ, ∃ n, N ≤ n ∧
      w + (1 / ((n : ℝ) + 1)) • y ∈ closedCone (P.triangles i))
    (hv : ∃ k, (P.triangles i).v k = v) : 0 ≤ dot v w := by
  obtain ⟨k, hk⟩ := hv
  apply nonneg_of_arbitrarily_small (dot v w) (dot v y)
  intro N
  obtain ⟨n, hn, hmem⟩ := h N
  rw [mem_closedCone_iff (P.equilateral i)] at hmem
  refine ⟨n, hn, ?_⟩
  have hd := hmem k
  rw [hk] at hd
  have hdot : dot v (w + (1 / ((n : ℝ) + 1)) • y) =
      dot v w + (1 / ((n : ℝ) + 1)) * dot v y := by
    simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact hdot ▸ hd

lemma frequent_tangent_nonneg (P : EightTrianglePacking 0) {i : Fin 8} {w y v : Vec3}
    (h : ∀ N : ℕ, ∃ n, N ≤ n ∧
      w + (1 / ((n : ℝ) + 1)) • y ∈ closedCone (P.triangles i))
    (hv : ∃ k, (P.triangles i).v k = v) (horth : dot v w = 0) : 0 ≤ dot v y := by
  obtain ⟨k, hk⟩ := hv
  obtain ⟨n, _, hmem⟩ := h 0
  rw [mem_closedCone_iff (P.equilateral i)] at hmem
  have hd := hmem k
  rw [hk] at hd
  have hdot : dot v (w + (1 / ((n : ℝ) + 1)) • y) =
      dot v w + (1 / ((n : ℝ) + 1)) * dot v y := by
    simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [horth] at hdot
  rw [hdot] at hd
  have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  nlinarith

end N8

end

end SphereTriangles
