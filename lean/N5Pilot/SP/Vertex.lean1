/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.SP.Basic
/-! Vertex exclusion from interior disjointness (stated with the sphere-packing definitions).

If two spherical triangles have disjoint open interiors, no vertex of one lies in the open interior of the other.
Proof: if `A.v i ∈ int B`, the points `A.v i + ε (A.v (i+1) + A.v (i+2))` (normalized) lie in `int A` for every
`ε > 0` and in `int B` for small `ε` (openness), contradicting disjointness.  No equilateral or radius
hypothesis is needed. -/
namespace SphereTriangles

lemma dot_self_nonneg_v (x : Vec3) : 0 ≤ dot x x := by
  unfold dot; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

lemma det3_cyc (a b c : Vec3) : det3 b c a = det3 a b c := by
  unfold det3 dot cross; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring

lemma dot_smul_right (n p : Vec3) (r : ℝ) : dot n (r • p) = r * dot n p := by
  unfold dot; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma dot_add_smul (n a b : Vec3) (e : ℝ) : dot n (a + e • b) = dot n a + e * dot n b := by
  unfold dot; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma dot_cross_self_l (a b : Vec3) : dot (cross a b) a = 0 := by
  unfold dot cross; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
lemma dot_cross_self_r (a b : Vec3) : dot (cross a b) b = 0 := by
  unfold dot cross; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring

/-- normalization: a nonzero vector scaled to the unit sphere keeps the signs of all linear forms. -/
lemma normalize_pos (p : Vec3) (n₀ : Vec3) (h₀ : dot n₀ p > 0) :
    ∃ r : ℝ, 0 < r ∧ dot (r • p) (r • p) = 1 := by
  have hpp : 0 < dot p p := by
    rcases lt_or_eq_of_le (dot_self_nonneg_v p) with h | h
    · exact h
    · exfalso
      have hz : ∀ c, p c = 0 := by
        unfold dot at h
        have a := mul_self_nonneg (p 0); have b := mul_self_nonneg (p 1); have e := mul_self_nonneg (p 2)
        have z0 : p 0 = 0 := mul_self_eq_zero.1 (by linarith)
        have z1 : p 1 = 0 := mul_self_eq_zero.1 (by linarith)
        have z2 : p 2 = 0 := mul_self_eq_zero.1 (by linarith)
        intro c; fin_cases c
        exacts [z0, z1, z2]
      have : dot n₀ p = 0 := by unfold dot; simp [hz]
      linarith
  refine ⟨1 / Real.sqrt (dot p p), by positivity, ?_⟩
  have e : dot ((1 / Real.sqrt (dot p p)) • p) ((1 / Real.sqrt (dot p p)) • p)
      = (1 / Real.sqrt (dot p p)) ^ 2 * dot p p := by
    unfold dot; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [e, div_pow, Real.sq_sqrt hpp.le]; field_simp

/-- core: from `u₀ ∈ int B` and `det(u₀,u₁,u₂) > 0`, a unit point in `int B` strictly inside the three
half-spaces of the triangle `(u₀, u₁, u₂)`. -/
lemma core_point (u₀ u₁ u₂ : Vec3) (hdet : det3 u₀ u₁ u₂ > 0) (B : SphericalTriangle)
    (hu : u₀ ∈ B.openInterior) :
    ∃ y ∈ B.openInterior, dot (cross u₁ u₂) y > 0 ∧ dot (cross u₂ u₀) y > 0 ∧ dot (cross u₀ u₁) y > 0 := by
  set a : Fin 3 → ℝ := fun k => dot (B.edgeNormal k) u₀
  set b : Fin 3 → ℝ := fun k => dot (B.edgeNormal k) (u₁ + u₂)
  have ha : ∀ k, 0 < a k := fun k => hu.2 k
  set amin := min (a 0) (min (a 1) (a 2))
  have hamin : 0 < amin := lt_min (ha 0) (lt_min (ha 1) (ha 2))
  have hle : ∀ k, amin ≤ a k := by
    intro k; fin_cases k
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  set S := |b 0| + |b 1| + |b 2| + 1
  have hS : 0 < S := by positivity
  set ε := amin / S
  have hε : 0 < ε := div_pos hamin hS
  have hbk : ∀ k, |b k| < S := by
    have n0 := abs_nonneg (b 0); have n1 := abs_nonneg (b 1); have n2 := abs_nonneg (b 2)
    have h0 : |b 0| < S := by simp only [S]; linarith
    have h1 : |b 1| < S := by simp only [S]; linarith
    have h2 : |b 2| < S := by simp only [S]; linarith
    intro k; fin_cases k
    exacts [h0, h1, h2]
  set p : Vec3 := u₀ + ε • (u₁ + u₂)
  have hB : ∀ k, dot (B.edgeNormal k) p > 0 := by
    intro k
    rw [dot_add_smul]
    have h1 : ε * |b k| < amin := by
      have : ε * |b k| < ε * S := mul_lt_mul_of_pos_left (hbk k) hε
      simpa [ε, div_mul_cancel₀ _ hS.ne'] using this
    have h2 : -(ε * |b k|) ≤ ε * b k := by
      have := neg_abs_le (b k); nlinarith
    show 0 < a k + ε * b k
    linarith [hle k]
  have hd1 : dot (cross u₁ u₂) p = det3 u₀ u₁ u₂ := by
    simp only [p, dot_add_smul]
    have e1 : dot (cross u₁ u₂) u₀ = det3 u₀ u₁ u₂ := by rw [← det3_cyc]; rfl
    have e2 : dot (cross u₁ u₂) (u₁ + u₂) = 0 := by
      unfold dot cross; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    rw [e1, e2]; ring
  have hd2 : dot (cross u₂ u₀) p = ε * det3 u₀ u₁ u₂ := by
    simp only [p, dot_add_smul]
    have e1 : dot (cross u₂ u₀) u₀ = 0 := dot_cross_self_r _ _
    have e2 : dot (cross u₂ u₀) (u₁ + u₂) = det3 u₀ u₁ u₂ := by
      unfold det3 dot cross; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    rw [e1, e2]; ring
  have hd3 : dot (cross u₀ u₁) p = ε * det3 u₀ u₁ u₂ := by
    simp only [p, dot_add_smul]
    have e1 : dot (cross u₀ u₁) u₀ = 0 := dot_cross_self_l _ _
    have e2 : dot (cross u₀ u₁) (u₁ + u₂) = det3 u₀ u₁ u₂ := by
      unfold det3 dot cross; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    rw [e1, e2]; ring
  have hp1 : dot (cross u₁ u₂) p > 0 := by rw [hd1]; exact hdet
  obtain ⟨r, hr, hunit⟩ := normalize_pos p _ hp1
  refine ⟨r • p, ⟨hunit, fun k => ?_⟩, ?_, ?_, ?_⟩
  · rw [dot_smul_right]; exact mul_pos hr (hB k)
  · rw [dot_smul_right]; exact mul_pos hr hp1
  · rw [dot_smul_right, hd2]; exact mul_pos hr (mul_pos hε hdet)
  · rw [dot_smul_right, hd3]; exact mul_pos hr (mul_pos hε hdet)

/-- **Vertex exclusion.** Interior-disjoint spherical triangles: no vertex of `A` lies in the open interior of `B`. -/
theorem vertex_not_mem_openInterior (A B : SphericalTriangle) (h : DisjointInteriors A B) (i : Fin 3) :
    A.v i ∉ B.openInterior := by
  intro hv
  have hA := A.pos_oriented
  rw [DisjointInteriors, Set.disjoint_left] at h
  fin_cases i
  · obtain ⟨y, hyB, h0, h1, h2⟩ := core_point (A.v 0) (A.v 1) (A.v 2) hA B hv
    exact h ⟨hyB.1, fun k => by fin_cases k <;> simpa⟩ hyB
  · have hd : det3 (A.v 1) (A.v 2) (A.v 0) > 0 := by rw [det3_cyc]; exact hA
    obtain ⟨y, hyB, h0, h1, h2⟩ := core_point (A.v 1) (A.v 2) (A.v 0) hd B hv
    exact h ⟨hyB.1, fun k => by fin_cases k <;> simpa⟩ hyB
  · have hd : det3 (A.v 2) (A.v 0) (A.v 1) > 0 := by rw [← det3_cyc]; exact hA
    obtain ⟨y, hyB, h0, h1, h2⟩ := core_point (A.v 2) (A.v 0) (A.v 1) hd B hv
    exact h ⟨hyB.1, fun k => by fin_cases k <;> simpa⟩ hyB

/-- the same in edge-normal form: some edge normal of `B` is `≤ 0` at each vertex of `A`. -/
theorem vertex_exclusion (A B : SphericalTriangle) (h : DisjointInteriors A B) (i : Fin 3) :
    ∃ k : Fin 3, dot (B.edgeNormal k) (A.v i) ≤ 0 := by
  by_contra hc; push_neg at hc
  exact vertex_not_mem_openInterior A B h i ⟨A.unit_vertices i, hc⟩

theorem FiveTrianglePacking.vertex_exclusion {c : ℝ} (P : FiveTrianglePacking c) (i j : Fin 5) (hij : i ≠ j)
    (p : Fin 3) : ∃ k : Fin 3, dot ((P.triangles j).edgeNormal k) ((P.triangles i).v p) ≤ 0 :=
  SphereTriangles.vertex_exclusion _ _ (P.pairwise_disjoint i j hij) p

#print axioms vertex_not_mem_openInterior
#print axioms FiveTrianglePacking.vertex_exclusion
end SphereTriangles
