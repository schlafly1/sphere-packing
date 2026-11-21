/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Once four upper octants are present, the opposite hemisphere is a twist about the same pole.
-/
module

public import SphereTriangles.N8Link
public meta import SphereTriangles.N8Link


@[expose] public section

namespace SphereTriangles

open SphericalTriangle

noncomputable section

namespace N8

def pullPack (F : ONBFrame) (P : EightTrianglePacking 0) : EightTrianglePacking 0 where
  triangles i := pullTri F (P.triangles i)
  equilateral i := pullTri_equilateral F (P.equilateral i)
  pairwise_disjoint := fun i j hij =>
    pullTri_disjoint F (P.equilateral i) (P.equilateral j) (P.pairwise_disjoint i j hij)

lemma basis_coord (i : Fin 3) (x : Vec3) : dot (basisVec i) x = x i := by
  rcases i with ⟨v, hv⟩
  interval_cases v <;> simp [basisVec, dot, Matrix.vecHead, Matrix.vecTail]

lemma hasVertices_closedCone_std {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (h : HasVertices T (basisVec 0) (basisVec 1) (basisVec 2)) (x : Vec3) :
    x ∈ closedCone T ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 := by
  rw [mem_closedCone_iff hT]
  constructor
  · intro hx
    have h0 : ∃ k, T.v k = basisVec 0 := h.2.1
    have h1 : ∃ k, T.v k = basisVec 1 := h.2.2.1
    have h2 : ∃ k, T.v k = basisVec 2 := h.2.2.2
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := h0
      simpa [hk, basis_coord] using hx k
    · obtain ⟨k, hk⟩ := h1
      simpa [hk, basis_coord] using hx k
    · obtain ⟨k, hk⟩ := h2
      simpa [hk, basis_coord] using hx k
  · intro ⟨hx0, hx1, hx2⟩ k
    rcases h.1 k with hk | hk | hk
    · simpa [hk, basis_coord] using hx0
    · simpa [hk, basis_coord] using hx1
    · simpa [hk, basis_coord] using hx2

/-- Sign patterns of the four upper octants, as `octV` with positive third bit. -/
lemma upper_sign (b0 b1 : Bool) (x : Vec3) :
    (0 ≤ sg b0 * x 0 ∧ 0 ≤ sg b1 * x 1 ∧ 0 ≤ x 2) →
      ∀ k, 0 ≤ dot (octV b0 b1 true k) x := by
  intro h k
  cases b0 <;> cases b1 <;> fin_cases k <;>
    simp [octV, sg, dot, Matrix.vecHead, Matrix.vecTail] at h ⊢ <;> linarith

lemma dot_e2_add (a y : Vec3) (ha2 : dot a (basisVec 2) = 0) (ε : ℝ) :
    dot a (basisVec 2 + ε • y) = ε * dot a y := by
  have h2 : a 2 = 0 := by
    have hcomm : dot (basisVec 2) a = 0 := by rw [dot_comm]; exact ha2
    rw [basis_coord] at hcomm
    exact hcomm
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have he0 : (basisVec 2) 0 = 0 := by simp [basisVec]
  have he1 : (basisVec 2) 1 = 0 := by simp [basisVec]
  have he2 : (basisVec 2) 2 = 1 := by simp [basisVec]
  rw [he0, he1, he2, h2]
  ring

/-- If a corner quadrant at `e₂` contains the directions `(-1/(n+1), 1, 0)` for arbitrarily
large `n` and is disjoint from the positive quadrant, its first leg is `e₁`. -/
lemma pin_partner (a : Vec3) (ha : dot a a = 1) (ha2 : a 2 = 0) (ha0 : a 0 ≤ 0)
    (hdir : ∀ N : ℕ, ∃ n, N ≤ n ∧
      0 ≤ -a 0 / ((n : ℝ) + 1) + a 1 ∧ 0 ≤ a 0 + a 1 / ((n : ℝ) + 1)) :
    a = basisVec 1 := by
  have h1 : 0 ≤ a 1 :=
    nonneg_of_arbitrarily_small (a 1) (-a 0) (by
      intro N
      obtain ⟨n, hn, h⟩ := hdir N
      refine ⟨n, hn, ?_⟩
      have : 0 ≤ -a 0 / ((n : ℝ) + 1) + a 1 := h.1
      simpa [div_eq_mul_inv, mul_comm, add_comm] using this)
  have h0 : 0 ≤ a 0 :=
    nonneg_of_arbitrarily_small (a 0) (a 1) (by
      intro N
      obtain ⟨n, hn, h⟩ := hdir N
      refine ⟨n, hn, ?_⟩
      have : 0 ≤ a 0 + a 1 / ((n : ℝ) + 1) := h.2
      simpa [div_eq_mul_inv, mul_comm] using this)
  have ha0' : a 0 = 0 := le_antisymm ha0 h0
  have ha1 : a 1 = 1 := by
    have : a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 1 := by
      simpa [dot] using ha
    nlinarith [ha0', ha2, h1]
  ext i
  rcases i with ⟨v, hv⟩
  interval_cases v
  · simp [basisVec, ha0']
  · simp [basisVec, ha1]
  · simp [basisVec, ha2]

end N8

end

end SphereTriangles
