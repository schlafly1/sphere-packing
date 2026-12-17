/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.Congr
import FourSqExact.Candidate

/-! # Four squares, exact optimality: the candidate is tight

Candidate squares 0 and 2 share a vertex (in fact an edge): `candVerts 0 3 = candVerts 2 0`.  If a family of
frames is congruent to the candidate at `R*`, the two corresponding squares share a vertex at `R*`.  At any
`R > R*` the squares grow strictly, so that vertex lies in both open interiors (`vert_mem_interior`) and the
family is not a packing (`candidate_tight`).  This was the field `tight` of `ExactFacts`.  Standard axioms
only. -/

namespace FourSqExact

open Real SphereTriangles SquaresN3 FourSquares Cand

/-- The inradius ratio is strictly increasing in `R`. -/
lemma shrink_ratio_strict {R R' : ℝ} (h0 : 0 < R') (hlt : R' < R) (h1 : R < π / 2) :
    sOf R' * tOf R < sOf R * tOf R' := by
  rw [sOf_eq, sOf_eq]
  have htan : tan R' < tan R := tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pi_pos]) h1 hlt
  have hs2 : (0 : ℝ) < √2 := sqrt_pos.2 (by norm_num)
  have hd : tan R' / √2 < tan R / √2 := div_lt_div_of_pos_right htan hs2
  have hp : 0 < tOf R' * tOf R := mul_pos (tOf_pos R') (tOf_pos R)
  nlinarith [mul_lt_mul_of_pos_left hd hp]

/-- The edge-normal values at a vertex of the same square with other parameters. -/
lemma dot_normal_vert (s _t s' t' a : ℝ) (A : RegSquare) (u : Vec3) (hu : u = A.e₁ ∨ u = A.e₂) (k : Fin 4) :
    dot (fun j => s * A.c j + a * u j) (vert s' t' A k) =
      (s * t' + a * s' * (if u = A.e₁ then sgn₁ k else sgn₂ k)) / √(1 + s' ^ 2) := by
  have a1 := A.hc; have a2 := A.h₁; have a3 := A.h₂; have a4 := A.hc₁; have a5 := A.hc₂
  have a6 := A.h₁₂
  have e1 := dot_comm' A.e₁ A.c; have e2 := dot_comm' A.e₂ A.c; have e3 := dot_comm' A.e₂ A.e₁
  have expand : dot (fun j => s * A.c j + a * u j) (vert s' t' A k) =
      (s * t' * dot A.c A.c + s * s' * (sgn₁ k * dot A.c A.e₁ + sgn₂ k * dot A.c A.e₂)
        + a * t' * dot u A.c + a * s' * (sgn₁ k * dot u A.e₁ + sgn₂ k * dot u A.e₂)) / √(1 + s' ^ 2) := by
    unfold vert dot; ring
  rw [expand]
  rcases hu with rfl | rfl
  · simp only [ite_true]; rw [a1, a4, a5, e1, a4, a2, a6]; ring
  · have hne : A.e₂ ≠ A.e₁ := by
      intro h; have := A.h₁₂; rw [← h, a3] at this; norm_num at this
    simp only [hne, ite_false]; rw [a1, a4, a5, e2, a5, e3, a6, a3]; ring

/-- A vertex at parameters `(s', t')` lies in the open interior at strictly larger parameters `(s, t)`. -/
lemma vert_mem_interior {s t s' t' : ℝ} (_hs : 0 < s) (_ht' : 0 < t') (hs' : 0 ≤ s') (ht : 0 ≤ t)
    (h : s' * t < s * t') (A : RegSquare) (k : Fin 4) : vert s' t' A k ∈ A.interior s t := by
  have hq : 0 < √(1 + s' ^ 2) := sqrt_pos.2 (by positivity)
  have hplus : 0 < s * t' + t * s' := by nlinarith [mul_nonneg ht hs']
  have hminus : 0 < s * t' - t * s' := by nlinarith
  have k1 := sgn₁_sq k; have k2 := sgn₂_sq k
  have hk1 : sgn₁ k = 1 ∨ sgn₁ k = -1 := by fin_cases k <;> simp [sgn₁]
  have hk2 : sgn₂ k = 1 ∨ sgn₂ k = -1 := by fin_cases k <;> simp [sgn₂]
  have hne : A.e₂ ≠ A.e₁ := by
    intro h; have := A.h₁₂; rw [← h, A.h₂] at this; norm_num at this
  intro m
  match m with
  | 0 =>
    rw [normal_0, dot_normal_vert s t s' t' t A A.e₁ (Or.inl rfl)]; simp only [ite_true]
    apply div_pos _ hq; rcases hk1 with h1 | h1 <;> rw [h1] <;> nlinarith
  | 1 =>
    rw [normal_1, dot_normal_vert s t s' t' (-t) A A.e₁ (Or.inl rfl)]; simp only [ite_true]
    apply div_pos _ hq; rcases hk1 with h1 | h1 <;> rw [h1] <;> nlinarith
  | 2 =>
    rw [normal_2, dot_normal_vert s t s' t' t A A.e₂ (Or.inr rfl)]; simp only [hne, ite_false]
    apply div_pos _ hq; rcases hk2 with h1 | h1 <;> rw [h1] <;> nlinarith
  | 3 =>
    rw [normal_3, dot_normal_vert s t s' t' (-t) A A.e₂ (Or.inr rfl)]; simp only [hne, ite_false]
    apply div_pos _ hq; rcases hk2 with h1 | h1 <;> rw [h1] <;> nlinarith

/-- Candidate squares 0 and 2 share a vertex. -/
lemma candVerts_shared : candVerts 0 3 = candVerts 2 0 := by
  funext j; fin_cases j <;> simp [candVerts, Cand.flip, V0]

/-- **The candidate is tight.**  Frames congruent to the candidate at `R*` do not form a packing at any
    larger circumradius. -/
theorem candidate_tight {R : ℝ} (hR : Rstar < R) (hR1 : R < π / 2) (Q : Fin 4 → RegSquare)
    (hQ : Packing4At R Q) : ¬ CongruentToVerts (sOf Rstar) (tOf Rstar) Q candVerts := by
  rintro ⟨L, hL, σ, τ, hV⟩
  set i := σ.symm 0 with hi
  set j := σ.symm 2 with hj
  have hij : i ≠ j := by
    intro h
    have := congrArg σ h
    simp [hi, hj] at this
  have h1 := hV i ((τ i).symm 3)
  have h2 := hV j ((τ j).symm 0)
  simp only [hi, hj, Equiv.apply_symm_apply] at h1 h2
  have heq := map_injective hL (h1.symm.trans (candVerts_shared.trans h2))
  have hstrict := shrink_ratio_strict Rstar_pos hR hR1
  have hsR := sOf_pos (Rstar_pos.trans hR) hR1
  have hmem := fun (A : RegSquare) (k : Fin 4) => vert_mem_interior hsR (tOf_pos Rstar)
    (sOf_pos Rstar_pos Rstar_lt_pi_div_two).le (tOf_pos R).le hstrict A k
  apply hQ i j hij _ (hmem (Q i) ((τ i).symm 3))
  rw [heq]; exact hmem (Q j) ((τ j).symm 0)

end FourSqExact
