/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.Basic

/-! # Four squares, exact optimality: congruences

A map `L : ℝ³ → ℝ³` preserving the dot product is linear (`map_lin3`) and injective (`map_injective`), and
has an adjoint `adj L` with `n · adj L x = L n · x` (`dot_adj`).  From these:

* `isPacking4_of_frameCongruent`: frame congruence preserves packings, at every `(s, t)`;
* `congruentToVerts_of_frameCongruent`: vertex congruence pulls back along frame congruence.

These were the field `congr` of `ExactFacts`.  Everything here is proved (standard axioms only). -/

namespace FourSqExact

open Real SphereTriangles SquaresN3 FourSquares

section Iso

variable {L : Vec3 → Vec3} (hL : ∀ u w, dot (L u) (L w) = dot u w)
include hL

omit hL in
lemma sum_sq_eq_zero {D : Vec3} (h : dot D D = 0) : D = 0 := by
  unfold dot at h
  have h0 := mul_self_nonneg (D 0); have h1 := mul_self_nonneg (D 1); have h2 := mul_self_nonneg (D 2)
  funext j
  fin_cases j <;> simp <;> nlinarith

/-- A dot-preserving map is linear (three-term form). -/
lemma map_lin3 (a b c : ℝ) (u v w : Vec3) :
    L (fun j => a * u j + b * v j + c * w j) = fun j => a * L u j + b * L v j + c * L w j := by
  set x : Vec3 := fun j => a * u j + b * v j + c * w j with hx
  have hD : dot (fun j => L x j - (a * L u j + b * L v j + c * L w j))
      (fun j => L x j - (a * L u j + b * L v j + c * L w j)) = 0 := by
    have e : dot (fun j => L x j - (a * L u j + b * L v j + c * L w j))
        (fun j => L x j - (a * L u j + b * L v j + c * L w j)) =
        dot (L x) (L x) - 2 * a * dot (L x) (L u) - 2 * b * dot (L x) (L v) - 2 * c * dot (L x) (L w)
        + a ^ 2 * dot (L u) (L u) + b ^ 2 * dot (L v) (L v) + c ^ 2 * dot (L w) (L w)
        + 2 * a * b * dot (L u) (L v) + 2 * a * c * dot (L u) (L w) + 2 * b * c * dot (L v) (L w) := by
      unfold dot; ring
    rw [e]; simp only [hL]
    simp only [hx, dot]; ring
  have := sum_sq_eq_zero hD
  funext j
  have hj := congrFun this j
  simp only [Pi.zero_apply] at hj
  linarith

/-- A dot-preserving map is linear (two-term form). -/
lemma map_lin2 (a b : ℝ) (u v : Vec3) :
    L (fun j => a * u j + b * v j) = fun j => a * L u j + b * L v j := by
  have := map_lin3 hL a b 0 u v v
  simp only [zero_mul, add_zero] at this
  exact this

/-- A dot-preserving map is injective. -/
lemma map_injective {u w : Vec3} (h : L u = L w) : u = w := by
  have hD : dot (fun j => u j - w j) (fun j => u j - w j) = 0 := by
    have e : dot (fun j => u j - w j) (fun j => u j - w j) =
        dot (L u) (L u) - 2 * dot (L u) (L w) + dot (L w) (L w) := by
      simp only [hL]; unfold dot; ring
    rw [e, h]; unfold dot; ring
  have := sum_sq_eq_zero hD
  funext j
  have hj := congrFun this j
  simp only [Pi.zero_apply] at hj
  linarith

omit hL in
/-- The standard basis. -/
def stdE : Fin 3 → Vec3 := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

omit hL in
/-- The adjoint of `L` (with respect to `dot`). -/
def adj (L : Vec3 → Vec3) (x : Vec3) : Vec3 := fun j => dot x (L (stdE j))

lemma dot_adj (n x : Vec3) : dot n (adj L x) = dot (L n) x := by
  have hn : n = fun j => n 0 * stdE 0 j + n 1 * stdE 1 j + n 2 * stdE 2 j := by
    funext j; fin_cases j <;> simp [stdE]
  conv_rhs => rw [hn, map_lin3 hL]
  unfold adj dot; ring

/-- `adj L` is a left inverse of `L`. -/
lemma adj_map (v : Vec3) : adj L (L v) = v := by
  funext j
  unfold adj
  rw [hL]
  fin_cases j <;> simp [dot, stdE]

end Iso

lemma dot_smul_left (ε : ℝ) (u x : Vec3) : dot (fun j => ε * u j) x = ε * dot u x := by
  unfold dot; ring

/-- The interior of `B` pulls back into the interior of `A` under `adj L`. -/
lemma interior_pull {L : Vec3 → Vec3} (hL : ∀ u w, dot (L u) (L w) = dot u w) {A B : RegSquare}
    (h : SameSquare L A B) {s t : ℝ} {x : Vec3} (hx : x ∈ B.interior s t) :
    adj L x ∈ A.interior s t := by
  obtain ⟨hc, ε₁, ε₂, h1, h2, hcase⟩ := h
  have hx' : ∀ k, 0 < dot (B.normal s t k) x := hx
  have k0 := hx' 0; have k1 := hx' 1; have k2 := hx' 2; have k3 := hx' 3
  simp only [normal_0, normal_1, normal_2, normal_3, dot_lin, hc] at k0 k1 k2 k3
  have hA : ∀ (a : ℝ) (u : Vec3), dot (fun j => s * A.c j + a * u j) (adj L x) =
      s * dot (L A.c) x + a * dot (L u) x := by
    intro a u; rw [dot_lin, dot_adj hL, dot_adj hL]
  show ∀ k, 0 < dot (A.normal s t k) (adj L x)
  rcases hcase with ⟨he1, he2⟩ | ⟨he1, he2⟩ <;>
  · simp only [he1, he2, dot_smul_left] at k0 k1 k2 k3
    intro k
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    · match k with
      | 0 => rw [normal_0, hA]; linarith
      | 1 => rw [normal_1, hA]; linarith
      | 2 => rw [normal_2, hA]; linarith
      | 3 => rw [normal_3, hA]; linarith

/-- **Frame congruence preserves packings.** -/
theorem isPacking4_of_frameCongruent {s t : ℝ} {Q Q' : Fin 4 → RegSquare}
    (hc : FrameCongruent Q Q') (hQ : IsPacking4 s t Q) : IsPacking4 s t Q' := by
  obtain ⟨L, hL, σ, hS⟩ := hc
  intro i j hij x hi hj
  have hSi := hS (σ.symm i); have hSj := hS (σ.symm j)
  rw [Equiv.apply_symm_apply] at hSi hSj
  exact hQ (σ.symm i) (σ.symm j) (fun h => hij (σ.symm.injective h)) (adj L x)
    (interior_pull hL hSi hi) (interior_pull hL hSj hj)

/-- A vertex permutation given by a list (bijectivity by `decide`). -/
noncomputable def permOf (f : Fin 4 → Fin 4) (hf : Function.Bijective f) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective f hf

/-- The vertices of `A` go to the vertices of `B`, up to a permutation. -/
lemma vert_map {L : Vec3 → Vec3} (hL : ∀ u w, dot (L u) (L w) = dot u w) {A B : RegSquare}
    (h : SameSquare L A B) (s t : ℝ) :
    ∃ p : Equiv.Perm (Fin 4), ∀ k, L (vert s t A k) = vert s t B (p k) := by
  obtain ⟨hc, ε₁, ε₂, h1, h2, hcase⟩ := h
  have hv : ∀ k, vert s t A k = fun j => (t / √(1 + s ^ 2)) * A.c j
      + (s * sgn₁ k / √(1 + s ^ 2)) * A.e₁ j + (s * sgn₂ k / √(1 + s ^ 2)) * A.e₂ j := by
    intro k; funext j; unfold vert; ring
  have hLv : ∀ k, L (vert s t A k) = fun j => (t / √(1 + s ^ 2)) * B.c j
      + (s * sgn₁ k / √(1 + s ^ 2)) * L A.e₁ j + (s * sgn₂ k / √(1 + s ^ 2)) * L A.e₂ j := by
    intro k; rw [hv, map_lin3 hL, hc]
  rcases hcase with ⟨he1, he2⟩ | ⟨he1, he2⟩
  · have hL1 : L A.e₁ = fun j => ε₁ * B.e₁ j := by
      funext j; rw [he1]; rcases h1 with rfl | rfl <;> ring
    have hL2 : L A.e₂ = fun j => ε₂ * B.e₂ j := by
      funext j; rw [he2]; rcases h2 with rfl | rfl <;> ring
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · refine ⟨permOf ![0, 1, 2, 3] (by decide), fun k => ?_⟩
      rw [hLv, hL1, hL2]; funext j; fin_cases k <;> simp [permOf, vert, sgn₁, sgn₂] <;> ring
    · refine ⟨permOf ![3, 2, 1, 0] (by decide), fun k => ?_⟩
      rw [hLv, hL1, hL2]; funext j; fin_cases k <;> simp [permOf, vert, sgn₁, sgn₂] <;> ring
    · refine ⟨permOf ![1, 0, 3, 2] (by decide), fun k => ?_⟩
      rw [hLv, hL1, hL2]; funext j; fin_cases k <;> simp [permOf, vert, sgn₁, sgn₂] <;> ring
    · refine ⟨permOf ![2, 3, 0, 1] (by decide), fun k => ?_⟩
      rw [hLv, hL1, hL2]; funext j; fin_cases k <;> simp [permOf, vert, sgn₁, sgn₂] <;> ring
  · have hL1 : L A.e₁ = fun j => ε₂ * B.e₂ j := by
      funext j; rw [he2]; rcases h2 with rfl | rfl <;> ring
    have hL2 : L A.e₂ = fun j => ε₁ * B.e₁ j := by
      funext j; rw [he1]; rcases h1 with rfl | rfl <;> ring
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · refine ⟨permOf ![0, 3, 2, 1] (by decide), fun k => ?_⟩
      rw [hLv, hL1, hL2]; funext j; fin_cases k <;> simp [permOf, vert, sgn₁, sgn₂] <;> ring
    · refine ⟨permOf ![3, 0, 1, 2] (by decide), fun k => ?_⟩
      rw [hLv, hL1, hL2]; funext j; fin_cases k <;> simp [permOf, vert, sgn₁, sgn₂] <;> ring
    · refine ⟨permOf ![1, 2, 3, 0] (by decide), fun k => ?_⟩
      rw [hLv, hL1, hL2]; funext j; fin_cases k <;> simp [permOf, vert, sgn₁, sgn₂] <;> ring
    · refine ⟨permOf ![2, 1, 0, 3] (by decide), fun k => ?_⟩
      rw [hLv, hL1, hL2]; funext j; fin_cases k <;> simp [permOf, vert, sgn₁, sgn₂] <;> ring

/-- **Vertex congruence pulls back along frame congruence.** -/
theorem congruentToVerts_of_frameCongruent {s t : ℝ} {Q Q' : Fin 4 → RegSquare}
    {V : Fin 4 → Fin 4 → Vec3} (hc : FrameCongruent Q Q') (hV : CongruentToVerts s t Q' V) :
    CongruentToVerts s t Q V := by
  obtain ⟨L, hL, σ, hS⟩ := hc
  obtain ⟨L', hL', σ', τ', hV'⟩ := hV
  choose p hp using fun i => vert_map hL (hS i) s t
  refine ⟨L' ∘ L, fun u w => by simp only [Function.comp, hL', hL], σ.trans σ',
    fun i => (p i).trans (τ' (σ i)), fun i k => ?_⟩
  simp only [Equiv.trans_apply, Function.comp]
  rw [hV' (σ i) (p i k), hp i k]

end FourSqExact
