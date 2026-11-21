/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Five congruent regular spherical squares.

  Five unit vectors in `ℝ³` cannot have every pairwise inner product strictly negative
  (the case N = 5 of the Tammes problem in its elementary form: five points on S² cannot be
  pairwise more than 90° apart). With the inscribed-cap bound of `SquaresN3` this gives
  `t² ≥ 1/2`, i.e. `cos² R ≥ 1/3`, and five faces of the cube attain it.
-/
module

public import SphereTriangles.SquaresN6
public meta import SphereTriangles.SquaresN6


@[expose] public section

namespace SphereTriangles
namespace SquaresN5

open SquaresN3 SquaresN6

/-- `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 3` inside `Fin 4`. -/
def emb3f (i : Fin 3) : Fin 4 := Fin.succ i

lemma emb3f_injective : Function.Injective emb3f := Fin.succ_injective 3

lemma emb3f_ne_zero (i : Fin 3) : emb3f i ≠ 0 := Fin.succ_ne_zero i

/-- Five unit vectors in `ℝ³` cannot have every pairwise inner product strictly negative. -/
theorem no_five_pairwise_neg (c : Fin 5 → Vec3)
    (hunit : ∀ i, dot (c i) (c i) = 1)
    (hneg : ∀ i j, i ≠ j → dot (c i) (c j) < 0) : False := by
  let n := c 0
  have hn : dot n n = 1 := hunit 0
  let p : Fin 4 → Vec3 := fun i => projOrth n (c i.succ)
  have hp_neg : ∀ i j, i ≠ j → dot (p i) (p j) < 0 := by
    intro i j hij
    have h := projOrth_dot n (c i.succ) (c j.succ) hn
    have hdi : dot n (c i.succ) < 0 := hneg 0 i.succ (Fin.succ_ne_zero i).symm
    have hdj : dot n (c j.succ) < 0 := hneg 0 j.succ (Fin.succ_ne_zero j).symm
    have hij' : dot (c i.succ) (c j.succ) < 0 := hneg _ _ (by
      intro h; exact hij (Fin.succ_injective 4 h))
    have hprod : 0 < dot n (c i.succ) * dot n (c j.succ) := mul_pos_of_neg_of_neg hdi hdj
    rw [h]; linarith
  have hp_nz : ∀ i : Fin 4, projOrth n (c i.succ) ≠ fun _ => 0 := by
    intro i hz
    have hself := projOrth_self n (c i.succ) hn
    rw [hz] at hself
    have hzero : dot (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) = 0 := by unfold dot; ring_nf
    rw [hzero] at hself
    have hsq : (dot n (c i.succ)) ^ 2 = 1 := by
      have := hunit i.succ; linarith
    have hdot : dot n (c i.succ) = -1 := by
      have hlt := hneg 0 i.succ (Fin.succ_ne_zero i).symm
      rcases sq_eq_one_iff.mp hsq with h | h
      · linarith
      · exact h
    -- `c i.succ = -n`, then any later vector cannot be negative with both.
    have hanti : c i.succ = negVec n := by
      have hsum : (fun j => c i.succ j + n j) = fun _ => 0 := by
        apply vec_eq_zero_of_dot
        have : dot (fun j => c i.succ j + n j) (fun j => c i.succ j + n j) =
            dot (c i.succ) (c i.succ) + dot n n + 2 * dot n (c i.succ) := by
          unfold dot; beta_reduce; ring_nf
        rw [this, hunit i.succ, hn, hdot]
        norm_num
      funext j
      have hj := congr_fun hsum j
      unfold negVec
      linarith
    let k : Fin 5 := if i.val = 0 then 2 else 1
    have hk0 : k ≠ 0 := by
      simp only [k]; split <;> decide
    have hki : k ≠ i.succ := by
      simp only [k]
      split
      · rename_i hi
        have : i.succ ≠ 2 := by
          intro h
          have : i.val = 1 := by
            have hs := congrArg Fin.val h
            simp [Fin.succ] at hs
            omega
          omega
        simpa using this.symm
      · rename_i hi
        intro h
        have hs := congrArg Fin.val h
        simp [Fin.succ] at hs
        omega
    have hkn : dot (c k) n < 0 := hneg k 0 (by simpa [ne_comm] using hk0)
    have hka : dot (c k) (c i.succ) < 0 := hneg k i.succ hki
    rw [hanti] at hka
    have : dot (c k) (negVec n) = -dot (c k) n := by unfold negVec dot; ring_nf
    linarith
  -- Pick `p 0` as the in-plane direction and project three others onto the remaining line.
  have hp0 : 0 < dot (p 0) (p 0) := by
    have hnz := hp_nz 0
    have hnn : 0 ≤ dot (p 0) (p 0) := by
      unfold dot; nlinarith [sq_nonneg (p 0 0), sq_nonneg (p 0 1), sq_nonneg (p 0 2)]
    by_contra hle
    push Not at hle
    have : dot (p 0) (p 0) = 0 := by linarith
    exact hnz (vec_eq_zero_of_dot _ this)
  let s := Real.sqrt (dot (p 0) (p 0))
  have hs : 0 < s := Real.sqrt_pos.2 hp0
  have hs2 : s ^ 2 = dot (p 0) (p 0) := Real.sq_sqrt hp0.le
  let u : Vec3 := fun j => (1 / s) * (p 0) j
  have hu : dot u u = 1 := by
    have : dot u u = (1 / s) ^ 2 * dot (p 0) (p 0) := by unfold u dot; beta_reduce; ring_nf
    rw [this, ← hs2]
    field_simp [ne_of_gt hs]
  have hnu : dot n u = 0 := by
    have hp0n : dot n (p 0) = 0 := by
      unfold p; rw [dot_projOrth, hn]; ring
    rw [dot_comm]
    unfold u; rw [dot_smul_left, dot_comm (p 0) n, hp0n]; ring
  let q : Fin 3 → Vec3 := fun i => projOrth u (p (emb3f i))
  have hq_orth_n : ∀ i, dot n (q i) = 0 := by
    intro i
    have hpn : dot n (p (emb3f i)) = 0 := by
      unfold p; rw [dot_projOrth, hn]; ring
    unfold q; rw [dot_projOrth, hpn, hnu]; ring
  have hq_orth_u : ∀ i, dot u (q i) = 0 := by
    intro i
    unfold q; rw [dot_projOrth, hu]; ring
  have hq_neg : ∀ i j, i ≠ j → dot (q i) (q j) < 0 := by
    intro i j hij
    have h := projOrth_dot u (p (emb3f i)) (p (emb3f j)) hu
    have hdi : dot u (p (emb3f i)) < 0 := by
      have : dot u (p (emb3f i)) = (1 / s) * dot (p 0) (p (emb3f i)) := by
        unfold u; rw [dot_smul_left]
      have hlt : dot (p 0) (p (emb3f i)) < 0 := hp_neg 0 (emb3f i) (emb3f_ne_zero i).symm
      rw [this]
      exact mul_neg_of_pos_of_neg (one_div_pos.2 hs) hlt
    have hdj : dot u (p (emb3f j)) < 0 := by
      have : dot u (p (emb3f j)) = (1 / s) * dot (p 0) (p (emb3f j)) := by
        unfold u; rw [dot_smul_left]
      have hlt : dot (p 0) (p (emb3f j)) < 0 := hp_neg 0 (emb3f j) (emb3f_ne_zero j).symm
      rw [this]
      exact mul_neg_of_pos_of_neg (one_div_pos.2 hs) hlt
    have hijp : dot (p (emb3f i)) (p (emb3f j)) < 0 := hp_neg _ _ (by
      intro h; exact hij (emb3f_injective h))
    have hprod : 0 < dot u (p (emb3f i)) * dot u (p (emb3f j)) :=
      mul_pos_of_neg_of_neg hdi hdj
    rw [h]; linarith
  -- The three projections are multiples of `e = n × u`, and the scalars have pairwise negative products.
  let e := cross n u
  have hq_par : ∀ i, q i = fun j => dot e (q i) * e j := fun i =>
    parallel_to_cross n u (q i) hn hu hnu (hq_orth_n i) (hq_orth_u i)
  let lam : Fin 3 → ℝ := fun i => dot e (q i)
  have hlam : ∀ i j, i ≠ j → lam i * lam j < 0 := by
    intro i j hij
    have hqq : dot (q i) (q j) = lam i * lam j := by
      rw [hq_par i, hq_par j, dot_smul]
      have he : dot e e = 1 := by
        have : e = cross n u := rfl
        rw [this, cross_norm n u, hn, hu, hnu]; norm_num
      unfold lam; rw [he]; ring
    rw [← hqq]
    exact hq_neg i j hij
  exact three_scalars_neg (hlam 0 1 (by decide)) (hlam 0 2 (by decide)) (hlam 1 2 (by decide))

/-- **N = 5 squares, upper bound.** `cos² R ≥ 1/3`, the value of the cube. -/
theorem n5_squares_bound {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    (Q : Fin 5 → RegSquare)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t) :
    1 / 2 ≤ t ^ 2 ∧ 1 / 3 ≤ t ^ 2 / (1 + s ^ 2) := by
  have hpair : ∀ i j, i ≠ j → dot (Q i).c (Q j).c ≤ 2 * t ^ 2 - 1 :=
    fun i j hij => centre_bound hs ht hst (Q i) (Q j) (hdisj i j hij)
  have ht2 : 1 / 2 ≤ t ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hμ : 2 * t ^ 2 - 1 < 0 := by linarith
    have hneg : ∀ i j, i ≠ j → dot (Q i).c (Q j).c < 0 :=
      fun i j hij => lt_of_le_of_lt (hpair i j hij) hμ
    exact no_five_pairwise_neg (fun i => (Q i).c) (fun i => (Q i).hc) hneg
  have hden : 0 < 1 + s ^ 2 := by nlinarith
  have hcos : 1 / 3 ≤ t ^ 2 / (1 + s ^ 2) := by
    rw [le_div_iff₀ hden]
    nlinarith [hst]
  exact ⟨ht2, hcos⟩

/-- The cube with the face `-e₃` removed. -/
def cubeMinusFace (i : Fin 5) : RegSquare := cubeSquare (Fin.castSucc i)

/-- **N = 5 squares, attainment.** Five faces of the cube, with `s = t = √2/2`, are pairwise
    disjoint and give `cos² R = 1/3`. -/
theorem n5_squares_attained :
    0 < h2 ∧ 0 ≤ h2 ∧ h2 ^ 2 + h2 ^ 2 = 1 ∧ h2 ^ 2 / (1 + h2 ^ 2) = 1 / 3 ∧
    ∀ i j : Fin 5, i ≠ j → ∀ x, x ∈ (cubeMinusFace i).interior h2 h2 →
      x ∉ (cubeMinusFace j).interior h2 h2 := by
  obtain ⟨h0, h1, h3, h4, h5⟩ := n6_squares_attained
  refine ⟨h0, h1, h3, h4, ?_⟩
  intro i j hij x hi hj
  exact h5 (Fin.castSucc i) (Fin.castSucc j) (fun h => hij (Fin.castSucc_injective 5 h)) x hi hj

/-- **N = 5 squares, sharp bound.** Every packing of five congruent regular squares has
    `cos² R ≥ 1/3`, and the cube minus one face attains it. -/
theorem n5_squares_sharp :
    (∀ s t : ℝ, 0 < s → 0 ≤ t → s ^ 2 + t ^ 2 = 1 → ∀ Q : Fin 5 → RegSquare,
      (∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t) →
      1 / 3 ≤ t ^ 2 / (1 + s ^ 2)) ∧
    ∃ s t : ℝ, 0 < s ∧ 0 ≤ t ∧ s ^ 2 + t ^ 2 = 1 ∧ t ^ 2 / (1 + s ^ 2) = 1 / 3 ∧
      ∃ Q : Fin 5 → RegSquare,
        ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t :=
  ⟨fun _ _ hs ht hst Q hd => (n5_squares_bound hs ht hst Q hd).2,
   ⟨h2, h2, n5_squares_attained.1, n5_squares_attained.2.1, n5_squares_attained.2.2.1,
    n5_squares_attained.2.2.2.1, cubeMinusFace, n5_squares_attained.2.2.2.2⟩⟩

end SquaresN5
end SphereTriangles
