/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Six congruent regular spherical squares.

  Disjoint squares of inradius cosine `t` have centers at most `2t² - 1` in inner
  product. Six unit vectors in `ℝ³` cannot be pairwise at strictly negative inner
  product, so `t² ≥ 1/2` and `cos² R = t²/(1+s²) ≥ 1/3`.
-/
module

public import SphereTriangles.SquaresN3
public meta import SphereTriangles.SquaresN3


@[expose] public section

namespace SphereTriangles
namespace SquaresN6

open SquaresN3

lemma dot_comm (u v : Vec3) : dot u v = dot v u := by unfold dot; ring_nf

def negVec (u : Vec3) : Vec3 := fun j => -u j

def projOrth (u w : Vec3) : Vec3 := fun j => w j - dot u w * u j

lemma projOrth_dot (u a b : Vec3) (hu : dot u u = 1) :
    dot (projOrth u a) (projOrth u b) = dot a b - dot u a * dot u b := by
  unfold projOrth dot
  beta_reduce
  have hu' : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 - 1 = 0 := by
    have h := hu; unfold dot at h; linarith
  linear_combination (u 0 * a 0 + u 1 * a 1 + u 2 * a 2) *
      (u 0 * b 0 + u 1 * b 1 + u 2 * b 2) * hu'

lemma projOrth_self (u a : Vec3) (hu : dot u u = 1) :
    dot (projOrth u a) (projOrth u a) = dot a a - (dot u a) ^ 2 := by
  have h := projOrth_dot u a a hu
  simpa [dot_comm u a, sq] using h

lemma dot_projOrth (w u a : Vec3) :
    dot w (projOrth u a) = dot w a - dot u a * dot w u := by
  unfold projOrth dot; beta_reduce; ring

lemma dot_smul_left (k : ℝ) (a b : Vec3) :
    dot (fun j => k * a j) b = k * dot a b := by
  unfold dot; beta_reduce; ring

lemma dot_smul (a b : ℝ) (u v : Vec3) :
    dot (fun j => a * u j) (fun j => b * v j) = a * b * dot u v := by
  unfold dot; beta_reduce; ring

/-- `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 3` inside `Fin 5`, skipping the vector used as the plane axis. -/
def emb3 (i : Fin 3) : Fin 5 := Fin.castSucc (Fin.succ i)

lemma emb3_injective : Function.Injective emb3 := by
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  simp [emb3, Fin.castSucc, Fin.succ] at this
  omega

lemma emb3_ne_zero (i : Fin 3) : emb3 i ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [emb3, Fin.castSucc, Fin.succ] at this

lemma three_scalars_neg {a b c : ℝ} (hab : a * b < 0) (hac : a * c < 0) (hbc : b * c < 0) :
    False := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hb : 0 < b := by nlinarith
    have hc : 0 < c := by nlinarith
    nlinarith
  · rw [ha] at hab; nlinarith
  · have hb : b < 0 := by nlinarith
    have hc : c < 0 := by nlinarith
    nlinarith

lemma vec_eq_zero_of_dot (x : Vec3) (h : dot x x = 0) : x = fun _ => 0 := by
  have h0 : x 0 = 0 := by unfold dot at h; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h1 : x 1 = 0 := by unfold dot at h; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by unfold dot at h; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  funext j; fin_cases j <;> assumption

lemma cross_norm (a b : Vec3) :
    dot (cross a b) (cross a b) = dot a a * dot b b - (dot a b) ^ 2 := by
  unfold dot cross
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

lemma cross_triple (n u x : Vec3) :
    cross (cross n u) x = fun j => dot n x * u j - dot u x * n j := by
  funext j
  fin_cases j <;>
    simp [cross, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] <;> ring

/-- A vector orthogonal to an orthonormal pair and to their cross product is zero. -/
lemma orth_to_frame_zero (n u x : Vec3) (hn : dot n n = 1) (hu : dot u u = 1) (hnu : dot n u = 0)
    (hx0 : dot n x = 0) (hx1 : dot u x = 0) (hx2 : dot (cross n u) x = 0) :
    x = fun _ => 0 := by
  let e := cross n u
  have hE : dot e e = 1 := by
    rw [cross_norm n u, hn, hu, hnu]; norm_num
  have htri := cross_triple n u x
  have hnx : dot (cross e x) (cross e x) = dot e e * dot x x - (dot e x) ^ 2 := cross_norm e x
  have hlin : dot (cross e x) (cross e x) =
      (dot n x) ^ 2 * dot u u + (dot u x) ^ 2 * dot n n - 2 * dot n x * dot u x * dot n u := by
    rw [htri]
    unfold dot; beta_reduce; ring_nf
  have hsplit : dot x x = (dot n x) ^ 2 + (dot u x) ^ 2 + (dot e x) ^ 2 := by
    have h := hnx
    rw [hlin, hE, hn, hu, hnu] at h
    linarith
  rw [hx0, hx1, hx2] at hsplit
  exact vec_eq_zero_of_dot x (by nlinarith)

lemma parallel_to_cross (n u x : Vec3) (hn : dot n n = 1) (hu : dot u u = 1) (hnu : dot n u = 0)
    (hx0 : dot n x = 0) (hx1 : dot u x = 0) :
    x = fun j => dot (cross n u) x * cross n u j := by
  let e := cross n u
  have hne : dot n e = 0 := by
    unfold e cross dot
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    ring
  have hue : dot u e = 0 := by
    unfold e cross dot
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    ring
  have hee : dot e e = 1 := by rw [cross_norm n u, hn, hu, hnu]; norm_num
  have hz := orth_to_frame_zero n u (fun j => x j - dot e x * e j) hn hu hnu
      (by
        have : dot n (fun j => x j - dot e x * e j) = dot n x - dot e x * dot n e := by
          unfold dot; beta_reduce; ring
        rw [this, hx0, hne]; ring)
      (by
        have : dot u (fun j => x j - dot e x * e j) = dot u x - dot e x * dot u e := by
          unfold dot; beta_reduce; ring
        rw [this, hx1, hue]; ring)
      (by
        have : dot e (fun j => x j - dot e x * e j) = dot e x - dot e x * dot e e := by
          unfold dot; beta_reduce; ring
        rw [this, hee]; ring)
  funext j
  have := congr_fun hz j
  simp only [e] at this
  linarith

/-- Six unit vectors in `ℝ³` cannot have every pairwise inner product strictly negative. -/
theorem no_six_pairwise_neg (c : Fin 6 → Vec3)
    (hunit : ∀ i, dot (c i) (c i) = 1)
    (hneg : ∀ i j, i ≠ j → dot (c i) (c j) < 0) : False := by
  let n := c 0
  have hn : dot n n = 1 := hunit 0
  let p : Fin 5 → Vec3 := fun i => projOrth n (c i.succ)
  have hp_neg : ∀ i j, i ≠ j → dot (p i) (p j) < 0 := by
    intro i j hij
    have h := projOrth_dot n (c i.succ) (c j.succ) hn
    have hdi : dot n (c i.succ) < 0 := hneg 0 i.succ (Fin.succ_ne_zero i).symm
    have hdj : dot n (c j.succ) < 0 := hneg 0 j.succ (Fin.succ_ne_zero j).symm
    have hij' : dot (c i.succ) (c j.succ) < 0 := hneg _ _ (by
      intro h; exact hij (Fin.succ_injective 5 h))
    have hprod : 0 < dot n (c i.succ) * dot n (c j.succ) := mul_pos_of_neg_of_neg hdi hdj
    rw [h]; linarith
  have hp_nz : ∀ i : Fin 5, projOrth n (c i.succ) ≠ fun _ => 0 := by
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
    let k : Fin 6 := if i.val = 0 then 2 else 1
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
    push_neg at hle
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
  let q : Fin 3 → Vec3 := fun i => projOrth u (p (emb3 i))
  have hq_orth_n : ∀ i, dot n (q i) = 0 := by
    intro i
    have hpn : dot n (p (emb3 i)) = 0 := by
      unfold p; rw [dot_projOrth, hn]; ring
    unfold q; rw [dot_projOrth, hpn, hnu]; ring
  have hq_orth_u : ∀ i, dot u (q i) = 0 := by
    intro i
    unfold q; rw [dot_projOrth, hu]; ring
  have hq_neg : ∀ i j, i ≠ j → dot (q i) (q j) < 0 := by
    intro i j hij
    have h := projOrth_dot u (p (emb3 i)) (p (emb3 j)) hu
    have hdi : dot u (p (emb3 i)) < 0 := by
      have : dot u (p (emb3 i)) = (1 / s) * dot (p 0) (p (emb3 i)) := by
        unfold u; rw [dot_smul_left]
      have hlt : dot (p 0) (p (emb3 i)) < 0 := hp_neg 0 (emb3 i) (emb3_ne_zero i).symm
      rw [this]
      exact mul_neg_of_pos_of_neg (one_div_pos.2 hs) hlt
    have hdj : dot u (p (emb3 j)) < 0 := by
      have : dot u (p (emb3 j)) = (1 / s) * dot (p 0) (p (emb3 j)) := by
        unfold u; rw [dot_smul_left]
      have hlt : dot (p 0) (p (emb3 j)) < 0 := hp_neg 0 (emb3 j) (emb3_ne_zero j).symm
      rw [this]
      exact mul_neg_of_pos_of_neg (one_div_pos.2 hs) hlt
    have hijp : dot (p (emb3 i)) (p (emb3 j)) < 0 := hp_neg _ _ (by
      intro h; exact hij (emb3_injective h))
    have hprod : 0 < dot u (p (emb3 i)) * dot u (p (emb3 j)) :=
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

/-- **N = 6 squares, upper bound.** `cos² R ≥ 1/3`. -/
theorem n6_squares_bound {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    (Q : Fin 6 → RegSquare)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t) :
    1 / 2 ≤ t ^ 2 ∧ 1 / 3 ≤ t ^ 2 / (1 + s ^ 2) := by
  have hpair : ∀ i j, i ≠ j → dot (Q i).c (Q j).c ≤ 2 * t ^ 2 - 1 :=
    fun i j hij => centre_bound hs ht hst (Q i) (Q j) (hdisj i j hij)
  have ht2 : 1 / 2 ≤ t ^ 2 := by
    by_contra hlt
    push_neg at hlt
    have hμ : 2 * t ^ 2 - 1 < 0 := by linarith
    have hneg : ∀ i j, i ≠ j → dot (Q i).c (Q j).c < 0 :=
      fun i j hij => lt_of_le_of_lt (hpair i j hij) hμ
    exact no_six_pairwise_neg (fun i => (Q i).c) (fun i => (Q i).hc) hneg
  have hden : 0 < 1 + s ^ 2 := by nlinarith
  have hcos : 1 / 3 ≤ t ^ 2 / (1 + s ^ 2) := by
    rw [le_div_iff₀ hden]
    nlinarith [hst]
  exact ⟨ht2, hcos⟩

/-! ### The bound is attained by the faces of the cube. -/

noncomputable def h2 : ℝ := Real.sqrt 2 / 2

lemma h2_sq : h2 ^ 2 = 1 / 2 := by
  unfold h2
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma h2_pos : 0 < h2 := by
  unfold h2
  exact div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num)

def cubeSquare : Fin 6 → RegSquare
  | 0 => ⟨![1, 0, 0], ![0, 1, 0], ![0, 0, 1], by simp [dot], by simp [dot], by simp [dot],
      by simp [dot], by simp [dot], by simp [dot]⟩
  | 1 => ⟨![-1, 0, 0], ![0, 1, 0], ![0, 0, 1], by simp [dot], by simp [dot], by simp [dot],
      by simp [dot], by simp [dot], by simp [dot]⟩
  | 2 => ⟨![0, 1, 0], ![0, 0, 1], ![1, 0, 0], by simp [dot], by simp [dot], by simp [dot],
      by simp [dot], by simp [dot], by simp [dot]⟩
  | 3 => ⟨![0, -1, 0], ![0, 0, 1], ![1, 0, 0], by simp [dot], by simp [dot], by simp [dot],
      by simp [dot], by simp [dot], by simp [dot]⟩
  | 4 => ⟨![0, 0, 1], ![1, 0, 0], ![0, 1, 0], by simp [dot], by simp [dot], by simp [dot],
      by simp [dot], by simp [dot], by simp [dot]⟩
  | 5 => ⟨![0, 0, -1], ![1, 0, 0], ![0, 1, 0], by simp [dot], by simp [dot], by simp [dot],
      by simp [dot], by simp [dot], by simp [dot]⟩

lemma disj_comm {s t : ℝ} {A B : RegSquare}
    (h : ∀ x, x ∈ A.interior s t → x ∉ B.interior s t) :
    ∀ x, x ∈ B.interior s t → x ∉ A.interior s t := by
  intro x hB hA
  exact h x hA hB

lemma d01_normal : ∀ a, (cubeSquare 0).normal h2 h2 0 a =
    -((cubeSquare 1).normal h2 h2 1 a) := by
  intro a
  fin_cases a <;> simp [normal_0, normal_1, normal_2, normal_3, cubeSquare, h2]

lemma d01 : ∀ x, x ∈ (cubeSquare 0).interior h2 h2 →
    x ∉ (cubeSquare 1).interior h2 h2 :=
  disj_of_opp 0 1 d01_normal

lemma d02_normal : ∀ a, (cubeSquare 0).normal h2 h2 1 a =
    -((cubeSquare 2).normal h2 h2 3 a) := by
  intro a
  fin_cases a <;> simp [normal_0, normal_1, normal_2, normal_3, cubeSquare, h2]

lemma d02 : ∀ x, x ∈ (cubeSquare 0).interior h2 h2 →
    x ∉ (cubeSquare 2).interior h2 h2 :=
  disj_of_opp 1 3 d02_normal

lemma d03_normal : ∀ a, (cubeSquare 0).normal h2 h2 0 a =
    -((cubeSquare 3).normal h2 h2 3 a) := by
  intro a
  fin_cases a <;> simp [normal_0, normal_1, normal_2, normal_3, cubeSquare, h2]

lemma d03 : ∀ x, x ∈ (cubeSquare 0).interior h2 h2 →
    x ∉ (cubeSquare 3).interior h2 h2 :=
  disj_of_opp 0 3 d03_normal

lemma d04_normal : ∀ a, (cubeSquare 0).normal h2 h2 3 a =
    -((cubeSquare 4).normal h2 h2 1 a) := by
  intro a
  fin_cases a <;> simp [normal_0, normal_1, normal_2, normal_3, cubeSquare, h2]

lemma d04 : ∀ x, x ∈ (cubeSquare 0).interior h2 h2 →
    x ∉ (cubeSquare 4).interior h2 h2 :=
  disj_of_opp 3 1 d04_normal

lemma d05_normal : ∀ a, (cubeSquare 0).normal h2 h2 2 a =
    -((cubeSquare 5).normal h2 h2 1 a) := by
  intro a
  fin_cases a <;> simp [normal_0, normal_1, normal_2, normal_3, cubeSquare, h2]

lemma d05 : ∀ x, x ∈ (cubeSquare 0).interior h2 h2 →
    x ∉ (cubeSquare 5).interior h2 h2 :=
  disj_of_opp 2 1 d05_normal

lemma d12_normal : ∀ a, (cubeSquare 1).normal h2 h2 1 a =
    -((cubeSquare 2).normal h2 h2 2 a) := by
  intro a
  fin_cases a <;> simp [normal_0, normal_1, normal_2, normal_3, cubeSquare, h2]

lemma d12 : ∀ x, x ∈ (cubeSquare 1).interior h2 h2 →
    x ∉ (cubeSquare 2).interior h2 h2 :=
  disj_of_opp 1 2 d12_normal

lemma d13_normal : ∀ a, (cubeSquare 1).normal h2 h2 0 a =
    -((cubeSquare 3).normal h2 h2 2 a) := by
  intro a
  fin_cases a <;> simp [normal_0, normal_1, normal_2, normal_3, cubeSquare, h2]

lemma d13 : ∀ x, x ∈ (cubeSquare 1).interior h2 h2 →
    x ∉ (cubeSquare 3).interior h2 h2 :=
  disj_of_opp 0 2 d13_normal

lemma d14_normal : ∀ a, (cubeSquare 1).normal h2 h2 3 a =
    -((cubeSquare 4).normal h2 h2 0 a) := by
  intro a
  fin_cases a <;> simp [normal_0, normal_1, normal_2, normal_3, cubeSquare, h2]

lemma d14 : ∀ x, x ∈ (cubeSquare 1).interior h2 h2 →
    x ∉ (cubeSquare 4).interior h2 h2 :=
  disj_of_opp 3 0 d14_normal

lemma d15_normal : ∀ a, (cubeSquare 1).normal h2 h2 2 a =
    -((cubeSquare 5).normal h2 h2 0 a) := by
  intro a
  fin_cases a <;> simp [normal_0, normal_1, normal_2, normal_3, cubeSquare, h2]

lemma d15 : ∀ x, x ∈ (cubeSquare 1).interior h2 h2 →
    x ∉ (cubeSquare 5).interior h2 h2 :=
  disj_of_opp 2 0 d15_normal

lemma d23_normal : ∀ a, (cubeSquare 2).normal h2 h2 0 a =
    -((cubeSquare 3).normal h2 h2 1 a) := by
  intro a
  fin_cases a <;> simp [normal_0, normal_1, normal_2, normal_3, cubeSquare, h2]

lemma d23 : ∀ x, x ∈ (cubeSquare 2).interior h2 h2 →
    x ∉ (cubeSquare 3).interior h2 h2 :=
  disj_of_opp 0 1 d23_normal

lemma d24_normal : ∀ a, (cubeSquare 2).normal h2 h2 1 a =
    -((cubeSquare 4).normal h2 h2 3 a) := by
  intro a
  fin_cases a <;> simp [normal_0, normal_1, normal_2, normal_3, cubeSquare, h2]

lemma d24 : ∀ x, x ∈ (cubeSquare 2).interior h2 h2 →
    x ∉ (cubeSquare 4).interior h2 h2 :=
  disj_of_opp 1 3 d24_normal

lemma d25_normal : ∀ a, (cubeSquare 2).normal h2 h2 0 a =
    -((cubeSquare 5).normal h2 h2 3 a) := by
  intro a
  fin_cases a <;> simp [normal_0, normal_1, normal_2, normal_3, cubeSquare, h2]

lemma d25 : ∀ x, x ∈ (cubeSquare 2).interior h2 h2 →
    x ∉ (cubeSquare 5).interior h2 h2 :=
  disj_of_opp 0 3 d25_normal

lemma d34_normal : ∀ a, (cubeSquare 3).normal h2 h2 1 a =
    -((cubeSquare 4).normal h2 h2 2 a) := by
  intro a
  fin_cases a <;> simp [normal_0, normal_1, normal_2, normal_3, cubeSquare, h2]

lemma d34 : ∀ x, x ∈ (cubeSquare 3).interior h2 h2 →
    x ∉ (cubeSquare 4).interior h2 h2 :=
  disj_of_opp 1 2 d34_normal

lemma d35_normal : ∀ a, (cubeSquare 3).normal h2 h2 0 a =
    -((cubeSquare 5).normal h2 h2 2 a) := by
  intro a
  fin_cases a <;> simp [normal_0, normal_1, normal_2, normal_3, cubeSquare, h2]

lemma d35 : ∀ x, x ∈ (cubeSquare 3).interior h2 h2 →
    x ∉ (cubeSquare 5).interior h2 h2 :=
  disj_of_opp 0 2 d35_normal

lemma d45_normal : ∀ a, (cubeSquare 4).normal h2 h2 0 a =
    -((cubeSquare 5).normal h2 h2 1 a) := by
  intro a
  fin_cases a <;> simp [normal_0, normal_1, normal_2, normal_3, cubeSquare, h2]

lemma d45 : ∀ x, x ∈ (cubeSquare 4).interior h2 h2 →
    x ∉ (cubeSquare 5).interior h2 h2 :=
  disj_of_opp 0 1 d45_normal

/-- **N = 6 squares, attainment.** The six faces of the cube, with `s = t = √2/2`,
    are pairwise disjoint and give `cos² R = 1/3`. -/
theorem n6_squares_attained :
    0 < h2 ∧ 0 ≤ h2 ∧ h2 ^ 2 + h2 ^ 2 = 1 ∧ h2 ^ 2 / (1 + h2 ^ 2) = 1 / 3 ∧
    ∀ i j, i ≠ j → ∀ x, x ∈ (cubeSquare i).interior h2 h2 →
      x ∉ (cubeSquare j).interior h2 h2 := by
  refine ⟨h2_pos, h2_pos.le, ?_, ?_, ?_⟩
  · rw [h2_sq]; norm_num
  · rw [h2_sq]; norm_num
  intro i j hij x hi hj
  match i, j with
| 0, 0 => exact hij rfl
| 0, 1 => exact d01 x hi hj
| 0, 2 => exact d02 x hi hj
| 0, 3 => exact d03 x hi hj
| 0, 4 => exact d04 x hi hj
| 0, 5 => exact d05 x hi hj
| 1, 0 => exact disj_comm d01 x hi hj
| 1, 1 => exact hij rfl
| 1, 2 => exact d12 x hi hj
| 1, 3 => exact d13 x hi hj
| 1, 4 => exact d14 x hi hj
| 1, 5 => exact d15 x hi hj
| 2, 0 => exact disj_comm d02 x hi hj
| 2, 1 => exact disj_comm d12 x hi hj
| 2, 2 => exact hij rfl
| 2, 3 => exact d23 x hi hj
| 2, 4 => exact d24 x hi hj
| 2, 5 => exact d25 x hi hj
| 3, 0 => exact disj_comm d03 x hi hj
| 3, 1 => exact disj_comm d13 x hi hj
| 3, 2 => exact disj_comm d23 x hi hj
| 3, 3 => exact hij rfl
| 3, 4 => exact d34 x hi hj
| 3, 5 => exact d35 x hi hj
| 4, 0 => exact disj_comm d04 x hi hj
| 4, 1 => exact disj_comm d14 x hi hj
| 4, 2 => exact disj_comm d24 x hi hj
| 4, 3 => exact disj_comm d34 x hi hj
| 4, 4 => exact hij rfl
| 4, 5 => exact d45 x hi hj
| 5, 0 => exact disj_comm d05 x hi hj
| 5, 1 => exact disj_comm d15 x hi hj
| 5, 2 => exact disj_comm d25 x hi hj
| 5, 3 => exact disj_comm d35 x hi hj
| 5, 4 => exact disj_comm d45 x hi hj
| 5, 5 => exact hij rfl

/-- The cube attains `cos² R = 1/3`. -/
theorem n6_squares_cube_exists :
    ∃ s t : ℝ, 0 < s ∧ 0 ≤ t ∧ s ^ 2 + t ^ 2 = 1 ∧ t ^ 2 / (1 + s ^ 2) = 1 / 3 ∧
      ∃ Q : Fin 6 → RegSquare,
        ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t := by
  refine ⟨h2, h2, n6_squares_attained.1, n6_squares_attained.2.1, n6_squares_attained.2.2.1,
    n6_squares_attained.2.2.2.1, cubeSquare, n6_squares_attained.2.2.2.2⟩

end SquaresN6
end SphereTriangles
