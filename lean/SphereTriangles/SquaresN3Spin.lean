/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Spin is forced for three optimal regular spherical squares.

  At equality the inscribed caps have radius 60° and the centres are 120° apart, so
  neighbouring caps are tangent at the unit point `P = cᵢ + cⱼ`.  The great circle
  through `P` orthogonal to the plane of the centres is the common tangent.  An edge
  of the square is that great circle if and only if a frame axis points along the
  tangent from `cᵢ` to `cⱼ`.  Otherwise `P` lies in the open square.  The open
  neighbour cap meets every neighbourhood of `P`, and an explicit push
  `P + ε cⱼ` lies in that cap and still in the square.  The cap sits in the
  neighbour square for every spin of the neighbour, so the two open squares meet.

  The same identity rules out every non-aligned spin, not only an infinitesimal one.
  A square is unchanged by a quarter-turn of its frame.  The two neighbours determine
  opposite tangents, because the centres sum to zero, so one axis fixes the square.
  `n3_squares_equality_centres` already places the centres on the prism's great circle.
-/
module

public import SphereTriangles.SquaresN3
public meta import SphereTriangles.SquaresN3


@[expose] public section

namespace SphereTriangles
namespace SquaresN3

lemma dot_add (u v w : Vec3) : dot (fun j => u j + v j) w = dot u w + dot v w := by
  unfold dot; ring

lemma dot_sub (u v w : Vec3) : dot (fun j => u j - v j) w = dot u w - dot v w := by
  unfold dot; ring

lemma dot_smul (a : ℝ) (u w : Vec3) : dot (fun j => a * u j) w = a * dot u w := by
  unfold dot; ring

lemma dot_lin3 (a b c : ℝ) (u v w x : Vec3) :
    dot (fun j => a * u j + b * v j + c * w j) x =
      a * dot u x + b * dot v x + c * dot w x := by
  unfold dot; ring

lemma dot_self_add (u v : Vec3) :
    dot (fun j => u j + v j) (fun j => u j + v j) =
      dot u u + 2 * dot u v + dot v v := by
  unfold dot; ring

lemma dot_self_sub (u v : Vec3) :
    dot (fun j => u j - v j) (fun j => u j - v j) =
      dot u u - 2 * dot u v + dot v v := by
  unfold dot; ring

lemma vec_ext {u v : Vec3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  funext j; fin_cases j <;> assumption

lemma neg_vec_dot (u v : Vec3) : dot (fun j => -u j) v = -dot u v := by
  unfold dot; ring

lemma neg_vec_self (u : Vec3) : dot (fun j => -u j) (fun j => -u j) = dot u u := by
  unfold dot; ring

lemma t_eq_half {t : ℝ} (ht : 0 ≤ t) (ht4 : t ^ 2 = 1 / 4) : t = 1 / 2 := by
  have hdiff : t ^ 2 - (1 / 2) ^ 2 = 0 := by nlinarith
  have hfac : (t - 1 / 2) * (t + 1 / 2) = t ^ 2 - (1 / 2) ^ 2 := by ring
  rw [hdiff] at hfac
  rcases mul_eq_zero.mp hfac with h | h
  · linarith
  · linarith

lemma s_eq_r3_div_two {s t : ℝ} (hs : 0 < s) (hst : s ^ 2 + t ^ 2 = 1) (ht : t = 1 / 2) :
    s = r3 / 2 := by
  have hs2 : s ^ 2 = 3 / 4 := by nlinarith
  have hr : (r3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, r3_sq]; norm_num
  have hdiff : s ^ 2 - (r3 / 2) ^ 2 = 0 := by linarith
  have hfac : (s - r3 / 2) * (s + r3 / 2) = s ^ 2 - (r3 / 2) ^ 2 := by ring
  rw [hdiff] at hfac
  have hpos : 0 < r3 / 2 := div_pos r3_pos (by norm_num)
  rcases mul_eq_zero.mp hfac with h | h
  · linarith
  · linarith [hs, hpos]

lemma abs_dot_of_unit {n u : Vec3} (hn : dot n n = 1) (hu : dot u u = 1) : |dot n u| ≤ 1 := by
  have hnonneg : 0 ≤ dot (fun j => n j - dot n u * u j) (fun j => n j - dot n u * u j) := by
    unfold dot
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hexp : dot (fun j => n j - dot n u * u j) (fun j => n j - dot n u * u j) =
      dot n n - 2 * dot n u * dot u n + (dot n u) ^ 2 * dot u u := by
    unfold dot; ring
  rw [hexp, hn, hu, dot_comm' u n] at hnonneg
  have hsq : (dot n u) ^ 2 ≤ 1 ^ 2 := by nlinarith
  exact abs_le_of_sq_le_sq hsq (by norm_num)

/-- The four signed frame axes.  Rotating them by a right angle does not change the square. -/
def frameDir (Q : RegSquare) : Fin 4 → Vec3 :=
  fun k =>
    Fin.cases Q.e₁
      (Fin.cases (fun j => -Q.e₁ j)
        (Fin.cases Q.e₂ (fun _ => fun j => -Q.e₂ j))) k

@[simp] lemma frameDir_0 (Q : RegSquare) : frameDir Q 0 = Q.e₁ := by unfold frameDir; rfl
@[simp] lemma frameDir_1 (Q : RegSquare) : frameDir Q 1 = fun j => -Q.e₁ j := by unfold frameDir; rfl
@[simp] lemma frameDir_2 (Q : RegSquare) : frameDir Q 2 = Q.e₂ := by unfold frameDir; rfl
@[simp] lemma frameDir_3 (Q : RegSquare) : frameDir Q 3 = fun j => -Q.e₂ j := by unfold frameDir; rfl

lemma frameDir_unit (Q : RegSquare) (k : Fin 4) : dot (frameDir Q k) (frameDir Q k) = 1 := by
  fin_cases k <;> simp only [Fin.reduceFinMk, Fin.mk_one, Fin.zero_eta, frameDir_0, frameDir_1,
    frameDir_2, frameDir_3]
  · exact Q.h₁
  · unfold dot; simp only [neg_mul_neg]; have h := Q.h₁; unfold dot at h; exact h
  · exact Q.h₂
  · unfold dot; simp only [neg_mul_neg]; have h := Q.h₂; unfold dot at h; exact h

lemma frameDir_orth_c (Q : RegSquare) (k : Fin 4) : dot Q.c (frameDir Q k) = 0 := by
  fin_cases k <;> simp only [id, Fin.reduceFinMk, Fin.mk_one, Fin.zero_eta, Fin.succ_one_eq_two,
    frameDir_0, frameDir_1, frameDir_2, frameDir_3]
  · exact Q.hc₁
  · have : dot Q.c (fun j => -Q.e₁ j) = -(dot Q.c Q.e₁) := by unfold dot; ring
    rw [this, Q.hc₁]; ring
  · exact Q.hc₂
  · have : dot Q.c (fun j => -Q.e₂ j) = -(dot Q.c Q.e₂) := by unfold dot; ring
    rw [this, Q.hc₂]; ring

lemma frameDir_orth_swap (Q : RegSquare) :
    dot Q.e₁ Q.e₂ = 0 ∧ dot Q.e₁ (fun j => -Q.e₂ j) = 0 ∧
      dot (fun j => -Q.e₁ j) Q.e₂ = 0 ∧
      dot (fun j => -Q.e₁ j) (fun j => -Q.e₂ j) = 0 := by
  have h := Q.h₁₂
  refine ⟨h, ?_, ?_, ?_⟩
  · have : dot Q.e₁ (fun j => -Q.e₂ j) = -(dot Q.e₁ Q.e₂) := by unfold dot; ring
    rw [this, h, neg_zero]
  · have : dot (fun j => -Q.e₁ j) Q.e₂ = -(dot Q.e₁ Q.e₂) := by unfold dot; ring
    rw [this, h, neg_zero]
  · have : dot (fun j => -Q.e₁ j) (fun j => -Q.e₂ j) = dot Q.e₁ Q.e₂ := by unfold dot; ring
    rw [this, h]

lemma normal_of_frame (s t : ℝ) (Q : RegSquare) (k : Fin 4) :
    Q.normal s t k = fun j => s * Q.c j + t * frameDir Q k j := by
  fin_cases k <;> funext j <;> simp only [id, Fin.reduceFinMk, Fin.mk_one, Fin.zero_eta,
    Fin.succ_one_eq_two, normal_0, normal_1, normal_2, normal_3, frameDir_0, frameDir_1,
    frameDir_2, frameDir_3] <;> ring

lemma normal_unit {s t : ℝ} (hst : s ^ 2 + t ^ 2 = 1) (Q : RegSquare) (k : Fin 4) :
    dot (Q.normal s t k) (Q.normal s t k) = 1 := by
  rw [normal_of_frame]
  have hc := Q.hc
  have he := frameDir_unit Q k
  have hce := frameDir_orth_c Q k
  have hexp : dot (fun j => s * Q.c j + t * frameDir Q k j)
      (fun j => s * Q.c j + t * frameDir Q k j) =
      s ^ 2 * dot Q.c Q.c + 2 * s * t * dot Q.c (frameDir Q k) +
        t ^ 2 * dot (frameDir Q k) (frameDir Q k) := by
    unfold dot; ring
  rw [hexp, hc, he, hce]
  nlinarith [hst]

/-- Unit contact point of the two caps when the centres are 120° apart. -/
def contact (A B : RegSquare) : Vec3 := fun j => A.c j + B.c j

/-- Tangential component of `B.c` at `A.c`, when `A.c · B.c = -1/2`. -/
noncomputable def tang (A B : RegSquare) : Vec3 :=
  fun j => B.c j + ((1 : ℝ) / (Nat.cast 2 : ℝ)) * A.c j

/-- Unit vector at `A.c` pointing toward `B.c`. -/
noncomputable def axisToward (A B : RegSquare) : Vec3 :=
  fun j => ((Nat.cast 2 : ℝ) / r3) * tang A B j

lemma contact_dot (A B : RegSquare) (hp : dot A.c B.c = -1 / 2) :
    dot (contact A B) (contact A B) = 1 ∧ dot A.c (contact A B) = 1 / 2 ∧
      dot B.c (contact A B) = 1 / 2 := by
  have hAB : dot B.c A.c = -1 / 2 := by rw [dot_comm', hp]
  refine ⟨?_, ?_, ?_⟩
  · unfold contact
    have h := dot_self_add A.c B.c
    rw [h, A.hc, B.hc, hp]; ring
  · have : dot A.c (contact A B) = dot A.c A.c + dot A.c B.c := by
      unfold contact dot; ring
    rw [this, A.hc, hp]; ring
  · have : dot B.c (contact A B) = dot B.c A.c + dot B.c B.c := by
      unfold contact dot; ring
    rw [this, B.hc, hAB]; ring

lemma tang_eq_contact (A B : RegSquare) :
    tang A B = fun j => contact A B j - (1 / 2) * A.c j := by
  funext j; unfold tang contact; ring

lemma tang_orth (A B : RegSquare) (hp : dot A.c B.c = -1 / 2) : dot A.c (tang A B) = 0 := by
  have : dot A.c (tang A B) = dot A.c B.c + (1 / 2) * dot A.c A.c := by
    unfold tang dot; ring
  rw [this, hp, A.hc]; ring

lemma tang_norm (A B : RegSquare) (hp : dot A.c B.c = -1 / 2) :
    dot (tang A B) (tang A B) = 3 / 4 := by
  have : dot (tang A B) (tang A B) =
      dot B.c B.c + 2 * (1 / 2) * dot B.c A.c + (1 / 2) ^ 2 * dot A.c A.c := by
    unfold tang dot; ring
  rw [this, A.hc, B.hc, dot_comm', hp]; ring

lemma axis_unit (A B : RegSquare) (hp : dot A.c B.c = -1 / 2) :
    dot (axisToward A B) (axisToward A B) = 1 := by
  have : dot (axisToward A B) (axisToward A B) = (2 / r3) ^ 2 * dot (tang A B) (tang A B) := by
    unfold axisToward dot; ring
  rw [this, tang_norm A B hp, div_pow, r3_sq]
  norm_num

lemma axis_orth (A B : RegSquare) (hp : dot A.c B.c = -1 / 2) :
    dot A.c (axisToward A B) = 0 := by
  have : dot A.c (axisToward A B) = (2 / r3) * dot A.c (tang A B) := by
    unfold axisToward dot; ring
  rw [this, tang_orth A B hp, mul_zero]

lemma frame_dot_tang (A B : RegSquare) (k : Fin 4) :
    dot (frameDir A k) (tang A B) = dot (frameDir A k) B.c := by
  have h := frameDir_orth_c A k
  have : dot (frameDir A k) (tang A B) =
      dot (frameDir A k) B.c + (1 / 2) * dot (frameDir A k) A.c := by
    unfold tang dot; ring
  rw [this, dot_comm' (frameDir A k) A.c, h, mul_zero, add_zero]

/-- Every edge normal is nonnegative on the contact point, and it vanishes only for the
    frame axis that points away from the neighbour. -/
lemma normal_contact_nonneg {s t : ℝ} (_hst : s ^ 2 + t ^ 2 = 1) (ht : t = 1 / 2)
    (hs : s = r3 / 2) (A B : RegSquare) (hp : dot A.c B.c = -1 / 2) (k : Fin 4) :
    0 ≤ dot (A.normal s t k) (contact A B) := by
  have hdotp := (contact_dot A B hp).2.1
  rw [normal_of_frame]
  have hexp : dot (fun j => s * A.c j + t * frameDir A k j) (contact A B) =
      s * dot A.c (contact A B) + t * dot (frameDir A k) (contact A B) := by
    unfold dot; ring
  have hct : dot (frameDir A k) (contact A B) = dot (frameDir A k) (tang A B) := by
    have hc1 : dot (frameDir A k) (contact A B) =
        dot (frameDir A k) A.c + dot (frameDir A k) B.c := by
      unfold contact dot; ring
    have hc2 : dot (frameDir A k) (tang A B) =
        dot (frameDir A k) B.c + (1 / 2) * dot (frameDir A k) A.c := by
      unfold tang dot; ring
    rw [hc1, hc2, dot_comm', frameDir_orth_c A k]
    ring
  rw [hexp, hdotp, hct]
  -- `(e · tang)² ≤ 3/4`
  have hrem : 0 ≤ dot (fun j => tang A B j - dot (frameDir A k) (tang A B) * frameDir A k j)
      (fun j => tang A B j - dot (frameDir A k) (tang A B) * frameDir A k j) := by
    unfold dot
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  set a : ℝ := dot (frameDir A k) (tang A B)
  have hexp2 : dot (fun j => tang A B j - a * frameDir A k j)
      (fun j => tang A B j - a * frameDir A k j) =
      dot (tang A B) (tang A B) - a ^ 2 := by
    have hexp : dot (fun j => tang A B j - a * frameDir A k j)
        (fun j => tang A B j - a * frameDir A k j) =
        dot (tang A B) (tang A B) - 2 * a * dot (frameDir A k) (tang A B) +
          a ^ 2 * dot (frameDir A k) (frameDir A k) := by
      unfold dot; ring
    have ha : dot (frameDir A k) (tang A B) = a := rfl
    rw [hexp, ha, frameDir_unit A k]; ring
  rw [hexp2, tang_norm A B hp] at hrem
  have hcauchy : a ^ 2 ≤ 3 / 4 := by linarith
  have habs : a ≥ -(r3 / 2) := by
    have hr : (r3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, r3_sq]; norm_num
    have hsq : a ^ 2 ≤ (r3 / 2) ^ 2 := by linarith
    have hpos : (0 : ℝ) ≤ r3 / 2 := div_nonneg (le_of_lt r3_pos) (by norm_num)
    have habs' := abs_le_of_sq_le_sq hsq hpos
    exact (abs_le.mp habs').1
  rw [ht, hs]
  nlinarith [habs, r3_sq]

lemma sub_proj_norm (e tng : Vec3) (a : ℝ) (ha : a = dot e tng) (he : dot e e = 1) :
    dot (fun j => tng j - a * e j) (fun j => tng j - a * e j) =
      dot tng tng - a ^ 2 := by
  have hexp : dot (fun j => tng j - a * e j) (fun j => tng j - a * e j) =
      dot tng tng - 2 * a * dot e tng + a ^ 2 * dot e e := by
    unfold dot; ring
  rw [hexp, he, ha]; ring

lemma dot_zero_of_self {r : Vec3} (h : dot r r = 0) : r 0 = 0 ∧ r 1 = 0 ∧ r 2 = 0 := by
  have hsum : r 0 * r 0 + r 1 * r 1 + r 2 * r 2 = 0 := by simpa [dot] using h
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2), hsum]

lemma normal_contact_formula {s t : ℝ} (ht : t = 1 / 2) (hs : s = r3 / 2)
    (A B : RegSquare) (hp : dot A.c B.c = -1 / 2) (k : Fin 4) :
    dot (A.normal s t k) (contact A B) =
      r3 / 4 + (1 / 2) * dot (frameDir A k) (tang A B) := by
  have hdotp := (contact_dot A B hp).2.1
  rw [normal_of_frame]
  have h1 : dot (fun j => s * A.c j + t * frameDir A k j) (contact A B) =
      s * dot A.c (contact A B) + t * dot (frameDir A k) (contact A B) := by
    unfold dot; ring
  have hct : dot (frameDir A k) (contact A B) = dot (frameDir A k) (tang A B) := by
    have hc1 : dot (frameDir A k) (contact A B) =
        dot (frameDir A k) A.c + dot (frameDir A k) B.c := by
      unfold contact dot; ring
    have hc2 : dot (frameDir A k) (tang A B) =
        dot (frameDir A k) B.c + (1 / 2) * dot (frameDir A k) A.c := by
      unfold tang dot; ring
    rw [hc1, hc2, dot_comm', frameDir_orth_c A k]
    ring
  rw [h1, hdotp, hct, ht, hs]
  ring

lemma two_div_r3_mul_tang (A B : RegSquare) (hp : dot A.c B.c = -1 / 2) :
    (2 / r3) * dot (tang A B) (tang A B) = r3 / 2 := by
  rw [tang_norm A B hp]
  have hr : r3 ≠ 0 := ne_of_gt r3_pos
  field_simp [hr]
  nlinarith [r3_sq]

lemma normal_contact_eq_zero_iff {s t : ℝ} (_hst : s ^ 2 + t ^ 2 = 1) (ht : t = 1 / 2)
    (hs : s = r3 / 2) (A B : RegSquare) (hp : dot A.c B.c = -1 / 2) (k : Fin 4) :
    dot (A.normal s t k) (contact A B) = 0 ↔ frameDir A k = fun j => -(axisToward A B j) := by
  have hform := normal_contact_formula ht hs A B hp k
  constructor
  · intro hz
    set a : ℝ := dot (frameDir A k) (tang A B)
    have ha : a = dot (frameDir A k) (tang A B) := rfl
    have hrem : 0 ≤ dot (fun j => tang A B j - a * frameDir A k j)
        (fun j => tang A B j - a * frameDir A k j) := by
      unfold dot
      exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    have hnorm := sub_proj_norm (frameDir A k) (tang A B) a ha (frameDir_unit A k)
    rw [hnorm, tang_norm A B hp] at hrem
    have hlow : a = -(r3 / 2) := by
      rw [hform] at hz
      nlinarith [r3_sq, hrem, hz]
    have hzero : dot (fun j => tang A B j - a * frameDir A k j)
        (fun j => tang A B j - a * frameDir A k j) = 0 := by
      rw [hnorm, tang_norm A B hp, hlow]
      have hr2 : (r3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, r3_sq]; norm_num
      nlinarith
    let rvec : Vec3 := fun j => tang A B j - a * frameDir A k j
    have hr := dot_zero_of_self (by simpa [rvec] using hzero)
    have hpar : tang A B = fun j => (-(r3 / 2)) * frameDir A k j := by
      funext j
      have hrj : rvec j = 0 := by fin_cases j <;> simp [rvec, hr]
      have : tang A B j - a * frameDir A k j = 0 := by simpa [rvec] using hrj
      rw [hlow] at this
      linarith
    funext j
    have htan := congrFun hpar j
    have hax : axisToward A B j = (2 / r3) * tang A B j := rfl
    have hcancel : (2 / r3) * (r3 / 2) = 1 := by
      have hr : r3 ≠ 0 := ne_of_gt r3_pos
      field_simp [hr]
    have hstep : (2 / r3) * ((r3 / 2) * frameDir A k j) = frameDir A k j := by
      rw [← mul_assoc, hcancel, one_mul]
    have hsign : -((2 / r3) * ((-(r3 / 2)) * frameDir A k j)) =
        (2 / r3) * ((r3 / 2) * frameDir A k j) := by ring
    rw [hax, htan, hsign, hstep]
  · intro hf
    have hax : dot (frameDir A k) (tang A B) = -(r3 / 2) := by
      have hfd : dot (frameDir A k) (tang A B) =
          dot (fun j => -(axisToward A B j)) (tang A B) := by rw [hf]
      rw [hfd, neg_vec_dot]
      have hdot : dot (axisToward A B) (tang A B) = (2 / r3) * dot (tang A B) (tang A B) := by
        have hdef : axisToward A B = fun j => (2 / r3) * tang A B j := rfl
        rw [hdef]
        unfold dot
        ring
      rw [hdot, two_div_r3_mul_tang A B hp]
    rw [hform, hax]
    ring

/-- If the contact point is strictly inside square `A`, a short push along `B.c` lies in
    both open squares.  The push lands in the open cap of `B`, which is contained in `B`
    for every spin of `B`. -/
lemma overlap_of_contact_interior {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    (ht : t = 1 / 2) (A B : RegSquare) (hp : dot A.c B.c = -1 / 2)
    (hopen : ∀ k, 0 < dot (A.normal s t k) (contact A B)) :
    ∃ x, x ∈ A.interior s t ∧ x ∈ B.interior s t := by
  have hn0 := normal_unit hst A 0
  have hn1 := normal_unit hst A 1
  have hn2 := normal_unit hst A 2
  have hn3 := normal_unit hst A 3
  have habs0 := abs_dot_of_unit hn0 B.hc
  have habs1 := abs_dot_of_unit hn1 B.hc
  have habs2 := abs_dot_of_unit hn2 B.hc
  have habs3 := abs_dot_of_unit hn3 B.hc
  set d0 : ℝ := dot (A.normal s t 0) (contact A B)
  set d1 : ℝ := dot (A.normal s t 1) (contact A B)
  set d2 : ℝ := dot (A.normal s t 2) (contact A B)
  set d3 : ℝ := dot (A.normal s t 3) (contact A B)
  set m : ℝ := min d0 (min d1 (min d2 d3))
  have hm : 0 < m := lt_min (hopen 0) (lt_min (hopen 1) (lt_min (hopen 2) (hopen 3)))
  set ε : ℝ := m / 2
  have hε : 0 < ε := half_pos hm
  set x : Vec3 := fun j => contact A B j + ε * B.c j
  have hxA : x ∈ A.interior s t := by
    intro k
    have hkunit := normal_unit hst A k
    have habs := abs_dot_of_unit hkunit B.hc
    have hlow : -(1 : ℝ) ≤ dot (A.normal s t k) B.c := (abs_le.mp habs).1
    have hdot : dot (A.normal s t k) x =
        dot (A.normal s t k) (contact A B) + ε * dot (A.normal s t k) B.c := by
      have hx : x = fun j => contact A B j + ε * B.c j := rfl
      rw [hx]
      unfold dot
      ring
    have hdk : m ≤ dot (A.normal s t k) (contact A B) := by
      fin_cases k
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [hdot]
    have hεm : ε = m / 2 := rfl
    have hmul : -ε ≤ ε * dot (A.normal s t k) B.c := by
      have := mul_le_mul_of_nonneg_left hlow (le_of_lt hε)
      simpa using this
    linarith [hdk, hm, hεm, hmul]
  have hxcap : x ∈ Cap t B.c := by
    have hpB := (contact_dot A B hp).2.2
    have hpp := (contact_dot A B hp).1
    refine ⟨?_, ?_⟩
    · have : dot B.c x = dot B.c (contact A B) + ε * dot B.c B.c := by
        simp only [x]; unfold dot; ring
      rw [this, B.hc, hpB]
      linarith
    · have hxx : dot x x = 1 + ε + ε ^ 2 := by
        have : dot x x = dot (contact A B) (contact A B) + 2 * ε * dot (contact A B) B.c +
            ε ^ 2 * dot B.c B.c := by
          simp only [x]; unfold dot; ring
        rw [this, hpp, B.hc, dot_comm', hpB]; ring
      have hbx : dot B.c x = 1 / 2 + ε := by
        have : dot B.c x = dot B.c (contact A B) + ε * dot B.c B.c := by
          simp only [x]; unfold dot; ring
        rw [this, hpB, B.hc]; ring
      rw [ht, hxx, hbx]
      nlinarith
  exact ⟨x, hxA, cap_sub_interior hs0 ht0 hst B hxcap⟩

/-- **The neighbouring cap pins the spin.**  At the optimal inradius, any packing has, for
    every ordered pair of squares, a frame axis of the first equal to the inward unit
    tangent at the contact.  Equivalently, the edge through the contact point is the common
    tangent great circle.  A frame that fails this meets the neighbour cap, hence the
    neighbour square. -/
theorem n3_squares_forced_axis {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    (ht4 : t ^ 2 = 1 / 4) (Q : Fin 3 → RegSquare)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t)
    (i j : Fin 3) (hij : i ≠ j) :
    ∃ k : Fin 4, frameDir (Q i) k = fun α => -(axisToward (Q i) (Q j) α) := by
  have ht : t = 1 / 2 := t_eq_half ht0 ht4
  have hs : s = r3 / 2 := s_eq_r3_div_two hs0 hst ht
  have hcent := n3_squares_equality_centres hs0 ht0 hst ht4 Q hdisj
  have h01 := hcent.1
  have h02 := hcent.2.1
  have h12 := hcent.2.2.1
  have hp : dot (Q i).c (Q j).c = -1 / 2 := by
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | exact h01
      | exact h02
      | exact h12
      | rw [dot_comm']; exact h01
      | rw [dot_comm']; exact h02
      | rw [dot_comm']; exact h12
  by_contra hnone
  push_neg at hnone
  have hpos : ∀ k, 0 < dot ((Q i).normal s t k) (contact (Q i) (Q j)) := by
    intro k
    have hnn := normal_contact_nonneg hst ht hs (Q i) (Q j) hp k
    have hne := hnone k
    have hiff := (normal_contact_eq_zero_iff hst ht hs (Q i) (Q j) hp k).mp
    have hne0 : dot ((Q i).normal s t k) (contact (Q i) (Q j)) ≠ 0 := by
      intro hz
      exact hne (hiff hz)
    exact lt_of_le_of_ne hnn (Ne.symm hne0)
  obtain ⟨x, hxA, hxB⟩ := overlap_of_contact_interior hs0 ht0 hst ht (Q i) (Q j) hp hpos
  exact hdisj i j hij x hxA hxB

end SquaresN3
end SphereTriangles
