/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Uniqueness of the optimal packing of six regular spherical squares.

  At `cos² R = 1/3` (so `s = t = √2/2`) the six centres have pairwise non-positive inner
  products. Six such unit vectors in `ℝ³` are `±u₀, ±u₁, ±u₂` for an orthonormal frame `u`.
  Each square then has a neighbour whose centre is orthogonal to its own; if neither frame
  axis of the square points at that neighbour, the point `c + λ f` with `λ` slightly above `1`
  lies in both open squares. So every square is a face of the cube in the frame `u`, and any
  two optimal packings differ by the orthogonal map taking one frame to the other.
-/
module

public import SphereTriangles.SquaresN6
public meta import SphereTriangles.SquaresN6


@[expose] public section

namespace SphereTriangles
namespace SquaresN6

open SquaresN3

/-! ### Orthonormal frames and Parseval -/

/-- Three vectors forming an orthonormal basis of `ℝ³`. -/
def Orthonormal3 (u : Fin 3 → Vec3) : Prop :=
  ∀ k l, dot (u k) (u l) = if k = l then 1 else 0

theorem parseval {u : Fin 3 → Vec3} (hu : Orthonormal3 u) (x y : Vec3) :
    dot x y = ∑ k, dot (u k) x * dot (u k) y := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k j => u k j
  have h1 : M * M.transpose = 1 := by
    ext k l
    have h := hu k l
    simp only [dot] at h
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_three]
    exact h
  have h2' : M.transpose * M = 1 := mul_eq_one_comm.mp h1
  have e : ∀ j j', u 0 j * u 0 j' + u 1 j * u 1 j' + u 2 j * u 2 j' =
      if j = j' then 1 else 0 := by
    intro j j'
    have h := congrFun (congrFun h2' j) j'
    simpa only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_three] using h
  have e00 := e 0 0; rw [if_pos rfl] at e00
  have e11 := e 1 1; rw [if_pos rfl] at e11
  have e22 := e 2 2; rw [if_pos rfl] at e22
  have e01 := e 0 1; rw [if_neg (by decide)] at e01
  have e02 := e 0 2; rw [if_neg (by decide)] at e02
  have e10 := e 1 0; rw [if_neg (by decide)] at e10
  have e12 := e 1 2; rw [if_neg (by decide)] at e12
  have e20 := e 2 0; rw [if_neg (by decide)] at e20
  have e21 := e 2 1; rw [if_neg (by decide)] at e21
  simp only [dot, Fin.sum_univ_three]
  linear_combination (-(x 0 * y 0)) * e00 + (-(x 1 * y 1)) * e11 + (-(x 2 * y 2)) * e22 +
    (-(x 0 * y 1)) * e01 + (-(x 0 * y 2)) * e02 + (-(x 1 * y 0)) * e10 +
    (-(x 1 * y 2)) * e12 + (-(x 2 * y 0)) * e20 + (-(x 2 * y 1)) * e21

theorem parseval3 {a b c : Vec3} (ha : dot a a = 1) (hb : dot b b = 1) (hc : dot c c = 1)
    (hab : dot a b = 0) (hac : dot a c = 0) (hbc : dot b c = 0) (x y : Vec3) :
    dot x y = dot a x * dot a y + dot b x * dot b y + dot c x * dot c y := by
  have hu : Orthonormal3 ![a, b, c] := by
    intro k l
    fin_cases k <;> fin_cases l <;>
      simp [ha, hb, hc, hab, hac, hbc, dot_comm b a, dot_comm c a, dot_comm c b]
  have h := parseval hu x y
  simpa [Fin.sum_univ_three] using h

/-! ### Small vector facts -/

lemma dot_self_nonneg (x : Vec3) : 0 ≤ dot x x := by
  simp only [dot]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

lemma dot_add_smul (w a b : Vec3) (r : ℝ) :
    dot w (fun j => a j + r * b j) = dot w a + r * dot w b := by
  simp only [dot]; ring

lemma dot_smul_right (w a : Vec3) (r : ℝ) :
    dot w (fun j => r * a j) = r * dot w a := by
  simp only [dot]; ring

lemma dot_negVec_left (a b : Vec3) : dot (negVec a) b = -dot a b := by
  simp only [negVec, dot]; ring

lemma dot_cross_left (a b : Vec3) : dot a (cross a b) = 0 := by
  simp only [cross, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

lemma dot_cross_right (a b : Vec3) : dot b (cross a b) = 0 := by
  simp only [cross, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

lemma dot_cross_left' (a b : Vec3) : dot (cross a b) a = 0 := by
  rw [dot_comm]; exact dot_cross_left a b

lemma dot_cross_right' (a b : Vec3) : dot (cross a b) b = 0 := by
  rw [dot_comm]; exact dot_cross_right a b

lemma eq_negVec_of_dot {a b : Vec3} (ha : dot a a = 1) (hb : dot b b = 1)
    (h : dot a b = -1) : b = negVec a := by
  have hsum := vec_eq_zero_of_dot (fun j => b j + a j) (by
    have : dot (fun j => b j + a j) (fun j => b j + a j) = dot b b + dot a a + 2 * dot a b := by
      simp only [dot]; ring
    rw [this, ha, hb, h]; norm_num)
  funext j
  have hj : b j + a j = 0 := congrFun hsum j
  show b j = -a j
  linarith

/-- Unit vectors with `(a·b)² = 1` are parallel: `a = (a·b) b`. -/
lemma eq_smul_of_dot_sq {a b : Vec3} (ha : dot a a = 1) (hb : dot b b = 1)
    (h : dot a b ^ 2 = 1) : a = fun j => dot a b * b j := by
  have hz := vec_eq_zero_of_dot (fun j => a j - dot a b * b j) (by
    have : dot (fun j => a j - dot a b * b j) (fun j => a j - dot a b * b j) =
        dot a a - 2 * dot a b * dot a b + dot a b ^ 2 * dot b b := by
      simp only [dot]; ring
    rw [this, ha, hb]; nlinarith [h])
  funext j
  have hj : a j - dot a b * b j = 0 := congrFun hz j
  linarith

lemma abs_dot_eq {a b : Vec3} (ha : dot a a = 1) (hb : dot b b = 1)
    (h : dot a b ^ 2 = 1) (x : Vec3) : |dot a x| = |dot b x| := by
  have he := eq_smul_of_dot_sq ha hb h
  have hx : dot a x = dot a b * dot b x := by
    conv_lhs => rw [he]
    simp only [dot]; ring
  rw [hx, abs_mul]
  rcases sq_eq_one_iff.mp h with h1 | h1 <;> rw [h1] <;> simp

/-! ### Six unit vectors with pairwise non-positive inner products -/

lemma pair_contra {am al lm ll : ℝ} (ham : am ≤ 0) (hal : al ≤ 0)
    (hm : 0 < am ^ 2 + lm ^ 2) (hl : 0 < al ^ 2 + ll ^ 2) (h : am * al + lm * ll ≤ 0)
    (hs : (0 < lm ∧ 0 < ll) ∨ (lm < 0 ∧ ll < 0) ∨ (lm = 0 ∧ ll = 0)) : False := by
  have hprod : 0 ≤ am * al := by nlinarith
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · nlinarith [mul_pos h1 h2]
  · nlinarith [mul_pos_of_neg_of_neg h1 h2]
  · subst h1; subst h2
    have ham' : am < 0 := lt_of_le_of_ne ham (by rintro rfl; norm_num at hm)
    have hal' : al < 0 := lt_of_le_of_ne hal (by rintro rfl; norm_num at hl)
    nlinarith [mul_pos_of_neg_of_neg ham' hal']

/-- Four plane vectors `aₘ u + lₘ e` with `aₘ ≤ 0`, nonzero, pairwise non-acute: impossible. -/
lemma four_contra (a l : Fin 4 → ℝ) (ha : ∀ m, a m ≤ 0) (hn : ∀ m, 0 < a m ^ 2 + l m ^ 2)
    (hp : ∀ m k, m ≠ k → a m * a k + l m * l k ≤ 0) : False := by
  have P : ∀ m k, m ≠ k →
      ¬((0 < l m ∧ 0 < l k) ∨ (l m < 0 ∧ l k < 0) ∨ (l m = 0 ∧ l k = 0)) :=
    fun m k hmk hs => pair_contra (ha m) (ha k) (hn m) (hn k) (hp m k hmk) hs
  let cls : Fin 4 → Fin 3 := fun m => if 0 < l m then 0 else if l m < 0 then 1 else 2
  have hc : ∀ m, (0 < l m ∧ cls m = 0) ∨ (l m < 0 ∧ cls m = 1) ∨ (l m = 0 ∧ cls m = 2) := by
    intro m
    rcases lt_trichotomy (l m) 0 with h | h | h
    · exact Or.inr (Or.inl ⟨h, by simp only [cls]; rw [if_neg (by linarith), if_pos h]⟩)
    · exact Or.inr (Or.inr ⟨h, by simp only [cls]; rw [if_neg (by linarith), if_neg (by linarith)]⟩)
    · exact Or.inl ⟨h, by simp only [cls]; rw [if_pos h]⟩
  obtain ⟨m, k, hmk, hcls⟩ := Fintype.exists_ne_map_eq_of_card_lt cls (by simp)
  rcases hc m with ⟨a1, b1⟩ | ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
  rcases hc k with ⟨a2, b2⟩ | ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
  rw [b1, b2] at hcls <;>
  first
  | exact absurd hcls (by decide)
  | exact P m k hmk (Or.inl ⟨a1, a2⟩)
  | exact P m k hmk (Or.inr (Or.inl ⟨a1, a2⟩))
  | exact P m k hmk (Or.inr (Or.inr ⟨a1, a2⟩))

/-- Five nonzero vectors in a plane cannot be pairwise non-acute. -/
lemma planar_five {n : Vec3} (hn : dot n n = 1) (p : Fin 5 → Vec3)
    (horth : ∀ k, dot n (p k) = 0) (hpos : ∀ k, 0 < dot (p k) (p k))
    (hnp : ∀ k l, k ≠ l → dot (p k) (p l) ≤ 0) : False := by
  obtain ⟨s, hs_def⟩ : ∃ s, s = Real.sqrt (dot (p 0) (p 0)) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hs_def]; exact Real.sqrt_pos.2 (hpos 0)
  have hs2 : s ^ 2 = dot (p 0) (p 0) := by rw [hs_def]; exact Real.sq_sqrt (hpos 0).le
  let u : Vec3 := fun j => (1 / s) * p 0 j
  have hu : dot u u = 1 := by
    have : dot u u = (1 / s) ^ 2 * dot (p 0) (p 0) := by simp only [u, dot]; ring
    rw [this, ← hs2]; field_simp
  have hnu : dot n u = 0 := by
    have : dot n u = (1 / s) * dot n (p 0) := by simp only [u, dot]; ring
    rw [this, horth 0]; ring
  let e := cross n u
  have hee : dot e e = 1 := by
    show dot (cross n u) (cross n u) = 1
    rw [cross_norm, hn, hu, hnu]; norm_num
  have pars := parseval3 hn hu hee hnu (dot_cross_left n u) (dot_cross_right n u)
  have hinv : 0 < 1 / s := by positivity
  apply four_contra (fun m => dot u (p m.succ)) (fun m => dot e (p m.succ))
  · intro m
    have h1 : dot u (p m.succ) = (1 / s) * dot (p 0) (p m.succ) := by simp only [u, dot]; ring
    have h2 := hnp 0 m.succ (Fin.succ_ne_zero m).symm
    show dot u (p m.succ) ≤ 0
    rw [h1]; nlinarith
  · intro m
    have h1 := pars (p m.succ) (p m.succ)
    rw [horth] at h1
    have h2 := hpos m.succ
    show 0 < dot u (p m.succ) ^ 2 + dot e (p m.succ) ^ 2
    nlinarith
  · intro m k hmk
    have h1 := pars (p m.succ) (p k.succ)
    rw [horth, horth] at h1
    have h2 := hnp m.succ k.succ (fun h => hmk (Fin.succ_injective _ h))
    show dot u (p m.succ) * dot u (p k.succ) + dot e (p m.succ) * dot e (p k.succ) ≤ 0
    linarith

/-- With six pairwise non-acute unit vectors, `-c 0` is one of them. -/
lemma antipode_zero (c : Fin 6 → Vec3) (hunit : ∀ i, dot (c i) (c i) = 1)
    (hnp : ∀ i j, i ≠ j → dot (c i) (c j) ≤ 0) : ∃ j, c j = negVec (c 0) := by
  by_contra hno
  push_neg at hno
  apply planar_five (hunit 0) (fun k => projOrth (c 0) (c k.succ))
  · intro k
    show dot (c 0) (projOrth (c 0) (c k.succ)) = 0
    rw [dot_projOrth, hunit 0]; ring
  · intro k
    show 0 < dot (projOrth (c 0) (c k.succ)) (projOrth (c 0) (c k.succ))
    have h0 := dot_self_nonneg (projOrth (c 0) (c k.succ))
    rw [projOrth_self _ _ (hunit 0), hunit] at h0 ⊢
    have hle : dot (c 0) (c k.succ) ≤ 0 := hnp 0 k.succ (Fin.succ_ne_zero k).symm
    by_contra hcon
    push_neg at hcon
    have hsq : dot (c 0) (c k.succ) ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq with h | h
    · linarith
    · exact hno k.succ (eq_negVec_of_dot (hunit 0) (hunit _) h)
  · intro k l hkl
    show dot (projOrth (c 0) (c k.succ)) (projOrth (c 0) (c l.succ)) ≤ 0
    rw [projOrth_dot _ _ _ (hunit 0)]
    have h0 := hnp k.succ l.succ (fun h => hkl (Fin.succ_injective _ h))
    have h1 := hnp 0 k.succ (Fin.succ_ne_zero k).symm
    have h2 := hnp 0 l.succ (Fin.succ_ne_zero l).symm
    nlinarith [mul_nonneg (neg_nonneg.mpr h1) (neg_nonneg.mpr h2)]

lemma antipode (c : Fin 6 → Vec3) (hunit : ∀ i, dot (c i) (c i) = 1)
    (hnp : ∀ i j, i ≠ j → dot (c i) (c j) ≤ 0) (i : Fin 6) : ∃ j, c j = negVec (c i) := by
  obtain ⟨j, hj⟩ := antipode_zero (fun k => c (Equiv.swap (0 : Fin 6) i k)) (fun k => hunit _)
    (fun a b hab => hnp _ _ (fun h => hab ((Equiv.swap (0 : Fin 6) i).injective h)))
  refine ⟨Equiv.swap (0 : Fin 6) i j, ?_⟩
  simpa [Equiv.swap_apply_left] using hj

lemma exists_ne_two : ∀ a b : Fin 6, ∃ i, i ≠ a ∧ i ≠ b := by decide

/-- The sign `+1` or `-1` named by a boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by cases b <;> simp [sgn]

/-- **Six pairwise non-acute unit vectors in `ℝ³` are `±u₀, ±u₁, ±u₂`** for an orthonormal
    frame `u`; moreover `u₀` and `u₁` are themselves among the vectors. -/
theorem six_frame (c : Fin 6 → Vec3) (hunit : ∀ i, dot (c i) (c i) = 1)
    (hnp : ∀ i j, i ≠ j → dot (c i) (c j) ≤ 0) :
    ∃ u : Fin 3 → Vec3, Orthonormal3 u ∧ (∃ a, u 0 = c a) ∧ (∃ b, u 1 = c b) ∧
      ∀ i, ∃ k : Fin 3, ∃ β : Bool, c i = fun j => sgn β * u k j := by
  obtain ⟨j0, hj0⟩ := antipode c hunit hnp 0
  have perp0 : ∀ m, m ≠ 0 → m ≠ j0 → dot (c 0) (c m) = 0 := by
    intro m hm0 hmj
    have h1 := hnp 0 m (Ne.symm hm0)
    have h2 := hnp j0 m (Ne.symm hmj)
    rw [hj0, dot_negVec_left] at h2
    linarith
  obtain ⟨i1, hi10, hi1j⟩ := exists_ne_two 0 j0
  have h01 := perp0 i1 hi10 hi1j
  obtain ⟨j1, hj1⟩ := antipode c hunit hnp i1
  have perp1 : ∀ m, m ≠ i1 → m ≠ j1 → dot (c i1) (c m) = 0 := by
    intro m hmi hmj
    have h1 := hnp i1 m (Ne.symm hmi)
    have h2 := hnp j1 m (Ne.symm hmj)
    rw [hj1, dot_negVec_left] at h2
    linarith
  have hcr : dot (cross (c 0) (c i1)) (cross (c 0) (c i1)) = 1 := by
    rw [cross_norm, hunit, hunit, h01]; norm_num
  refine ⟨![c 0, c i1, cross (c 0) (c i1)], ?_, ⟨0, rfl⟩, ⟨i1, rfl⟩, ?_⟩
  · intro k l
    fin_cases k <;> fin_cases l <;>
      simp [hunit, h01, dot_comm (c i1) (c 0), hcr, dot_cross_left, dot_cross_right,
        dot_cross_left', dot_cross_right']
  · intro m
    by_cases hm0 : m = 0
    · refine ⟨0, true, ?_⟩
      subst hm0; funext j; simp [sgn]
    by_cases hmj0 : m = j0
    · refine ⟨0, false, ?_⟩
      subst hmj0; rw [hj0]; funext j; simp [sgn, negVec]
    have hp0 := perp0 m hm0 hmj0
    by_cases hmi : m = i1
    · refine ⟨1, true, ?_⟩
      subst hmi; funext j; simp [sgn]
    by_cases hmj1 : m = j1
    · refine ⟨1, false, ?_⟩
      subst hmj1; rw [hj1]; funext j; simp [sgn, negVec]
    have hp1 := perp1 m hmi hmj1
    have hpar := parallel_to_cross (c 0) (c i1) (c m) (hunit 0) (hunit i1) h01 hp0 hp1
    have hl2 : dot (cross (c 0) (c i1)) (c m) ^ 2 = 1 := by
      have h := hunit m
      rw [hpar, dot_smul, hcr] at h
      nlinarith [h]
    rcases sq_eq_one_iff.mp hl2 with h | h
    · refine ⟨2, true, ?_⟩
      rw [hpar, h]; funext j; simp [sgn]
    · refine ⟨2, false, ?_⟩
      rw [hpar, h]; funext j; simp [sgn]

/-! ### Interiors at `s = t = √2/2` and the forced spin -/

lemma pos_of_h2_mul {A : ℝ} (h : 0 < h2 * A) : 0 < A := by
  by_contra hA; push_neg at hA; nlinarith [h2_pos]

lemma mem_interior_h2 (Q : RegSquare) (x : Vec3) :
    x ∈ Q.interior h2 h2 ↔ |dot Q.e₁ x| < dot Q.c x ∧ |dot Q.e₂ x| < dot Q.c x := by
  have d0 : dot (Q.normal h2 h2 0) x = h2 * (dot Q.c x + dot Q.e₁ x) := by
    simp only [normal_0, normal_1, normal_2, normal_3, dot]; ring
  have d1 : dot (Q.normal h2 h2 1) x = h2 * (dot Q.c x - dot Q.e₁ x) := by
    simp only [normal_0, normal_1, normal_2, normal_3, dot]; ring
  have d2 : dot (Q.normal h2 h2 2) x = h2 * (dot Q.c x + dot Q.e₂ x) := by
    simp only [normal_0, normal_1, normal_2, normal_3, dot]; ring
  have d3 : dot (Q.normal h2 h2 3) x = h2 * (dot Q.c x - dot Q.e₂ x) := by
    simp only [normal_0, normal_1, normal_2, normal_3, dot]; ring
  simp only [RegSquare.interior, Set.mem_setOf_eq]
  constructor
  · intro h
    have h0 := pos_of_h2_mul (d0 ▸ h 0)
    have h1 := pos_of_h2_mul (d1 ▸ h 1)
    have h2' := pos_of_h2_mul (d2 ▸ h 2)
    have h3 := pos_of_h2_mul (d3 ▸ h 3)
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨ha, hb⟩ k
    have ha' := abs_lt.mp ha
    have hb' := abs_lt.mp hb
    fin_cases k
    · show 0 < dot (Q.normal h2 h2 0) x
      rw [d0]; exact mul_pos h2_pos (by linarith)
    · show 0 < dot (Q.normal h2 h2 1) x
      rw [d1]; exact mul_pos h2_pos (by linarith)
    · show 0 < dot (Q.normal h2 h2 2) x
      rw [d2]; exact mul_pos h2_pos (by linarith)
    · show 0 < dot (Q.normal h2 h2 3) x
      rw [d3]; exact mul_pos h2_pos (by linarith)

/-- **Forced spin.** If two disjoint squares at `s = t = √2/2` have orthogonal centres, then a
    frame axis of the first is orthogonal to the second centre (so the other axis points at it). -/
theorem spin_forced (A B : RegSquare)
    (hdisj : ∀ x, x ∈ A.interior h2 h2 → x ∉ B.interior h2 h2)
    (hperp : dot A.c B.c = 0) :
    dot A.e₁ B.c * dot A.e₂ B.c = 0 := by
  by_contra hne
  obtain ⟨α, hα⟩ : ∃ α, dot A.e₁ B.c = α := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, dot A.e₂ B.c = β := ⟨_, rfl⟩
  rw [hα, hβ] at hne
  have hα0 : α ≠ 0 := fun h => hne (by rw [h]; ring)
  have hβ0 : β ≠ 0 := fun h => hne (by rw [h]; ring)
  have hsum : α * α + β * β = 1 := by
    have h := parseval3 A.hc A.h₁ A.h₂ A.hc₁ A.hc₂ A.h₁₂ B.c B.c
    rw [B.hc, hperp, hα, hβ] at h
    linarith
  have hαs : 0 < α * α := mul_self_pos.mpr hα0
  have hβs : 0 < β * β := mul_self_pos.mpr hβ0
  have hαlt : |α| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hβlt : |β| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  obtain ⟨m, hm⟩ : ∃ m, m = max |α| |β| := ⟨_, rfl⟩
  have hm1 : m < 1 := by rw [hm]; exact max_lt hαlt hβlt
  have hαm : |α| ≤ m := by rw [hm]; exact le_max_left _ _
  have hβm : |β| ≤ m := by rw [hm]; exact le_max_right _ _
  have hm0 : 0 ≤ m := le_trans (abs_nonneg α) hαm
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = (3 - m) / 2 := ⟨_, rfl⟩
  have hlam1 : 1 < lam := by rw [hlam]; linarith
  have hlam0 : 0 < lam := by linarith
  have hkey : lam * m < 1 := by
    rw [hlam]; nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - m) (by linarith : (0 : ℝ) < 2 - m)]
  have hlamα : lam * |α| < 1 := by nlinarith [mul_le_mul_of_nonneg_left hαm hlam0.le]
  have hlamβ : lam * |β| < 1 := by nlinarith [mul_le_mul_of_nonneg_left hβm hlam0.le]
  have hxA : (fun j => A.c j + lam * B.c j) ∈ A.interior h2 h2 := by
    rw [mem_interior_h2]
    have hc : dot A.c (fun j => A.c j + lam * B.c j) = 1 := by
      rw [dot_add_smul, A.hc, hperp]; ring
    have h1 : dot A.e₁ (fun j => A.c j + lam * B.c j) = lam * α := by
      rw [dot_add_smul, dot_comm A.e₁ A.c, A.hc₁, hα]; ring
    have h2' : dot A.e₂ (fun j => A.c j + lam * B.c j) = lam * β := by
      rw [dot_add_smul, dot_comm A.e₂ A.c, A.hc₂, hβ]; ring
    rw [hc, h1, h2', abs_mul, abs_mul, abs_of_pos hlam0]
    exact ⟨hlamα, hlamβ⟩
  have hxB : (fun j => A.c j + lam * B.c j) ∈ B.interior h2 h2 := by
    rw [mem_interior_h2]
    have hc : dot B.c (fun j => A.c j + lam * B.c j) = lam := by
      rw [dot_add_smul, dot_comm B.c A.c, hperp, B.hc]; ring
    have hγ : dot B.e₁ (fun j => A.c j + lam * B.c j) = dot B.e₁ A.c := by
      rw [dot_add_smul, dot_comm B.e₁ B.c, B.hc₁]; ring
    have hδ : dot B.e₂ (fun j => A.c j + lam * B.c j) = dot B.e₂ A.c := by
      rw [dot_add_smul, dot_comm B.e₂ B.c, B.hc₂]; ring
    have hpar := parseval3 B.hc B.h₁ B.h₂ B.hc₁ B.hc₂ B.h₁₂ A.c A.c
    obtain ⟨γ, hγd⟩ : ∃ γ, dot B.e₁ A.c = γ := ⟨_, rfl⟩
    obtain ⟨δ, hδd⟩ : ∃ δ, dot B.e₂ A.c = δ := ⟨_, rfl⟩
    rw [A.hc, dot_comm B.c A.c, hperp, hγd, hδd] at hpar
    have hγ1 : |γ| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by linarith [mul_self_nonneg δ])
    have hδ1 : |δ| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by linarith [mul_self_nonneg γ])
    rw [hc, hγ, hδ, hγd, hδd]
    exact ⟨lt_of_le_of_lt hγ1 hlam1, lt_of_le_of_lt hδ1 hlam1⟩
  exact hdisj _ hxA hxB

/-! ### Cube faces -/

/-- The open face of the cube in the frame `u` with centre `ε uₖ`:
    `|uₘ · x| < ε uₖ · x` for both `m ≠ k`. -/
def cubeFace (u : Fin 3 → Vec3) (k : Fin 3) (ε : ℝ) : Set Vec3 :=
  {x | ∀ m, m ≠ k → |dot (u m) x| < ε * dot (u k) x}

lemma third_index : ∀ k m : Fin 3, m ≠ k →
    ∃ l, l ≠ k ∧ l ≠ m ∧ ∀ m', m' ≠ k → m' = m ∨ m' = l := by decide

lemma face_eq {u : Fin 3 → Vec3} (hu : Orthonormal3 u) {c a b : Vec3}
    (hc : dot c c = 1) (ha : dot a a = 1) (hb : dot b b = 1)
    (hca : dot c a = 0) (hcb : dot c b = 0) (hab : dot a b = 0)
    {k m : Fin 3} {β : Bool} (hck : c = fun j => sgn β * u k j) (hmk : m ≠ k)
    (hbm : dot b (u m) = 0) (x : Vec3) :
    (|dot a x| < dot c x ∧ |dot b x| < dot c x) ↔ x ∈ cubeFace u k (sgn β) := by
  obtain ⟨l, hlk, hlm, hall⟩ := third_index k m hmk
  have hcdot : ∀ w, dot c w = sgn β * dot (u k) w := by
    intro w; rw [hck]; simp only [dot]; ring
  have huk : dot (u k) (u k) = 1 := by simpa using hu k k
  have hum : dot (u m) (u m) = 1 := by simpa using hu m m
  have hul : dot (u l) (u l) = 1 := by simpa using hu l l
  have hukm : dot (u k) (u m) = 0 := by simpa [Ne.symm hmk] using hu k m
  have hukl : dot (u k) (u l) = 0 := by simpa [Ne.symm hlk] using hu k l
  have huml : dot (u m) (u l) = 0 := by simpa [Ne.symm hlm] using hu m l
  have ham : dot a (u m) ^ 2 = 1 := by
    have h := parseval3 hc ha hb hca hcb hab (u m) (u m)
    rw [hum, hcdot, hukm, hbm] at h
    nlinarith [h]
  have hbk : dot b (u k) = 0 := by
    have h := hcb
    rw [hcdot] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (sgn_ne_zero β)
    · rw [dot_comm]; exact h'
  have hbl : dot b (u l) ^ 2 = 1 := by
    have h := parseval3 huk hum hul hukm hukl huml b b
    rw [hb, dot_comm (u k) b, hbk, dot_comm (u m) b, hbm, dot_comm (u l) b] at h
    nlinarith [h]
  have hax := abs_dot_eq ha hum ham x
  have hbx := abs_dot_eq hb hul hbl x
  simp only [cubeFace, Set.mem_setOf_eq]
  rw [hax, hbx, hcdot]
  constructor
  · rintro ⟨h1, h2'⟩ m' hm'
    rcases hall m' hm' with rfl | rfl
    · exact h1
    · exact h2'
  · intro h
    exact ⟨h m hmk, h l hlk⟩

lemma interior_eq_cubeFace {u : Fin 3 → Vec3} (hu : Orthonormal3 u) (A : RegSquare)
    {k m : Fin 3} {β : Bool} (hck : A.c = fun j => sgn β * u k j) (hmk : m ≠ k)
    (hspin : dot A.e₁ (u m) * dot A.e₂ (u m) = 0) :
    A.interior h2 h2 = cubeFace u k (sgn β) := by
  ext x
  rw [mem_interior_h2]
  rcases mul_eq_zero.mp hspin with h | h
  · rw [and_comm]
    exact face_eq hu A.hc A.h₂ A.h₁ A.hc₂ A.hc₁ (by rw [dot_comm]; exact A.h₁₂) hck hmk h x
  · exact face_eq hu A.hc A.h₁ A.h₂ A.hc₁ A.hc₂ A.h₁₂ hck hmk h x

/-! ### Classification and uniqueness -/

lemma st_eq {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    (heq : t ^ 2 / (1 + s ^ 2) = 1 / 3) : s = h2 ∧ t = h2 := by
  have hden : (1 + s ^ 2) ≠ 0 := by positivity
  rw [div_eq_iff hden] at heq
  have ht2 : t ^ 2 = 1 / 2 := by linarith
  have hs2 : s ^ 2 = 1 / 2 := by linarith
  have hh := h2_sq
  have hp := h2_pos
  constructor
  · have h : (s - h2) * (s + h2) = 0 := by nlinarith
    rcases mul_eq_zero.mp h with h | h <;> linarith
  · have h : (t - h2) * (t + h2) = 0 := by nlinarith
    rcases mul_eq_zero.mp h with h | h <;> linarith

lemma centres_nonpos (Q : Fin 6 → RegSquare)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior h2 h2 → x ∉ (Q j).interior h2 h2) :
    ∀ i j, i ≠ j → dot (Q i).c (Q j).c ≤ 0 := by
  intro i j hij
  have h := centre_bound h2_pos h2_pos.le (by rw [h2_sq]; norm_num) (Q i) (Q j) (hdisj i j hij)
  rw [h2_sq] at h; linarith

/-- **N = 6 squares, classification.** Every packing of six congruent regular squares at the
    bound `cos² R = 1/3` is the cube: there is an orthonormal frame `u` such that each square
    has centre `±uₖ` and open interior equal to the corresponding open cube face. -/
theorem n6_squares_cube {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    (heq : t ^ 2 / (1 + s ^ 2) = 1 / 3) (Q : Fin 6 → RegSquare)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t) :
    ∃ u : Fin 3 → Vec3, Orthonormal3 u ∧ ∀ i, ∃ k : Fin 3, ∃ β : Bool,
      (Q i).c = (fun j => sgn β * u k j) ∧ (Q i).interior s t = cubeFace u k (sgn β) := by
  obtain ⟨rfl, rfl⟩ := st_eq hs ht hst heq
  have hnp := centres_nonpos Q hdisj
  obtain ⟨u, hu, ⟨a, ha⟩, ⟨b, hb⟩, hcl⟩ :=
    six_frame (fun i => (Q i).c) (fun i => (Q i).hc) hnp
  refine ⟨u, hu, fun i => ?_⟩
  obtain ⟨k, β, hk⟩ := hcl i
  have hk' : (Q i).c = fun j => sgn β * u k j := hk
  refine ⟨k, β, hk', ?_⟩
  have key : ∀ (m : Fin 3) (j : Fin 6), m ≠ k → u m = (Q j).c →
      (Q i).interior h2 h2 = cubeFace u k (sgn β) := by
    intro m j hmk hj
    have hperp : dot (Q i).c (Q j).c = 0 := by
      rw [hk', ← hj, dot_smul_left]
      have h := hu k m
      rw [if_neg (Ne.symm hmk)] at h
      rw [h]; ring
    have hij : i ≠ j := by
      intro h; subst h; rw [(Q i).hc] at hperp; norm_num at hperp
    have hsp := spin_forced (Q i) (Q j) (hdisj i j hij) hperp
    rw [← hj] at hsp
    exact interior_eq_cubeFace hu (Q i) hk' hmk hsp
  by_cases hk0 : k = 0
  · exact key 1 b (by rw [hk0]; decide) hb
  · exact key 0 a (Ne.symm hk0) ha

/-- The linear map sending the frame `u` to the frame `v`: `x ↦ Σₖ (uₖ · x) vₖ`. -/
def frameMap (u v : Fin 3 → Vec3) (x : Vec3) : Vec3 := fun j => ∑ k, dot (u k) x * v k j

lemma dot_frameMap {u v : Fin 3 → Vec3} (hv : Orthonormal3 v) (m : Fin 3) (x : Vec3) :
    dot (v m) (frameMap u v x) = dot (u m) x := by
  have h : dot (v m) (frameMap u v x) = ∑ k, dot (u k) x * dot (v m) (v k) := by
    simp only [frameMap, dot, Fin.sum_univ_three]; ring
  rw [h]
  simp [hv m]

lemma ext_frame {u : Fin 3 → Vec3} (hu : Orthonormal3 u) {v w : Vec3}
    (h : ∀ m, dot (u m) v = dot (u m) w) : v = w := by
  have hz := vec_eq_zero_of_dot (fun j => v j - w j) (by
    rw [parseval hu]
    have h0 : ∀ m, dot (u m) (fun j => v j - w j) = 0 := fun m => by
      have : dot (u m) (fun j => v j - w j) = dot (u m) v - dot (u m) w := by
        simp only [dot]; ring
      rw [this, h m]; ring
    simp [h0])
  funext j
  have hj : v j - w j = 0 := congrFun hz j
  linarith

lemma frameMap_isometry {u v : Fin 3 → Vec3} (hu : Orthonormal3 u) (hv : Orthonormal3 v)
    (x y : Vec3) : dot (frameMap u v x) (frameMap u v y) = dot x y := by
  rw [parseval hv (frameMap u v x) (frameMap u v y), parseval hu x y]
  simp only [dot_frameMap hv]

lemma frameMap_smul {u v : Fin 3 → Vec3} (hu : Orthonormal3 u) (hv : Orthonormal3 v)
    (k : Fin 3) (r : ℝ) : frameMap u v (fun j => r * u k j) = fun j => r * v k j := by
  apply ext_frame hv
  intro m
  rw [dot_frameMap hv, dot_smul_right, dot_smul_right, hu m k, hv m k]

lemma frameMap_cubeFace {u v : Fin 3 → Vec3} (hu : Orthonormal3 u) (hv : Orthonormal3 v)
    (k : Fin 3) (ε : ℝ) : frameMap u v '' cubeFace u k ε = cubeFace v k ε := by
  ext y
  simp only [Set.mem_image, cubeFace, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩ m hm
    rw [dot_frameMap hv, dot_frameMap hv]; exact hx m hm
  · intro hy
    refine ⟨frameMap v u y, fun m hm => ?_, ?_⟩
    · rw [dot_frameMap hu, dot_frameMap hu]; exact hy m hm
    · apply ext_frame hv
      intro m
      rw [dot_frameMap hv, dot_frameMap hu]

/-- **N = 6 squares, uniqueness.** Any two packings of six congruent regular squares at the
    bound `cos² R = 1/3` differ by an orthogonal map `R` of `ℝ³` and a relabelling `σ`:
    `R` carries the centre and the open interior of square `i` of the first packing onto those
    of square `σ i` of the second. -/
theorem n6_squares_unique {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    (heq : t ^ 2 / (1 + s ^ 2) = 1 / 3) (Q Q' : Fin 6 → RegSquare)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t)
    (hdisj' : ∀ i j, i ≠ j → ∀ x, x ∈ (Q' i).interior s t → x ∉ (Q' j).interior s t) :
    ∃ R : Vec3 → Vec3, (∀ x y, dot (R x) (R y) = dot x y) ∧
      ∃ σ : Equiv.Perm (Fin 6), ∀ i,
        (Q' (σ i)).c = R (Q i).c ∧ (Q' (σ i)).interior s t = R '' (Q i).interior s t := by
  obtain ⟨u, hu, hQ⟩ := n6_squares_cube hs ht hst heq Q hdisj
  obtain ⟨v, hv, hQ'⟩ := n6_squares_cube hs ht hst heq Q' hdisj'
  obtain ⟨rfl, rfl⟩ := st_eq hs ht hst heq
  choose k β hc hint using hQ
  choose k' β' hc' hint' using hQ'
  have inj : ∀ (P : Fin 6 → RegSquare)
      (_ : ∀ i j, i ≠ j → ∀ x, x ∈ (P i).interior h2 h2 → x ∉ (P j).interior h2 h2)
      (w : Fin 3 → Vec3) (kk : Fin 6 → Fin 3) (bb : Fin 6 → Bool)
      (_ : ∀ i, (P i).c = fun j => sgn (bb i) * w (kk i) j),
      Function.Bijective (fun i => (kk i, bb i)) := by
    intro P hP w kk bb hcP
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij => ?_, by simp⟩
    simp only [Prod.mk.injEq] at hij
    by_contra hne
    have hcc : (P i).c = (P j).c := by rw [hcP i, hcP j, hij.1, hij.2]
    have h := centres_nonpos P hP i j hne
    rw [← hcc, (P i).hc] at h
    norm_num at h
  let e := Equiv.ofBijective _ (inj Q hdisj u k β hc)
  let e' := Equiv.ofBijective _ (inj Q' hdisj' v k' β' hc')
  let σ : Equiv.Perm (Fin 6) := e.trans e'.symm
  refine ⟨frameMap u v, frameMap_isometry hu hv, σ, fun i => ?_⟩
  have hσ : (k' (σ i), β' (σ i)) = (k i, β i) := e'.apply_symm_apply (e i)
  simp only [Prod.mk.injEq] at hσ
  refine ⟨?_, ?_⟩
  · rw [hc' (σ i), hc i, frameMap_smul hu hv, hσ.1, hσ.2]
  · rw [hint' (σ i), hint i, frameMap_cubeFace hu hv, hσ.1, hσ.2]

end SquaresN6
end SphereTriangles
