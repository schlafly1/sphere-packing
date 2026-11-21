/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  N = 3 congruent regular spherical squares: optimality of R* = arccos(1/√7).

  Model. A regular spherical square with inradius r (sin r = s, cos r = t, s² + t² = 1) is
  given by its centre `c` and an orthonormal tangent frame `e₁, e₂`; its four edge great
  circles have inward unit normals `s c ± t e₁`, `s c ± t e₂`, and its open interior is the
  open cone where all four normals are positive.  Its vertices are `t c + s(±e₁ ± e₂)`
  (normalised), so `cos² R = t² / (1 + s²)` (`vertex_cos_sq`), i.e. `tan R = √2 tan r`.

  Theorem (`n3_squares_bound`): three such squares with pairwise disjoint interiors have
  `t² ≥ 1/4` (r ≤ 60°), hence `cos² R ≥ 1/7`, i.e. `R ≤ arccos (1/√7)`.
  Theorem (`n3_squares_attained`): the prism configuration with `t = 1/2` is a valid packing.
  Proof: inscribed cap ⊂ square, disjoint caps ⇒ c_i·c_j ≤ 2t² − 1, and |Σ cᵢ|² ≥ 0.
-/
module

public import SphereTriangles.Basic
public meta import SphereTriangles.Basic


@[expose] public section

namespace SphereTriangles
namespace SquaresN3

lemma dot_lin (a b : ℝ) (u w x : Vec3) :
    dot (fun j => a * u j + b * w j) x = a * dot u x + b * dot w x := by
  unfold dot; ring

lemma dot_comm' (u v : Vec3) : dot u v = dot v u := by unfold dot; ring

/-- Bessel's inequality for an orthonormal pair. -/
lemma bessel (c e x : Vec3) (hc : dot c c = 1) (he : dot e e = 1) (hce : dot c e = 0) :
    (dot c x) ^ 2 + (dot e x) ^ 2 ≤ dot x x := by
  have h : 0 ≤ dot (fun j => x j - dot c x * c j - dot e x * e j)
      (fun j => x j - dot c x * c j - dot e x * e j) := by
    unfold dot
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have exp : dot (fun j => x j - dot c x * c j - dot e x * e j)
      (fun j => x j - dot c x * c j - dot e x * e j) =
      dot x x - 2 * (dot c x) ^ 2 - 2 * (dot e x) ^ 2 + (dot c x) ^ 2 * dot c c
        + 2 * dot c x * dot e x * dot c e + (dot e x) ^ 2 * dot e e := by
    unfold dot; ring
  rw [exp, hc, he, hce] at h; nlinarith

/-- Open cap of angular radius r around c, as a cone: `c·x > cos r · |x|`. -/
def Cap (t : ℝ) (c : Vec3) : Set Vec3 := {x | 0 < dot c x ∧ t ^ 2 * dot x x < (dot c x) ^ 2}

/-- The inscribed cap lies on the positive side of every edge normal `s c + t e`. -/
lemma cap_pos {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    (c e x : Vec3) (hc : dot c c = 1) (he : dot e e = 1) (hce : dot c e = 0)
    (hx : x ∈ Cap t c) : 0 < dot (fun j => s * c j + t * e j) x := by
  rw [dot_lin]
  obtain ⟨ha, hq⟩ := hx
  have hb := bessel c e x hc he hce
  set a := dot c x; set b := dot e x
  rcases le_or_gt 0 b with h | h
  · positivity
  · -- t² b² ≤ t²(q − a²) < a² − t² a² = s² a²
    have h1 : t ^ 2 * b ^ 2 < s ^ 2 * a ^ 2 := by nlinarith [sq_nonneg t]
    by_contra hn
    push_neg at hn
    have h2 : s * a ≤ t * (-b) := by linarith
    have h3 : 0 ≤ s * a := by positivity
    nlinarith [mul_self_le_mul_self h3 h2]

/-- A regular spherical square with edge-normal parameters `s = sin r`, `t = cos r`. -/
structure RegSquare where
  c : Vec3
  e₁ : Vec3
  e₂ : Vec3
  hc : dot c c = 1
  h₁ : dot e₁ e₁ = 1
  h₂ : dot e₂ e₂ = 1
  hc₁ : dot c e₁ = 0
  hc₂ : dot c e₂ = 0
  h₁₂ : dot e₁ e₂ = 0

def RegSquare.normal (s t : ℝ) (Q : RegSquare) : Fin 4 → Vec3 :=
  fun k =>
    Fin.cases (fun j => s * Q.c j + t * Q.e₁ j)
      (Fin.cases (fun j => s * Q.c j + (-t) * Q.e₁ j)
        (Fin.cases (fun j => s * Q.c j + t * Q.e₂ j)
          (fun _ => fun j => s * Q.c j + (-t) * Q.e₂ j))) k

@[simp] lemma normal_0 (s t : ℝ) (Q : RegSquare) :
    Q.normal s t 0 = fun j => s * Q.c j + t * Q.e₁ j := by unfold RegSquare.normal; rfl
@[simp] lemma normal_1 (s t : ℝ) (Q : RegSquare) :
    Q.normal s t 1 = fun j => s * Q.c j + (-t) * Q.e₁ j := by unfold RegSquare.normal; rfl
@[simp] lemma normal_2 (s t : ℝ) (Q : RegSquare) :
    Q.normal s t 2 = fun j => s * Q.c j + t * Q.e₂ j := by unfold RegSquare.normal; rfl
@[simp] lemma normal_3 (s t : ℝ) (Q : RegSquare) :
    Q.normal s t 3 = fun j => s * Q.c j + (-t) * Q.e₂ j := by unfold RegSquare.normal; rfl

def RegSquare.interior (s t : ℝ) (Q : RegSquare) : Set Vec3 :=
  {x | ∀ k, 0 < dot (Q.normal s t k) x}

/-- The vertex `t c + s e₁ + s e₂` lies on edges 1 and 3 and strictly inside edges 0, 2. -/
def RegSquare.vertex (s t : ℝ) (Q : RegSquare) : Vec3 :=
  fun j => t * Q.c j + s * (Q.e₁ j + Q.e₂ j)

lemma vertex_on_edges (s t : ℝ) (Q : RegSquare) :
    dot (Q.normal s t 1) (Q.vertex s t) = 0 ∧ dot (Q.normal s t 3) (Q.vertex s t) = 0 ∧
    dot (Q.normal s t 0) (Q.vertex s t) = 2 * s * t ∧
    dot (Q.normal s t 2) (Q.vertex s t) = 2 * s * t := by
  have a1 := Q.hc; have a2 := Q.h₁; have a3 := Q.h₂; have a4 := Q.hc₁; have a5 := Q.hc₂
  have a6 := Q.h₁₂
  have e1 := dot_comm' Q.e₁ Q.c; have e2 := dot_comm' Q.e₂ Q.c
  have e3 := dot_comm' Q.e₂ Q.e₁
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold RegSquare.vertex <;> simp only [normal_0, normal_1, normal_2, normal_3] <;>
  · have : ∀ (a b : ℝ) (u : Vec3), dot (fun j => a * Q.c j + b * u j)
        (fun j => t * Q.c j + s * (Q.e₁ j + Q.e₂ j)) =
        a * t * dot Q.c Q.c + a * s * (dot Q.c Q.e₁ + dot Q.c Q.e₂)
          + b * t * dot u Q.c + b * s * (dot u Q.e₁ + dot u Q.e₂) := by
      intro a b u; unfold dot; ring
    rw [this]; simp only [e1, e2, e3]; simp only [a1, a2, a3, a4, a5, a6]; ring

/-- Circumradius: `cos² R = (c·v)² / |v|² = t² / (1 + s²)`. -/
lemma vertex_cos_sq {s t : ℝ} (hst : s ^ 2 + t ^ 2 = 1) (Q : RegSquare) :
    dot (Q.vertex s t) (Q.vertex s t) = 1 + s ^ 2 ∧ dot Q.c (Q.vertex s t) = t := by
  have := Q.hc; have := Q.h₁; have := Q.h₂; have := Q.hc₁; have := Q.hc₂; have := Q.h₁₂
  constructor
  · have : dot (Q.vertex s t) (Q.vertex s t) = t ^ 2 * dot Q.c Q.c + s ^ 2 * dot Q.e₁ Q.e₁
        + s ^ 2 * dot Q.e₂ Q.e₂ + 2 * t * s * dot Q.c Q.e₁ + 2 * t * s * dot Q.c Q.e₂
        + 2 * s ^ 2 * dot Q.e₁ Q.e₂ := by unfold RegSquare.vertex dot; ring
    rw [this]; simp only [*]; linear_combination hst
  · have : dot Q.c (Q.vertex s t) = t * dot Q.c Q.c + s * (dot Q.c Q.e₁ + dot Q.c Q.e₂) := by
      unfold RegSquare.vertex dot; ring
    rw [this]; simp only [*]; ring

lemma cap_sub_interior {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    (Q : RegSquare) {x : Vec3} (hx : x ∈ Cap t Q.c) : x ∈ Q.interior s t := by
  intro k
  match k with
  | 0 => exact cap_pos hs ht hst _ _ x Q.hc Q.h₁ Q.hc₁ hx
  | 1 =>
    have := cap_pos hs ht hst Q.c (fun j => -Q.e₁ j) x Q.hc
      (by have h := Q.h₁; unfold dot at h ⊢; simp only [neg_mul_neg]; linarith)
      (by have h := Q.hc₁; unfold dot at h ⊢; simp only [mul_neg]; linarith) hx
    simp only [normal_0, normal_1, normal_2, normal_3]; convert this using 3; ring
  | 2 => exact cap_pos hs ht hst _ _ x Q.hc Q.h₂ Q.hc₂ hx
  | 3 =>
    have := cap_pos hs ht hst Q.c (fun j => -Q.e₂ j) x Q.hc
      (by have h := Q.h₂; unfold dot at h ⊢; simp only [neg_mul_neg]; linarith)
      (by have h := Q.hc₂; unfold dot at h ⊢; simp only [mul_neg]; linarith) hx
    simp only [normal_0, normal_1, normal_2, normal_3]; convert this using 3; ring

/-- Disjoint caps of radius r force `c₁·c₂ ≤ cos 2r = 2t² − 1`. -/
lemma centre_bound {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    (A B : RegSquare) (hdisj : ∀ x, x ∈ A.interior s t → x ∉ B.interior s t) :
    dot A.c B.c ≤ 2 * t ^ 2 - 1 := by
  by_contra hp
  push_neg at hp
  set p := dot A.c B.c
  have hBA : dot B.c A.c = p := dot_comm' _ _
  have ht1 : t ^ 2 ≤ 1 := by nlinarith
  set m : Vec3 := fun j => A.c j + B.c j
  have hmm : dot m m = 2 + 2 * p := by
    have : dot m m = dot A.c A.c + 2 * p + dot B.c B.c := by
      simp only [m, p]; unfold dot; ring
    rw [this, A.hc, B.hc]; ring
  have hAm : dot A.c m = 1 + p := by
    have : dot A.c m = dot A.c A.c + p := by simp only [m, p]; unfold dot; ring
    rw [this, A.hc]
  have hBm : dot B.c m = 1 + p := by
    have : dot B.c m = dot B.c A.c + dot B.c B.c := by simp only [m]; unfold dot; ring
    rw [this, B.hc, hBA]; ring
  have hp1 : 0 < 1 + p := by nlinarith [sq_nonneg t]
  have key : t ^ 2 * (2 + 2 * p) < (1 + p) ^ 2 := by nlinarith
  have hcapA : m ∈ Cap t A.c := ⟨by rw [hAm]; linarith, by rw [hAm, hmm]; exact key⟩
  have hcapB : m ∈ Cap t B.c := ⟨by rw [hBm]; linarith, by rw [hBm, hmm]; exact key⟩
  exact hdisj m (cap_sub_interior hs ht hst A hcapA) (cap_sub_interior hs ht hst B hcapB)

/-- **N = 3 squares, upper bound.** Three congruent regular spherical squares (inradius r with
    sin r = s, cos r = t) with pairwise disjoint interiors satisfy `cos r ≥ 1/2` (r ≤ 60°) and
    `cos² R = t²/(1+s²) ≥ 1/7`, i.e. circumradius `R ≤ arccos(1/√7) = arctan √6`. -/
theorem n3_squares_bound {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    (Q : Fin 3 → RegSquare)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t) :
    1 / 4 ≤ t ^ 2 ∧ 1 / 7 ≤ t ^ 2 / (1 + s ^ 2) := by
  have p01 := centre_bound hs ht hst (Q 0) (Q 1) (hdisj 0 1 (by decide))
  have p02 := centre_bound hs ht hst (Q 0) (Q 2) (hdisj 0 2 (by decide))
  have p12 := centre_bound hs ht hst (Q 1) (Q 2) (hdisj 1 2 (by decide))
  have hsum : 0 ≤ dot (fun j => (Q 0).c j + (Q 1).c j + (Q 2).c j)
      (fun j => (Q 0).c j + (Q 1).c j + (Q 2).c j) := by
    unfold dot
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have exp : dot (fun j => (Q 0).c j + (Q 1).c j + (Q 2).c j)
      (fun j => (Q 0).c j + (Q 1).c j + (Q 2).c j) = dot (Q 0).c (Q 0).c + dot (Q 1).c (Q 1).c
        + dot (Q 2).c (Q 2).c + 2 * dot (Q 0).c (Q 1).c + 2 * dot (Q 0).c (Q 2).c
        + 2 * dot (Q 1).c (Q 2).c := by unfold dot; ring
  rw [exp, (Q 0).hc, (Q 1).hc, (Q 2).hc] at hsum
  have h4 : 1 / 4 ≤ t ^ 2 := by linarith
  refine ⟨h4, ?_⟩
  rw [le_div_iff₀ (by positivity)]; nlinarith

/-- **Equality case (centres).** If the bound is attained (`t² = 1/4`, r = 60°), the three
    centres are pairwise at 120° and sum to zero (equilateral on a great circle). -/
theorem n3_squares_equality_centres {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hst : s ^ 2 + t ^ 2 = 1) (ht4 : t ^ 2 = 1 / 4) (Q : Fin 3 → RegSquare)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t) :
    dot (Q 0).c (Q 1).c = -1 / 2 ∧ dot (Q 0).c (Q 2).c = -1 / 2 ∧ dot (Q 1).c (Q 2).c = -1 / 2 ∧
      ∀ j, (Q 0).c j + (Q 1).c j + (Q 2).c j = 0 := by
  have p01 := centre_bound hs ht hst (Q 0) (Q 1) (hdisj 0 1 (by decide))
  have p02 := centre_bound hs ht hst (Q 0) (Q 2) (hdisj 0 2 (by decide))
  have p12 := centre_bound hs ht hst (Q 1) (Q 2) (hdisj 1 2 (by decide))
  rw [ht4] at p01 p02 p12
  have exp : dot (fun j => (Q 0).c j + (Q 1).c j + (Q 2).c j)
      (fun j => (Q 0).c j + (Q 1).c j + (Q 2).c j) = dot (Q 0).c (Q 0).c + dot (Q 1).c (Q 1).c
        + dot (Q 2).c (Q 2).c + 2 * dot (Q 0).c (Q 1).c + 2 * dot (Q 0).c (Q 2).c
        + 2 * dot (Q 1).c (Q 2).c := by unfold dot; ring
  rw [(Q 0).hc, (Q 1).hc, (Q 2).hc] at exp
  have hsum : 0 ≤ dot (fun j => (Q 0).c j + (Q 1).c j + (Q 2).c j)
      (fun j => (Q 0).c j + (Q 1).c j + (Q 2).c j) := by
    unfold dot
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have hz : dot (fun j => (Q 0).c j + (Q 1).c j + (Q 2).c j)
      (fun j => (Q 0).c j + (Q 1).c j + (Q 2).c j) = 0 := by linarith
  unfold dot at hz; beta_reduce at hz
  have a := mul_self_nonneg ((Q 0).c 0 + (Q 1).c 0 + (Q 2).c 0)
  have b := mul_self_nonneg ((Q 0).c 1 + (Q 1).c 1 + (Q 2).c 1)
  have c := mul_self_nonneg ((Q 0).c 2 + (Q 1).c 2 + (Q 2).c 2)
  intro j
  match j with
  | 0 => exact mul_self_eq_zero.1 (by linarith)
  | 1 => exact mul_self_eq_zero.1 (by linarith)
  | 2 => exact mul_self_eq_zero.1 (by linarith)

/-! ### The bound is attained: the right-prism configuration (t = 1/2, s = √3/2). -/

noncomputable def r3 : ℝ := Real.sqrt (Nat.cast 3)
lemma r3_sq : r3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma r3_pos : 0 < r3 := Real.sqrt_pos.2 (by norm_num)

noncomputable def prismSquare : Fin 3 → RegSquare
  | 0 => ⟨![1, 0, 0], ![0, 1, 0], ![0, 0, 1], by simp [dot], by simp [dot], by simp [dot],
      by simp [dot], by simp [dot], by simp [dot]⟩
  | 1 => ⟨![-1/2, r3/2, 0], ![-(r3/2), -1/2, 0], ![0, 0, 1],
      by simp [dot]; nlinarith [r3_sq], by simp [dot]; nlinarith [r3_sq], by simp [dot],
      by simp [dot]; ring, by simp [dot], by simp [dot]⟩
  | 2 => ⟨![-1/2, -(r3/2), 0], ![r3/2, -1/2, 0], ![0, 0, 1],
      by simp [dot]; nlinarith [r3_sq], by simp [dot]; nlinarith [r3_sq], by simp [dot],
      by simp [dot]; ring, by simp [dot], by simp [dot]⟩

lemma disj_of_opp {s t : ℝ} {A B : RegSquare} (k l : Fin 4)
    (h : ∀ j, A.normal s t k j = -(B.normal s t l j)) :
    ∀ x, x ∈ A.interior s t → x ∉ B.interior s t := by
  intro x hA hB
  have e : dot (A.normal s t k) x = -dot (B.normal s t l) x := by
    unfold dot; rw [h 0, h 1, h 2]; ring
  have := hA k; have := hB l; linarith

/-- **N = 3 squares, attainment.** With `s = √3/2, t = 1/2` (so `cos² R = 1/7`) the three prism
    squares have pairwise disjoint interiors (each pair shares a full edge). -/
theorem n3_squares_attained :
    (r3 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 ∧ (1 / 2 : ℝ) ^ 2 / (1 + (r3 / 2) ^ 2) = 1 / 7 ∧
    ∀ i j, i ≠ j → ∀ x, x ∈ (prismSquare i).interior (r3 / 2) (1 / 2) →
      x ∉ (prismSquare j).interior (r3 / 2) (1 / 2) := by
  have h34 : (r3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, r3_sq]; norm_num
  refine ⟨by rw [h34]; norm_num, by rw [h34]; norm_num, ?_⟩
  have d01 : ∀ x, x ∈ (prismSquare 0).interior (r3 / 2) (1 / 2) →
      x ∉ (prismSquare 1).interior (r3 / 2) (1 / 2) :=
    disj_of_opp 1 0 (fun j => by
      match j with
      | 0 => simp [normal_0, normal_1, normal_2, normal_3, prismSquare]; nlinarith [r3_sq]
      | 1 => simp [normal_0, normal_1, normal_2, normal_3, prismSquare]; nlinarith [r3_sq]
      | 2 => simp [normal_0, normal_1, normal_2, normal_3, prismSquare])
  have d12 : ∀ x, x ∈ (prismSquare 1).interior (r3 / 2) (1 / 2) →
      x ∉ (prismSquare 2).interior (r3 / 2) (1 / 2) :=
    disj_of_opp 1 0 (fun j => by
      match j with
      | 0 => simp [normal_0, normal_1, normal_2, normal_3, prismSquare]; nlinarith [r3_sq]
      | 1 => simp [normal_0, normal_1, normal_2, normal_3, prismSquare]; nlinarith [r3_sq]
      | 2 => simp [normal_0, normal_1, normal_2, normal_3, prismSquare])
  have d20 : ∀ x, x ∈ (prismSquare 2).interior (r3 / 2) (1 / 2) →
      x ∉ (prismSquare 0).interior (r3 / 2) (1 / 2) :=
    disj_of_opp 1 0 (fun j => by
      match j with
      | 0 => simp [normal_0, normal_1, normal_2, normal_3, prismSquare]; nlinarith [r3_sq]
      | 1 => simp [normal_0, normal_1, normal_2, normal_3, prismSquare]; nlinarith [r3_sq]
      | 2 => simp [normal_0, normal_1, normal_2, normal_3, prismSquare])
  intro i j hij x hi hj
  match i, j with
  | 0, 0 => exact hij rfl
  | 1, 1 => exact hij rfl
  | 2, 2 => exact hij rfl
  | 0, 1 => exact d01 x hi hj
  | 1, 0 => exact d01 x hj hi
  | 1, 2 => exact d12 x hi hj
  | 2, 1 => exact d12 x hj hi
  | 2, 0 => exact d20 x hi hj
  | 0, 2 => exact d20 x hj hi

/-- The right prism attains `cos² R = 1/7`. -/
theorem n3_squares_prism_exists :
    ∃ s t : ℝ, 0 < s ∧ 0 ≤ t ∧ s ^ 2 + t ^ 2 = 1 ∧ t ^ 2 / (1 + s ^ 2) = 1 / 7 ∧
      ∃ Q : Fin 3 → RegSquare,
        ∀ i j, i ≠ j → ∀ x, x ∈ (Q i).interior s t → x ∉ (Q j).interior s t := by
  refine ⟨r3 / 2, 1 / 2, div_pos r3_pos (by norm_num), by norm_num, n3_squares_attained.1,
    n3_squares_attained.2.1, prismSquare, n3_squares_attained.2.2⟩

end SquaresN3
end SphereTriangles
