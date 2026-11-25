/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Overlap lemmas for the N = 19 local-optimality argument.

  Each lemma derives `¬ DisjointInteriors T₁ T₂` from finitely many strict sign conditions, so that
  disjointness of two triangles near a contact forces a polynomial inequality ("outer approximation").

  * `not_disjoint_of_cone_point`: a vector strictly inside all six inward half-spaces.
  * `not_disjoint_of_closed_point` (L1): a vector in the closed cone of `T₁` strictly inside `T₂`.
  * `vertex_outside_of_disjoint`: the vertex-on-edge constraint is necessary.
  * `not_disjoint_of_crossing` (L2): two edges that cross strictly (four points in an open hemisphere).
  * `shared_edge_of_disjoint`: for a nearly shared edge, both endpoints of one edge lie outside-or-on
    the other triangle's edge.
-/
module

public import SphereTriangles.Basic
public meta import SphereTriangles.Basic

@[expose] public section

namespace SphereTriangles
namespace N19Opt

open SphericalTriangle Filter Topology

/-- The linear combination `a x + b y`. -/
def lin (a : ℝ) (x : Vec3) (b : ℝ) (y : Vec3) : Vec3 := fun m => a * x m + b * y m

lemma dot_lin (n x y : Vec3) (a b : ℝ) : dot n (lin a x b y) = a * dot n x + b * dot n y := by
  simp only [dot, lin]; ring

/-- A vector strictly inside all six inward half-spaces gives a common interior point. -/
theorem not_disjoint_of_cone_point (T₁ T₂ : SphericalTriangle) (y : Vec3)
    (h₁ : ∀ k, 0 < dot (T₁.edgeNormal k) y) (h₂ : ∀ k, 0 < dot (T₂.edgeNormal k) y) :
    ¬ DisjointInteriors T₁ T₂ := by
  have hyy : 0 < dot y y := by
    by_contra hle
    push Not at hle
    have h0 : y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 := by
      simp only [dot] at hle
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
    have := h₁ 0
    simp only [dot, h0.1, h0.2.1, h0.2.2, mul_zero, add_zero] at this
    exact lt_irrefl _ this
  set s := Real.sqrt (dot y y) with hs
  have hspos : 0 < s := Real.sqrt_pos.2 hyy
  have hss : s * s = dot y y := Real.mul_self_sqrt hyy.le
  set z : Vec3 := fun m => y m / s with hz_def
  have hdz : ∀ n, dot n z = dot n y / s := by
    intro n; simp only [dot, hz_def]; field_simp
  have hz : z ∈ UnitSphere := by
    show dot z z = 1
    have : dot z z = dot y y / (s * s) := by simp only [dot, hz_def]; field_simp
    rw [this, hss]; exact div_self hyy.ne'
  intro hd
  rw [DisjointInteriors, Set.disjoint_left] at hd
  exact hd ⟨hz, fun k => by rw [hdz]; exact div_pos (h₁ k) hspos⟩
    ⟨hz, fun k => by rw [hdz]; exact div_pos (h₂ k) hspos⟩

/-- `a + ε b > 0` for all small `ε > 0`, if `a > 0`, or if `a = 0` and `b > 0`. -/
lemma eventually_pos (a b : ℝ) (h : 0 < a ∨ (a = 0 ∧ 0 < b)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a + ε * b := by
  rcases h with ha | ⟨ha, hb⟩
  · have hc : Continuous (fun ε : ℝ => a + ε * b) := by fun_prop
    have h0 : (0 : ℝ) < a + 0 * b := by simpa using ha
    exact (hc.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [ha, zero_add]; exact mul_pos hε hb

lemma eventually_pos3 (a b : Fin 3 → ℝ) (h : ∀ k, 0 < a k ∨ (a k = 0 ∧ 0 < b k)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k, 0 < a k + ε * b k :=
  eventually_all.2 fun k => eventually_pos _ _ (h k)

/-- Edge normal `k` is the cross product of the two endpoints of edge `k`. -/
lemma edgeNormal_eq (T : SphericalTriangle) (k : Fin 3) :
    T.edgeNormal k = cross (T.v (k + 1)) (T.v (k + 2)) := by
  fin_cases k <;> rfl

/-- Edge normals against a combination of the endpoints of edge `k`. -/
lemma dot_edgeNormal_edge (T : SphericalTriangle) (k : Fin 3) (a b : ℝ) :
    dot (T.edgeNormal k) (lin a (T.v (k + 1)) b (T.v (k + 2))) = 0 ∧
    dot (T.edgeNormal (k + 1)) (lin a (T.v (k + 1)) b (T.v (k + 2))) =
      a * det3 (T.v 0) (T.v 1) (T.v 2) ∧
    dot (T.edgeNormal (k + 2)) (lin a (T.v (k + 1)) b (T.v (k + 2))) =
      b * det3 (T.v 0) (T.v 1) (T.v 2) := by
  fin_cases k <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    simp [lin, dot, det3, cross] <;> ring

lemma dot_edgeNormal_ends (T : SphericalTriangle) (k : Fin 3) :
    dot (T.edgeNormal k) (T.v (k + 1)) = 0 ∧ dot (T.edgeNormal k) (T.v (k + 2)) = 0 := by
  fin_cases k <;> refine ⟨?_, ?_⟩ <;> simp [dot, cross] <;> ring

lemma fin3_cases (k j : Fin 3) : j = k ∨ j = k + 1 ∨ j = k + 2 := by
  fin_cases k <;> fin_cases j <;> decide

/-- A vertex lies in the closed cone of its own triangle. -/
lemma dot_edgeNormal_vertex_nonneg (T : SphericalTriangle) (a j : Fin 3) :
    0 ≤ dot (T.edgeNormal j) (T.v a) := by
  have hdet := T.pos_oriented
  have key : dot (T.edgeNormal j) (T.v a) = if j = a then det3 (T.v 0) (T.v 1) (T.v 2) else 0 := by
    fin_cases a <;> fin_cases j <;> simp [dot, det3, cross] <;> ring
  rw [key]; split_ifs <;> linarith

/-- **L1.** A vector in the closed cone of `T₁` that is strictly inside the three half-spaces of
    `T₂` forces an overlap. -/
theorem not_disjoint_of_closed_point (T₁ T₂ : SphericalTriangle) (x : Vec3)
    (h₁ : ∀ k, 0 ≤ dot (T₁.edgeNormal k) x) (h₂ : ∀ k, 0 < dot (T₂.edgeNormal k) x) :
    ¬ DisjointInteriors T₁ T₂ := by
  set c : Vec3 := fun m => T₁.v 0 m + T₁.v 1 m + T₁.v 2 m with hc_def
  have hdet := T₁.pos_oriented
  have hc : ∀ k, dot (T₁.edgeNormal k) c = det3 (T₁.v 0) (T₁.v 1) (T₁.v 2) := by
    intro k; fin_cases k <;> simp [hc_def, dot, det3, cross] <;> ring
  obtain ⟨ε, hk, hε⟩ := ((eventually_pos3 (fun k => dot (T₂.edgeNormal k) x)
    (fun k => dot (T₂.edgeNormal k) c) (fun k => Or.inl (h₂ k))).and self_mem_nhdsWithin).exists
  have hε' : (0 : ℝ) < ε := hε
  apply not_disjoint_of_cone_point T₁ T₂ (lin 1 x ε c)
  · intro k; rw [dot_lin, hc]; nlinarith [h₁ k, mul_pos hε' hdet]
  · intro k; rw [dot_lin, one_mul]; exact hk k

/-- **Vertex-on-edge necessity.** If vertex `a` of `T₁` is strictly inside the two other edge
    half-spaces of `T₂`, disjointness forces it outside-or-on edge `e` of `T₂`. -/
theorem vertex_outside_of_disjoint (T₁ T₂ : SphericalTriangle) (a e : Fin 3)
    (hother : ∀ j, j ≠ e → 0 < dot (T₂.edgeNormal j) (T₁.v a))
    (hd : DisjointInteriors T₁ T₂) : dot (T₂.edgeNormal e) (T₁.v a) ≤ 0 := by
  by_contra hpos
  push Not at hpos
  refine not_disjoint_of_closed_point T₁ T₂ (T₁.v a) (dot_edgeNormal_vertex_nonneg T₁ a) ?_ hd
  intro j
  by_cases hj : j = e
  · subst hj; exact hpos
  · exact hother j hj


/-- The two forms of `(A₀ × A₁) × (B₀ × B₁)`. -/
lemma cross_cross_forms (A₀ A₁ B₀ B₁ : Vec3) :
    (fun m => det3 A₀ A₁ B₁ * B₀ m - det3 A₀ A₁ B₀ * B₁ m) =
      (fun m => det3 B₀ B₁ A₀ * A₁ m - det3 B₀ B₁ A₁ * A₀ m) := by
  funext m; fin_cases m <;> simp [det3, dot, cross] <;> ring

/-- Core of L2: strictly crossing segments in an open hemisphere meet at a point that is a positive
    combination of both pairs of endpoints. -/
lemma crossing_point (A₀ A₁ B₀ B₁ h : Vec3)
    (hp : det3 A₀ A₁ B₀ * det3 A₀ A₁ B₁ < 0) (hq : det3 B₀ B₁ A₀ * det3 B₀ B₁ A₁ < 0)
    (hA₀ : 0 < dot h A₀) (hA₁ : 0 < dot h A₁) (hB₀ : 0 < dot h B₀) (hB₁ : 0 < dot h B₁) :
    ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ lin a A₀ b A₁ = lin c B₀ d B₁ := by
  have hLm : ∀ m, det3 A₀ A₁ B₁ * B₀ m - det3 A₀ A₁ B₀ * B₁ m =
      det3 B₀ B₁ A₀ * A₁ m - det3 B₀ B₁ A₁ * A₀ m :=
    fun m => congrFun (cross_cross_forms A₀ A₁ B₀ B₁) m
  generalize det3 A₀ A₁ B₀ = p₀ at *
  generalize det3 A₀ A₁ B₁ = p₁ at *
  generalize det3 B₀ B₁ A₀ = q₀ at *
  generalize det3 B₀ B₁ A₁ = q₁ at *
  have hdotL : p₁ * dot h B₀ - p₀ * dot h B₁ = q₀ * dot h A₁ - q₁ * dot h A₀ := by
    simp only [dot]; linear_combination h 0 * hLm 0 + h 1 * hLm 1 + h 2 * hLm 2
  have hp₀ : p₀ ≠ 0 := by intro h0; rw [h0, zero_mul] at hp; exact lt_irrefl _ hp
  have hq₀ : q₀ ≠ 0 := by intro h0; rw [h0, zero_mul] at hq; exact lt_irrefl _ hq
  rcases lt_or_gt_of_ne hp₀ with hp0 | hp0 <;> rcases lt_or_gt_of_ne hq₀ with hq0 | hq0
  · have hp1 : 0 < p₁ := pos_of_mul_neg_right hp hp0.le
    have hq1 : 0 < q₁ := pos_of_mul_neg_right hq hq0.le
    have := mul_pos hp1 hB₀; have := mul_pos (neg_pos.2 hp0) hB₁
    have := mul_pos hq1 hA₀; have := mul_pos (neg_pos.2 hq0) hA₁
    exfalso; linarith
  · have hp1 : 0 < p₁ := pos_of_mul_neg_right hp hp0.le
    have hq1 : q₁ < 0 := neg_of_mul_neg_right hq hq0.le
    refine ⟨-q₁, q₀, p₁, -p₀, by linarith, hq0, hp1, by linarith, ?_⟩
    funext m; simp only [lin]; linarith [hLm m]
  · have hp1 : p₁ < 0 := neg_of_mul_neg_right hp hp0.le
    have hq1 : 0 < q₁ := pos_of_mul_neg_right hq hq0.le
    refine ⟨q₁, -q₀, -p₁, p₀, hq1, by linarith, by linarith, hp0, ?_⟩
    funext m; simp only [lin]; linarith [hLm m]
  · have hp1 : p₁ < 0 := neg_of_mul_neg_right hp hp0.le
    have hq1 : q₁ < 0 := neg_of_mul_neg_right hq hq0.le
    have := mul_pos (neg_pos.2 hp1) hB₀; have := mul_pos hp0 hB₁
    have := mul_pos (neg_pos.2 hq1) hA₀; have := mul_pos hq0 hA₁
    exfalso; linarith

/-- **L2 (strict edge crossing).** Let `A₀A₁` be edge `k` of `T₁` and `B₀B₁` edge `l` of `T₂`.
    If `B₀, B₁` are strictly on opposite sides of the plane of `A₀A₁`, `A₀, A₁` strictly on
    opposite sides of the plane of `B₀B₁`, and all four lie in an open hemisphere, the interiors
    of `T₁` and `T₂` overlap. -/
theorem not_disjoint_of_crossing (T₁ T₂ : SphericalTriangle) (k l : Fin 3) (h : Vec3)
    (hp : det3 (T₁.v (k + 1)) (T₁.v (k + 2)) (T₂.v (l + 1)) *
      det3 (T₁.v (k + 1)) (T₁.v (k + 2)) (T₂.v (l + 2)) < 0)
    (hq : det3 (T₂.v (l + 1)) (T₂.v (l + 2)) (T₁.v (k + 1)) *
      det3 (T₂.v (l + 1)) (T₂.v (l + 2)) (T₁.v (k + 2)) < 0)
    (hA₀ : 0 < dot h (T₁.v (k + 1))) (hA₁ : 0 < dot h (T₁.v (k + 2)))
    (hB₀ : 0 < dot h (T₂.v (l + 1))) (hB₁ : 0 < dot h (T₂.v (l + 2))) :
    ¬ DisjointInteriors T₁ T₂ := by
  obtain ⟨a, b, c, d, ha, hb, hc, hdd, hX⟩ := crossing_point _ _ _ _ h hp hq hA₀ hA₁ hB₀ hB₁
  have hd₁ := T₁.pos_oriented
  have hd₂ := T₂.pos_oriented
  obtain ⟨e₁, f₁, g₁⟩ := dot_edgeNormal_edge T₁ k a b
  obtain ⟨e₂, f₂, g₂⟩ := dot_edgeNormal_edge T₂ l c d
  obtain ⟨hn₁A₀, hn₁A₁⟩ := dot_edgeNormal_ends T₁ k
  obtain ⟨hn₂B₀, hn₂B₁⟩ := dot_edgeNormal_ends T₂ l
  have hn₁ : ∀ x, dot (T₁.edgeNormal k) x = det3 (T₁.v (k + 1)) (T₁.v (k + 2)) x := by
    intro x; rw [edgeNormal_eq]; rfl
  have hn₂ : ∀ x, dot (T₂.edgeNormal l) x = det3 (T₂.v (l + 1)) (T₂.v (l + 2)) x := by
    intro x; rw [edgeNormal_eq]; rfl
  rw [← hX] at e₂ f₂ g₂
  -- perturbation direction Z = p₀ B₀ + p₁ B₁ + q₀ A₀ + q₁ A₁
  have hp₀ : det3 (T₁.v (k + 1)) (T₁.v (k + 2)) (T₂.v (l + 1)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hp; exact lt_irrefl _ hp
  have hq₀ : det3 (T₂.v (l + 1)) (T₂.v (l + 2)) (T₁.v (k + 1)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hq; exact lt_irrefl _ hq
  set p₀ := det3 (T₁.v (k + 1)) (T₁.v (k + 2)) (T₂.v (l + 1)) with hp₀d
  set p₁ := det3 (T₁.v (k + 1)) (T₁.v (k + 2)) (T₂.v (l + 2)) with hp₁d
  set q₀ := det3 (T₂.v (l + 1)) (T₂.v (l + 2)) (T₁.v (k + 1)) with hq₀d
  set q₁ := det3 (T₂.v (l + 1)) (T₂.v (l + 2)) (T₁.v (k + 2)) with hq₁d
  set X := lin a (T₁.v (k + 1)) b (T₁.v (k + 2)) with hXd
  set Z := lin 1 (lin p₀ (T₂.v (l + 1)) p₁ (T₂.v (l + 2))) 1
    (lin q₀ (T₁.v (k + 1)) q₁ (T₁.v (k + 2))) with hZd
  have hZ₁ : dot (T₁.edgeNormal k) Z = p₀ * p₀ + p₁ * p₁ := by
    rw [hZd, dot_lin, dot_lin, dot_lin, hn₁A₀, hn₁A₁, hn₁ (T₂.v (l + 1)), hn₁ (T₂.v (l + 2))]
    ring
  have hZ₂ : dot (T₂.edgeNormal l) Z = q₀ * q₀ + q₁ * q₁ := by
    rw [hZd, dot_lin, dot_lin, dot_lin, hn₂B₀, hn₂B₁, hn₂ (T₁.v (k + 1)), hn₂ (T₁.v (k + 2))]
    ring
  have hZ₁pos : 0 < dot (T₁.edgeNormal k) Z := by
    rw [hZ₁]; have := mul_self_pos.2 hp₀; nlinarith [mul_self_nonneg p₁]
  have hZ₂pos : 0 < dot (T₂.edgeNormal l) Z := by
    rw [hZ₂]; have := mul_self_pos.2 hq₀; nlinarith [mul_self_nonneg q₁]
  have c₁ : ∀ j, 0 < dot (T₁.edgeNormal j) X ∨
      (dot (T₁.edgeNormal j) X = 0 ∧ 0 < dot (T₁.edgeNormal j) Z) := by
    intro j
    rcases fin3_cases k j with rfl | rfl | rfl
    · exact Or.inr ⟨e₁, hZ₁pos⟩
    · left; rw [f₁]; exact mul_pos ha hd₁
    · left; rw [g₁]; exact mul_pos hb hd₁
  have c₂ : ∀ j, 0 < dot (T₂.edgeNormal j) X ∨
      (dot (T₂.edgeNormal j) X = 0 ∧ 0 < dot (T₂.edgeNormal j) Z) := by
    intro j
    rcases fin3_cases l j with rfl | rfl | rfl
    · exact Or.inr ⟨e₂, hZ₂pos⟩
    · left; rw [f₂]; exact mul_pos hc hd₂
    · left; rw [g₂]; exact mul_pos hdd hd₂
  obtain ⟨ε, h₁, h₂⟩ := ((eventually_pos3 _ _ c₁).and (eventually_pos3 _ _ c₂)).exists
  apply not_disjoint_of_cone_point T₁ T₂ (lin 1 X ε Z)
  · intro j; rw [dot_lin, one_mul]; exact h₁ j
  · intro j; rw [dot_lin, one_mul]; exact h₂ j

/-- **Nearly shared edge.** Let `A₀A₁` be edge `k` of `T₁` and `B₀B₁` edge `l` of `T₂`. Suppose
    the midpoint direction `A₀ + A₁` is strictly inside the two other edge half-spaces of `T₂`,
    `B₀ + B₁` strictly inside the two other edge half-spaces of `T₁`, and the four points lie in an
    open hemisphere. If the interiors are disjoint, then `A₀, A₁` are both outside-or-on edge `l`
    of `T₂` (alternative α), or `B₀, B₁` are both outside-or-on edge `k` of `T₁` (alternative β). -/
theorem shared_edge_of_disjoint (T₁ T₂ : SphericalTriangle) (k l : Fin 3) (h : Vec3)
    (hMA : ∀ j, j ≠ l → 0 < dot (T₂.edgeNormal j) (lin 1 (T₁.v (k + 1)) 1 (T₁.v (k + 2))))
    (hMB : ∀ j, j ≠ k → 0 < dot (T₁.edgeNormal j) (lin 1 (T₂.v (l + 1)) 1 (T₂.v (l + 2))))
    (hA₀ : 0 < dot h (T₁.v (k + 1))) (hA₁ : 0 < dot h (T₁.v (k + 2)))
    (hB₀ : 0 < dot h (T₂.v (l + 1))) (hB₁ : 0 < dot h (T₂.v (l + 2)))
    (hd : DisjointInteriors T₁ T₂) :
    (dot (T₂.edgeNormal l) (T₁.v (k + 1)) ≤ 0 ∧ dot (T₂.edgeNormal l) (T₁.v (k + 2)) ≤ 0) ∨
    (dot (T₁.edgeNormal k) (T₂.v (l + 1)) ≤ 0 ∧ dot (T₁.edgeNormal k) (T₂.v (l + 2)) ≤ 0) := by
  have hd₁ := T₁.pos_oriented
  have hd₂ := T₂.pos_oriented
  rw [edgeNormal_eq T₁ k, edgeNormal_eq T₂ l]
  change (det3 (T₂.v (l + 1)) (T₂.v (l + 2)) (T₁.v (k + 1)) ≤ 0 ∧
      det3 (T₂.v (l + 1)) (T₂.v (l + 2)) (T₁.v (k + 2)) ≤ 0) ∨
    (det3 (T₁.v (k + 1)) (T₁.v (k + 2)) (T₂.v (l + 1)) ≤ 0 ∧
      det3 (T₁.v (k + 1)) (T₁.v (k + 2)) (T₂.v (l + 2)) ≤ 0)
  by_contra hne
  push Not at hne
  obtain ⟨hα, hβ⟩ := hne
  set q₀ := det3 (T₂.v (l + 1)) (T₂.v (l + 2)) (T₁.v (k + 1))
  set q₁ := det3 (T₂.v (l + 1)) (T₂.v (l + 2)) (T₁.v (k + 2))
  set p₀ := det3 (T₁.v (k + 1)) (T₁.v (k + 2)) (T₂.v (l + 1))
  set p₁ := det3 (T₁.v (k + 1)) (T₁.v (k + 2)) (T₂.v (l + 2))
  have hn₂ : ∀ x, dot (T₂.edgeNormal l) x = det3 (T₂.v (l + 1)) (T₂.v (l + 2)) x := by
    intro x; rw [edgeNormal_eq]; rfl
  have hn₁ : ∀ x, dot (T₁.edgeNormal k) x = det3 (T₁.v (k + 1)) (T₁.v (k + 2)) x := by
    intro x; rw [edgeNormal_eq]; rfl
  -- midpoint of A in T₂: closed in T₁
  have closedA : ∀ j, 0 ≤ dot (T₁.edgeNormal j) (lin 1 (T₁.v (k + 1)) 1 (T₁.v (k + 2))) := by
    obtain ⟨e, f, g⟩ := dot_edgeNormal_edge T₁ k 1 1
    intro j; rcases fin3_cases k j with rfl | rfl | rfl
    · rw [e]
    · rw [f]; linarith
    · rw [g]; linarith
  have closedB : ∀ j, 0 ≤ dot (T₂.edgeNormal j) (lin 1 (T₂.v (l + 1)) 1 (T₂.v (l + 2))) := by
    obtain ⟨e, f, g⟩ := dot_edgeNormal_edge T₂ l 1 1
    intro j; rcases fin3_cases l j with rfl | rfl | rfl
    · rw [e]
    · rw [f]; linarith
    · rw [g]; linarith
  have hqmix : q₀ * q₁ < 0 := by
    by_contra hqn
    push Not at hqn
    -- both q ≥ 0 (one > 0): midpoint of A strictly inside T₂
    have hq0 : 0 ≤ q₀ := by
      by_contra h0; push Not at h0
      rcases le_or_gt q₁ 0 with h1 | h1
      · exact absurd (hα (le_of_lt h0)) (not_lt.2 h1)
      · nlinarith
    have hq1 : 0 ≤ q₁ := by
      by_contra h1; push Not at h1
      rcases le_or_gt q₀ 0 with h0 | h0
      · exact absurd (hα h0) (not_lt.2 (le_of_lt h1))
      · nlinarith
    have hsum : 0 < q₀ + q₁ := by
      rcases le_or_gt q₀ 0 with h0 | h0
      · have := hα h0; linarith
      · linarith
    refine not_disjoint_of_closed_point T₁ T₂ _ closedA ?_ hd
    intro j
    by_cases hj : j = l
    · subst hj; rw [dot_lin, hn₂, hn₂]; linarith
    · exact hMA j hj
  have hpmix : p₀ * p₁ < 0 := by
    by_contra hpn
    push Not at hpn
    have hp0 : 0 ≤ p₀ := by
      by_contra h0; push Not at h0
      rcases le_or_gt p₁ 0 with h1 | h1
      · exact absurd (hβ (le_of_lt h0)) (not_lt.2 h1)
      · nlinarith
    have hp1 : 0 ≤ p₁ := by
      by_contra h1; push Not at h1
      rcases le_or_gt p₀ 0 with h0 | h0
      · exact absurd (hβ h0) (not_lt.2 (le_of_lt h1))
      · nlinarith
    have hsum : 0 < p₀ + p₁ := by
      rcases le_or_gt p₀ 0 with h0 | h0
      · have := hβ h0; linarith
      · linarith
    refine not_disjoint_of_closed_point T₂ T₁ _ closedB ?_ hd.symm
    intro j
    by_cases hj : j = k
    · subst hj; rw [dot_lin, hn₁, hn₁]; linarith
    · exact hMB j hj
  exact not_disjoint_of_crossing T₁ T₂ k l h hpmix hqmix hA₀ hA₁ hB₀ hB₁ hd

end N19Opt
end SphereTriangles
