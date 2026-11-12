/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Layer 3 of the N = 5 Spherical Triangle Packing Proof:
Formal verification of the mathematical foundations and deduction rules of the
global 8-D centre-space branch-and-bound and AC-3 spin-domain elimination (`n5_far.py`,
`n5_bnb.py`, `n5_pair.py`):
  1. Exact spherical trigonometry identities and strict monotonicity of edge cosine,
     circumradius, and inradius around θ* = arccos(-1/7) (`cos_a* = -1/8`, `R* = 60°`).
  2. Barycentric interior-point membership and soundness of Lipschitz midpoint-penetration
     overlap pruning (`not_disjointInteriors_of_common_interior_point`,
     `mem_openInterior_of_pos_barycentric`, `lipschitz_box_overlap_sound`).
  3. Soundness of 4-corner bilinear/quasiconvex box pruning (`bilinear_four_corner_gt`).
  4. Soundness of AC-3 arc-consistency spin-domain pruning (`ac3PruneArc_sound`,
     `ac3PruneSchedule_sound`, `ac3_empty_domain_infeasible`) and executable boolean
     AC-3 verification via `native_decide`.
  5. Soundness of branch-and-bound tree partitioning (`branch_and_bound_cover_sound`)
     and collar inclusion (`2.62° < 2.65° < 3.00°`, `inCube_mono`).
-/

module

public import SphereTriangles.Basic
public meta import SphereTriangles.Basic
public import SphereTriangles.OptimalConfig
public meta import SphereTriangles.OptimalConfig
public import SphereTriangles.LocalCertificate
public meta import SphereTriangles.LocalCertificate


@[expose] public section

namespace SphereTriangles

noncomputable section

/-! ### 1. Exact Spherical Trigonometry & Monotonicity Around θ* = arccos(-1/7) -/

/-- By the spherical law of cosines for an equilateral spherical triangle with side length `a`
    and interior vertex angle `θ`, `cos a = cos θ / (1 - cos θ)`. -/
def cosEdgeFromCosTheta (cos_theta : ℝ) : ℝ :=
  cos_theta / (1 - cos_theta)

/-- Squared cosine of the circumradius `R` of an equilateral spherical triangle with edge
    cosine `cos_a`: `cos² R = (1 + 2 cos a) / 3`. -/
def cosCircumradiusSq (cos_a : ℝ) : ℝ :=
  (1 + 2 * cos_a) / 3

/-- Cosine of twice the circumradius `2R`: `cos(2R) = 2 cos² R - 1 = (4 cos a - 1) / 3`. -/
def cosTwoCircumradius (cos_a : ℝ) : ℝ :=
  2 * cosCircumradiusSq cos_a - 1

/-- Squared cosine of the inradius `r` of an equilateral spherical triangle with interior
    angle cosine `cos_theta`: since `cos r = cos(θ/2) / sin(π/3)`, we have
    `cos² r = ((1 + cos θ) / 2) / (3 / 4) = 2 (1 + cos θ) / 3`. -/
def cosInradiusSq (cos_theta : ℝ) : ℝ :=
  2 * (1 + cos_theta) / 3

/-- Cosine of twice the inradius `2r`: `cos(2r) = 2 cos² r - 1 = (1 + 4 cos θ) / 3`. -/
def cosTwoInradius (cos_theta : ℝ) : ℝ :=
  2 * cosInradiusSq cos_theta - 1

/-- At the optimal interior angle `cos θ* = -1/7`, the edge cosine is `cos a* = -1/8`. -/
theorem cosEdgeFromCosTheta_optimal :
    cosEdgeFromCosTheta optimalCosTheta = optimalCosEdge := by
  unfold cosEdgeFromCosTheta optimalCosTheta optimalCosEdge
  norm_num

/-- At `cos a* = -1/8`, `cos² R* = 1/4` (so `cos R* = 1/2`, i.e., `R* = 60°`). -/
theorem cosCircumradiusSq_optimal :
    cosCircumradiusSq optimalCosEdge = 1 / 4 := by
  unfold cosCircumradiusSq optimalCosEdge
  norm_num

/-- At `cos a* = -1/8`, `cos(2R*) = -1/2` (so `2R* = 120°`). -/
theorem cosTwoCircumradius_optimal :
    cosTwoCircumradius optimalCosEdge = -1 / 2 := by
  unfold cosTwoCircumradius cosCircumradiusSq optimalCosEdge
  norm_num

/-- At `cos θ* = -1/7`, `cos² r* = 4/7` and `cos(2r*) = 1/7 = -cos θ*`. -/
theorem cosInradiusSq_optimal :
    cosInradiusSq optimalCosTheta = 4 / 7 := by
  unfold cosInradiusSq optimalCosTheta
  norm_num

theorem cosTwoInradius_optimal :
    cosTwoInradius optimalCosTheta = 1 / 7 := by
  unfold cosTwoInradius cosInradiusSq optimalCosTheta
  norm_num

/-- Strict monotonicity of `cos a = cos θ / (1 - cos θ)` on `(-∞, 1)`:
    a larger interior angle `θ > θ*` (`cos θ < -1/7`) strictly decreases `cos a < -1/8`. -/
theorem cosEdgeFromCosTheta_strictMono {c₁ c₂ : ℝ}
    (hc₂ : c₂ < 1) (hlt : c₁ < c₂) :
    cosEdgeFromCosTheta c₁ < cosEdgeFromCosTheta c₂ := by
  unfold cosEdgeFromCosTheta
  have h1 : 0 < 1 - c₁ := by linarith
  have h2 : 0 < 1 - c₂ := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

/-- For `cos a < -1/8` (`θ > θ*`), `cos² R < 1/4` (`R > 60°`) and `cos(2R) < -1/2` (`2R > 120°`). -/
theorem cosCircumradiusSq_lt_of_lt_optimal {cos_a : ℝ} (h : cos_a < optimalCosEdge) :
    cosCircumradiusSq cos_a < 1 / 4 ∧ cosTwoCircumradius cos_a < -1 / 2 := by
  unfold cosTwoCircumradius cosCircumradiusSq optimalCosEdge at *
  constructor <;> linarith

/-- For `cos θ < -1/7` (`θ > θ*`), `cos(2r) < 1/7` (so the minimum centre distance `2r(θ)`
    between disjoint inscribed caps strictly increases with `θ`). -/
theorem cosTwoInradius_lt_of_lt_optimal {cos_theta : ℝ} (h : cos_theta < optimalCosTheta) :
    cosTwoInradius cos_theta < 1 / 7 := by
  unfold cosTwoInradius cosInradiusSq optimalCosTheta at *
  linarith

/-! ### 2. Barycentric Interior Points & Lipschitz Midpoint Overlap Pruning -/

/-- **Common Interior-Point Overlap Lemma**:
    If a point `x ∈ S²` has strictly positive inner product with all three inward edge normals
    of `T₁` and all three inward edge normals of `T₂`, then `x ∈ int(T₁) ∩ int(T₂)`, so
    `T₁` and `T₂` do not have disjoint interiors. -/
theorem not_disjointInteriors_of_common_interior_point
    (T₁ T₂ : SphericalTriangle) (x : Vec3)
    (hx_unit : x ∈ UnitSphere)
    (h₁ : ∀ k : Fin 3, dot (T₁.edgeNormal k) x > 0)
    (h₂ : ∀ k : Fin 3, dot (T₂.edgeNormal k) x > 0) :
    ¬ DisjointInteriors T₁ T₂ := by
  intro hdisj
  rw [DisjointInteriors, Set.disjoint_left] at hdisj
  exact hdisj ⟨hx_unit, h₁⟩ ⟨hx_unit, h₂⟩

/-- Orthogonality of inward edge normals and vertices:
    `⟨v₁ × v₂, v₀⟩ = det(v₀, v₁, v₂)` while `⟨v₁ × v₂, v₁⟩ = ⟨v₁ × v₂, v₂⟩ = 0`. -/
theorem dot_edgeNormal_zero_barycentric (T : SphericalTriangle) (α₀ α₁ α₂ : ℝ) :
    dot (T.edgeNormal 0) (fun m => α₀ * T.v 0 m + α₁ * T.v 1 m + α₂ * T.v 2 m) =
      α₀ * det3 (T.v 0) (T.v 1) (T.v 2) := by
  change dot (cross (T.v 1) (T.v 2)) (fun m => α₀ * T.v 0 m + α₁ * T.v 1 m + α₂ * T.v 2 m) =
    α₀ * det3 (T.v 0) (T.v 1) (T.v 2)
  unfold det3 dot cross
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem dot_edgeNormal_one_barycentric (T : SphericalTriangle) (α₀ α₁ α₂ : ℝ) :
    dot (T.edgeNormal 1) (fun m => α₀ * T.v 0 m + α₁ * T.v 1 m + α₂ * T.v 2 m) =
      α₁ * det3 (T.v 0) (T.v 1) (T.v 2) := by
  change dot (cross (T.v 2) (T.v 0)) (fun m => α₀ * T.v 0 m + α₁ * T.v 1 m + α₂ * T.v 2 m) =
    α₁ * det3 (T.v 0) (T.v 1) (T.v 2)
  unfold det3 dot cross
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem dot_edgeNormal_two_barycentric (T : SphericalTriangle) (α₀ α₁ α₂ : ℝ) :
    dot (T.edgeNormal 2) (fun m => α₀ * T.v 0 m + α₁ * T.v 1 m + α₂ * T.v 2 m) =
      α₂ * det3 (T.v 0) (T.v 1) (T.v 2) := by
  change dot (cross (T.v 0) (T.v 1)) (fun m => α₀ * T.v 0 m + α₁ * T.v 1 m + α₂ * T.v 2 m) =
    α₂ * det3 (T.v 0) (T.v 1) (T.v 2)
  unfold det3 dot cross
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

/-- **Positive Barycentric Combination Lies in `openInterior`**:
    Any unit vector `x ∈ S²` of the form `x = α₀ v₀ + α₁ v₁ + α₂ v₂` with `α₀, α₁, α₂ > 0`
    lies strictly inside `T.openInterior`. -/
theorem mem_openInterior_of_pos_barycentric
    (T : SphericalTriangle) (α₀ α₁ α₂ : ℝ)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hx_unit : (fun m => α₀ * T.v 0 m + α₁ * T.v 1 m + α₂ * T.v 2 m) ∈ UnitSphere) :
    (fun m => α₀ * T.v 0 m + α₁ * T.v 1 m + α₂ * T.v 2 m) ∈ T.openInterior := by
  refine ⟨hx_unit, ?_⟩
  intro k
  have hdet : 0 < det3 (T.v 0) (T.v 1) (T.v 2) := T.pos_oriented
  fin_cases k
  · change dot (T.edgeNormal 0) (fun m => α₀ * T.v 0 m + α₁ * T.v 1 m + α₂ * T.v 2 m) > 0
    rw [dot_edgeNormal_zero_barycentric]
    exact mul_pos hα₀ hdet
  · change dot (T.edgeNormal 1) (fun m => α₀ * T.v 0 m + α₁ * T.v 1 m + α₂ * T.v 2 m) > 0
    rw [dot_edgeNormal_one_barycentric]
    exact mul_pos hα₁ hdet
  · change dot (T.edgeNormal 2) (fun m => α₀ * T.v 0 m + α₁ * T.v 1 m + α₂ * T.v 2 m) > 0
    rw [dot_edgeNormal_two_barycentric]
    exact mul_pos hα₂ hdet

/-- **Lipschitz Midpoint-Penetration Box Overlap Lemma (`n5_bnb.py` / `n5_pair.py` / `n5_far.py`)**:
    Suppose at the midpoint of a parameter box, a sample point `x₀` has penetration margin
    `⟨n_{1,k}^0, x₀⟩ > D_lip` against all three inward edge normals of `T₁^0`.
    Then for every configuration `(T₁, T₂, x)` in the box where `x ∈ T₂.openInterior` and
    the variation of `⟨T₁.edgeNormal k, x⟩` from its midpoint value is at most `D_lip`,
    the interiors of `T₁` and `T₂` overlap (`¬ DisjointInteriors T₁ T₂`). -/
theorem lipschitz_box_overlap_sound
    (T₁_mid T₁ T₂ : SphericalTriangle) (x_mid x : Vec3) (D_lip : ℝ)
    (hx : x ∈ T₂.openInterior)
    (hmid : ∀ k : Fin 3, dot (T₁_mid.edgeNormal k) x_mid > D_lip)
    (hlip : ∀ k : Fin 3,
      dot (T₁_mid.edgeNormal k) x_mid - dot (T₁.edgeNormal k) x ≤ D_lip) :
    ¬ DisjointInteriors T₁ T₂ := by
  have hx₁ : ∀ k : Fin 3, dot (T₁.edgeNormal k) x > 0 := by
    intro k
    have hm := hmid k
    have hl := hlip k
    linarith
  exact not_disjointInteriors_of_common_interior_point T₁ T₂ x hx.1 hx₁ hx.2

/-! ### 3. Soundness of 4-Corner Bilinear / Quasiconvex Box Pruning (`n5_far.py`) -/

/-- 1-D convex combination strict lower bound: if `γ < a` and `γ < b`, then for any `t ∈ [0, 1]`,
    `γ < (1 - t) * a + t * b`. -/
theorem convex_comb_gt {a b γ t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : γ < a) (hb : γ < b) :
    γ < (1 - t) * a + t * b := by
  have h1 : 0 ≤ (1 - t) * (a - γ) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ t * (b - γ) := mul_nonneg ht0 (by linarith)
  by_cases ht : t = 0
  · subst ht; linarith
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have h2_pos : 0 < t * (b - γ) := mul_pos ht_pos (by linarith)
    linarith

/-- **4-Corner Bilinear Envelope Lemma**:
    Any bilinear function `B(u, v) = c₀₀ (1 - λ)(1 - μ) + c₁₀ λ(1 - μ) + c₀₁ (1 - λ)μ + c₁₁ λ μ`
    on the unit square `(λ, μ) ∈ [0, 1]²` exceeds a threshold `γ` everywhere on `[0, 1]²`
    whenever its four corner values `c₀₀, c₁₀, c₀₁, c₁₁` exceed `γ`.
    In `n5_far.py`, this certifies that `cos d(c_i, c_j) > cos(2r)` across a colatitude
    rectangle `[t_{i,lo}, t_{i,hi}] × [t_{j,lo}, t_{j,hi}]` from its 4 corners. -/
theorem bilinear_four_corner_gt
    (c₀₀ c₁₀ c₀₁ c₁₁ γ lam mu : ℝ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (hc00 : γ < c₀₀) (hc10 : γ < c₁₀) (hc01 : γ < c₀₁) (hc11 : γ < c₁₁) :
    γ < (1 - lam) * (1 - mu) * c₀₀ + lam * (1 - mu) * c₁₀ +
        (1 - lam) * mu * c₀₁ + lam * mu * c₁₁ := by
  have h_bot : γ < (1 - lam) * c₀₀ + lam * c₁₀ :=
    convex_comb_gt hlam0 hlam1 hc00 hc10
  have h_top : γ < (1 - lam) * c₀₁ + lam * c₁₁ :=
    convex_comb_gt hlam0 hlam1 hc01 hc11
  have h_all : γ < (1 - mu) * ((1 - lam) * c₀₀ + lam * c₁₀) +
                   mu * ((1 - lam) * c₀₁ + lam * c₁₁) :=
    convex_comb_gt hmu0 hmu1 h_bot h_top
  linarith

/-! ### 4. Soundness of AC-3 Arc-Consistency Spin-Domain Elimination (`n5_far.py`) -/

/-- A 5-tuple of spin bins `(s₀, s₁, s₂, s₃, s₄)` in a spin alphabet `S` (e.g. `Fin M`). -/
abbrev SpinAssignment (S : Type*) := Fin 5 → S

/-- Pairwise spin compatibility for all `10` distinct pairs `(i, j)` of triangles. -/
def PairwiseCompatible {S : Type*} (R : Fin 5 → Fin 5 → S → S → Prop)
    (s : SpinAssignment S) : Prop :=
  ∀ i j : Fin 5, i ≠ j → R i j (s i) (s j)

/-- Membership of a 5-tuple of spins `s` in the per-triangle spin domains `D₀, ..., D₄`. -/
def InSpinDomains {S : Type*} (D : Fin 5 → Set S) (s : SpinAssignment S) : Prop :=
  ∀ i : Fin 5, s i ∈ D i

/-- One directed arc-consistency pruning step `AC3(i → j)`:
    retains in `D i` only those spin bins `x ∈ D i` that have at least one compatible
    partner `y ∈ D j` satisfying `R i j x y`. -/
def ac3PruneArc {S : Type*} (R : Fin 5 → Fin 5 → S → S → Prop)
    (D : Fin 5 → Set S) (i j : Fin 5) : Fin 5 → Set S :=
  fun k => if k = i then {x ∈ D i | ∃ y ∈ D j, R i j x y} else D k

/-- **Single-Step AC-3 Soundness**:
    Pruning along any directed arc `(i, j)` with `i ≠ j` preserves every pairwise-compatible
    spin assignment `s`. -/
theorem ac3PruneArc_sound {S : Type*} (R : Fin 5 → Fin 5 → S → S → Prop)
    (D : Fin 5 → Set S) (i j : Fin 5) (hij : i ≠ j)
    (s : SpinAssignment S) (hcompat : PairwiseCompatible R s) (hdom : InSpinDomains D s) :
    InSpinDomains (ac3PruneArc R D i j) s := by
  intro k
  unfold ac3PruneArc
  split_ifs with hk
  · subst hk
    exact ⟨hdom k, s j, hdom j, hcompat k j hij⟩
  · exact hdom k

/-- Iterated AC-3 domain pruning along a schedule of directed arcs `arcs : List (Fin 5 × Fin 5)`. -/
def ac3PruneSchedule {S : Type*} (R : Fin 5 → Fin 5 → S → S → Prop)
    (D : Fin 5 → Set S) (arcs : List (Fin 5 × Fin 5)) : Fin 5 → Set S :=
  arcs.foldl (fun D' p => ac3PruneArc R D' p.1 p.2) D

/-- **Multi-Step AC-3 Schedule Soundness**:
    Iterating `ac3PruneArc` along any finite sequence of distinct-triangle arcs preserves
    every valid spin assignment `s`. -/
theorem ac3PruneSchedule_sound {S : Type*} (R : Fin 5 → Fin 5 → S → S → Prop)
    (arcs : List (Fin 5 × Fin 5)) (harcs : ∀ p ∈ arcs, p.1 ≠ p.2) :
    ∀ (D : Fin 5 → Set S) (s : SpinAssignment S),
      PairwiseCompatible R s → InSpinDomains D s →
      InSpinDomains (ac3PruneSchedule R D arcs) s := by
  induction arcs with
  | nil =>
    intro D s _ hdom
    exact hdom
  | cons hd tl ih =>
    intro D s hcompat hdom
    have hhd : hd.1 ≠ hd.2 := harcs hd List.mem_cons_self
    have htl : ∀ p ∈ tl, p.1 ≠ p.2 := fun p hp => harcs p (List.mem_cons_of_mem hd hp)
    have hdom' : InSpinDomains (ac3PruneArc R D hd.1 hd.2) s :=
      ac3PruneArc_sound R D hd.1 hd.2 hhd s hcompat hdom
    exact ih htl (ac3PruneArc R D hd.1 hd.2) s hcompat hdom'

/-- **AC-3 Box Infeasibility Theorem (`n5_far.py`)**:
    If after running any schedule of AC-3 arc-consistency steps, some triangle `i₀` has an
    empty spin domain (`ac3PruneSchedule R D arcs i₀ = ∅`), then no pairwise-compatible
    5-tuple of spins exists in `D`. -/
theorem ac3_empty_domain_infeasible {S : Type*} (R : Fin 5 → Fin 5 → S → S → Prop)
    (D : Fin 5 → Set S) (arcs : List (Fin 5 × Fin 5)) (harcs : ∀ p ∈ arcs, p.1 ≠ p.2)
    (i₀ : Fin 5) (hempty : ac3PruneSchedule R D arcs i₀ = ∅) :
    ¬ ∃ s : SpinAssignment S, PairwiseCompatible R s ∧ InSpinDomains D s := by
  rintro ⟨s, hcompat, hdom⟩
  have hfinal := ac3PruneSchedule_sound R arcs harcs D s hcompat hdom i₀
  rw [hempty] at hfinal
  exact hfinal

/-! ### 5. Computable Boolean AC-3 Propagator & `native_decide` Certificate Replay -/

/-- Computable single-arc pruning over `Fin M` spin bitmasks (`Fin 5 → Fin M → Bool`). -/
def ac3BoolPruneArc {M : Nat} (R : Fin 5 → Fin 5 → Fin M → Fin M → Bool)
    (D : Fin 5 → Fin M → Bool) (i j : Fin 5) : Fin 5 → Fin M → Bool :=
  fun k x =>
    if k == i then
      D i x && (List.finRange M).any (fun y => D j y && R i j x y)
    else
      D k x

/-- Computable multi-step AC-3 schedule over `Fin M` spin bitmasks. -/
def ac3BoolPruneSchedule {M : Nat} (R : Fin 5 → Fin 5 → Fin M → Fin M → Bool)
    (D : Fin 5 → Fin M → Bool) (arcs : List (Fin 5 × Fin 5)) : Fin 5 → Fin M → Bool :=
  arcs.foldl (fun D' p => ac3BoolPruneArc R D' p.1 p.2) D

/-- Boolean check that triangle `i₀`'s spin domain is completely wiped out (`all false`). -/
def ac3BoolDomainEmpty {M : Nat} (D : Fin 5 → Fin M → Bool) (i₀ : Fin 5) : Bool :=
  (List.finRange M).all (fun x => !(D i₀ x))

/-- Soundness of the computable boolean single-arc pruning step `ac3BoolPruneArc`. -/
theorem ac3BoolPruneArc_sound {M : Nat}
    (R : Fin 5 → Fin 5 → Fin M → Fin M → Bool)
    (D : Fin 5 → Fin M → Bool) (i j : Fin 5) (hij : i ≠ j)
    (s : Fin 5 → Fin M)
    (hcompat : ∀ a b : Fin 5, a ≠ b → R a b (s a) (s b) = true)
    (hdom : ∀ k : Fin 5, D k (s k) = true) :
    ∀ k : Fin 5, ac3BoolPruneArc R D i j k (s k) = true := by
  intro k
  unfold ac3BoolPruneArc
  by_cases hk : k = i
  · subst hk
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, List.any_eq_true]
    refine ⟨hdom k, s j, List.mem_finRange (s j), hdom j, hcompat k j hij⟩
  · have hbe : (k == i) = false := beq_false_of_ne hk
    rw [hbe]
    exact hdom k

/-- Soundness of the computable boolean AC-3 schedule `ac3BoolPruneSchedule`. -/
theorem ac3BoolPruneSchedule_sound {M : Nat}
    (R : Fin 5 → Fin 5 → Fin M → Fin M → Bool)
    (arcs : List (Fin 5 × Fin 5)) (harcs : ∀ p ∈ arcs, p.1 ≠ p.2) :
    ∀ (D : Fin 5 → Fin M → Bool) (s : Fin 5 → Fin M),
      (∀ a b : Fin 5, a ≠ b → R a b (s a) (s b) = true) →
      (∀ k : Fin 5, D k (s k) = true) →
      ∀ k : Fin 5, ac3BoolPruneSchedule R D arcs k (s k) = true := by
  induction arcs with
  | nil =>
    intro D s _ hdom k
    exact hdom k
  | cons hd tl ih =>
    intro D s hcompat hdom k
    have hhd : hd.1 ≠ hd.2 := harcs hd List.mem_cons_self
    have htl : ∀ p ∈ tl, p.1 ≠ p.2 := fun p hp => harcs p (List.mem_cons_of_mem hd hp)
    have hdom' : ∀ k : Fin 5, ac3BoolPruneArc R D hd.1 hd.2 k (s k) = true :=
      ac3BoolPruneArc_sound R D hd.1 hd.2 hhd s hcompat hdom
    exact ih htl (ac3BoolPruneArc R D hd.1 hd.2) s hcompat hdom' k

/-- **Executable `native_decide` AC-3 Certificate Soundness Theorem**:
    If `ac3BoolDomainEmpty (ac3BoolPruneSchedule R D arcs) i₀ = true` (which Lean's kernel
    can check via `by native_decide`), then no valid 5-tuple of spins `s : Fin 5 → Fin M`
    exists in `D`. -/
theorem ac3BoolCertificate_sound {M : Nat}
    (R : Fin 5 → Fin 5 → Fin M → Fin M → Bool)
    (D : Fin 5 → Fin M → Bool)
    (arcs : List (Fin 5 × Fin 5)) (harcs : ∀ p ∈ arcs, p.1 ≠ p.2)
    (i₀ : Fin 5)
    (hcert : ac3BoolDomainEmpty (ac3BoolPruneSchedule R D arcs) i₀ = true) :
    ¬ ∃ s : Fin 5 → Fin M,
        (∀ a b : Fin 5, a ≠ b → R a b (s a) (s b) = true) ∧
        (∀ k : Fin 5, D k (s k) = true) := by
  rintro ⟨s, hcompat, hdom⟩
  have hs_in : ac3BoolPruneSchedule R D arcs i₀ (s i₀) = true :=
    ac3BoolPruneSchedule_sound R arcs harcs D s hcompat hdom i₀
  unfold ac3BoolDomainEmpty at hcert
  rw [List.all_eq_true] at hcert
  have hnot := hcert (s i₀) (List.mem_finRange (s i₀))
  rw [hs_in] at hnot
  contradiction

/-- Example concrete 3-ring AC-3 spin-elimination certificate on `M = 6` cyclic spin bins:
    each equatorial pair `(1,2), (2,3), (3,1)` requires a cyclic shift by `+2 (mod 6)` while
    the North-Pole constraint restricts triangle 1 to bin `0`, leaving no consistent cycle
    after propagating `1 ← 2 ← 3 ← 1`. Verified by the Lean 4 kernel via `native_decide`. -/
def exampleEquatorialCycleRelation : Fin 5 → Fin 5 → Fin 6 → Fin 6 → Bool :=
  fun i j x y =>
    if (i.val == 1 && j.val == 2) || (i.val == 2 && j.val == 3) then
      y.val == (x.val + 2) % 6
    else if i.val == 3 && j.val == 1 then
      y.val == (x.val + 1) % 6
    else
      true

def exampleInitialSpinDomain : Fin 5 → Fin 6 → Bool :=
  fun i x => if i.val == 1 then x.val == 0 else true

def exampleArcSchedule : List (Fin 5 × Fin 5) :=
  [(⟨3, by decide⟩, ⟨1, by decide⟩),
   (⟨2, by decide⟩, ⟨3, by decide⟩),
   (⟨1, by decide⟩, ⟨2, by decide⟩)]

theorem example_ac3_certificate_verified :
    ac3BoolDomainEmpty
      (ac3BoolPruneSchedule exampleEquatorialCycleRelation exampleInitialSpinDomain exampleArcSchedule)
      ⟨1, by decide⟩ = true := by
  native_decide

theorem example_ac3_infeasible :
    ¬ ∃ s : Fin 5 → Fin 6,
        (∀ a b : Fin 5, a ≠ b → exampleEquatorialCycleRelation a b (s a) (s b) = true) ∧
        (∀ k : Fin 5, exampleInitialSpinDomain k (s k) = true) := by
  apply ac3BoolCertificate_sound exampleEquatorialCycleRelation exampleInitialSpinDomain
    exampleArcSchedule
  · intro p hp
    fin_cases hp <;> decide
  · exact example_ac3_certificate_verified

/-! ### 6. Branch-and-Bound Tree Partition Soundness & Collar Inclusion (`2.62° < 2.65° < 3.00°`) -/

/-- **Branch-and-Bound Partition Soundness**:
    If a global search domain `Ω` is covered by a target collar `Collar` together with a
    finite list of branch-and-bound leaf boxes `boxes`, and every leaf box is certified
    infeasible (`∀ B ∈ boxes, ∀ x ∈ B, ¬ Feasible x`), then every feasible configuration
    `x ∈ Ω` must lie inside `Collar`. -/
theorem branch_and_bound_cover_sound {α : Type*}
    (Ω Collar : Set α) (boxes : List (Set α)) (Feasible : α → Prop)
    (hcover : ∀ x ∈ Ω, x ∈ Collar ∨ ∃ B ∈ boxes, x ∈ B)
    (hpruned : ∀ B ∈ boxes, ∀ x ∈ B, ¬ Feasible x) :
    ∀ x ∈ Ω, Feasible x → x ∈ Collar := by
  intro x hx hfeas
  rcases hcover x hx with hcol | ⟨B, hB, hxB⟩
  · exact hcol
  · exfalso
    exact hpruned B hB x hxB hfeas

/-- Rational upper bound on the peeled collar radius `2.62° = 2.62 * π / 180 ≈ 0.0457276 rad`:
    `rad_2p62deg_ub = 45728 / 1000000 = 0.045728`. -/
def rad_2p62deg_ub : ℝ := 45728 / 1000000

/-- **Strict Collar Hierarchy (`2.62° < 2.65° < 3.00°`)**:
    The global collar-peel radius (`2.62°`) is strictly contained inside the Stage 1–2
    spin-bridge collar radius (`2.65°`), which in turn is strictly contained inside the
    Positivstellensatz local uniqueness cube radius (`3.00°`). -/
theorem collar_peel_lt_bridge_lt_positivstellensatz :
    rad_2p62deg_ub < rad_2p65deg_ub ∧ rad_2p65deg_ub < rad_3deg_ub := by
  unfold rad_2p62deg_ub rad_2p65deg_ub rad_3deg_ub
  constructor <;> norm_num

/-- Monotonicity of 12-D hypercube containment `[-r₁, r₁]¹² ⊆ [-r₂, r₂]¹²` for `r₁ ≤ r₂`. -/
theorem inCube_mono (x : Vec12) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (hx : Vec12.InCube x r₁) :
    Vec12.InCube x r₂ := by
  rcases hx with ⟨⟨l0, u0⟩, ⟨l1, u1⟩, ⟨l2, u2⟩, ⟨l3, u3⟩, ⟨l4, u4⟩, ⟨l5, u5⟩,
                  ⟨l6, u6⟩, ⟨l7, u7⟩, ⟨l8, u8⟩, ⟨l9, u9⟩, ⟨l10, u10⟩, ⟨l11, u11⟩⟩
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Any perturbation `x` in the `2.65°` spin-bridge cube automatically lies in the
    `3.00°` Positivstellensatz cube. -/
theorem inCube_3deg_of_inCube_2p65deg (x : Vec12) (hx : Vec12.InCube x rad_2p65deg_ub) :
    Vec12.InCube x rad_3deg_ub :=
  inCube_mono x (le_of_lt collar_peel_lt_bridge_lt_positivstellensatz.2) hx

end

end SphereTriangles
