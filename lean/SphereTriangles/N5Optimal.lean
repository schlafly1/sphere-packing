/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  N = 5: from rigid uniqueness at the optimum to the full optimality theorem.

  `RigidUniqueness` says: every packing `Q` with edge cosine `-1/8` is mapped onto the explicit configuration
  `optimalK23Packing` by a dot-product-preserving map, triangle by triangle (an injective triangle assignment `σ`,
  each vertex of the reference configuration the image of some vertex of `Q`). It is proved, modulo
  `native_decide`, as `N5Native.FullR1.n5_unique` (see `N5Native/Optimal.lean`, which supplies it).

  From it, with no further computation:
  * `no_packing_below`: no packing for `c < -1/8` (shrink a hypothetical packing to `-1/8` with
    `N5Shrink.exists_shrink`; in the reference configuration a vertex of `T_N` lies on an edge of `E₀`,
    `v_TN 0 = (5/6) v_E0 0 + (2/3) v_E0 1`, so in the shrunk packing a vertex of one triangle lies in the closed
    region of another; both are inside the open interiors of the original triangles, which are disjoint);
  * `congruent_of_rigid`: every packing at `-1/8` is `CongruentPacking` to `optimalK23Packing`;
  * `globalToLocalReduction_of_rigid`: the `hRed` interface of `SphereTriangles.Theorem` (its local data are
    trivial, `x = 0`, once the strict bound and uniqueness are known);
  * `sharp_bound_of_rigid`: the conclusion of `n5_equilateral_spherical_triangles_sharp_bound`;
  * `nonempty_iff_of_rigid`: a packing with edge cosine `c` exists iff `-1/8 ≤ c < 1`.
-/
module

public import SphereTriangles.Theorem
public meta import SphereTriangles.Theorem
public import SphereTriangles.N5Shrink
public meta import SphereTriangles.N5Shrink


@[expose] public section

namespace SphereTriangles.N5Opt

open SphericalTriangle N5Shrink

noncomputable section

/-- Rigid uniqueness at the optimum (supplied by `N5Native.FullR1.n5_unique`). -/
def RigidUniqueness : Prop :=
  ∀ Q : FiveTrianglePacking optimalCosEdge, ∃ L : Vec3 → Vec3, (∀ a b, dot (L a) (L b) = dot a b) ∧
    ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧
      ∀ (n : Fin 5) (p : Fin 3), ∃ q, (optimalK23Packing.triangles n).v p = L ((Q.triangles (σ n)).v q)

lemma optimalCosEdge_eq : optimalCosEdge = -1 / 8 := by
  unfold optimalCosEdge; norm_num

lemma optimalCosEdge_lt_one : optimalCosEdge < 1 := by rw [optimalCosEdge_eq]; norm_num

/-- The contact used for the strict bound: vertex 0 of `T_N` lies on edge (0,1) of `E₀`. -/
lemma contact : (optimalK23Packing.triangles 0).v 0 =
    (5 / 6 : ℝ) • (optimalK23Packing.triangles 2).v 0 + (2 / 3 : ℝ) • (optimalK23Packing.triangles 2).v 1 := by
  funext k
  fin_cases k <;>
  simp [optimalK23Packing, optimalTriangles, T_N, E_0, v_TN, v_E0] <;> ring

lemma dot_add_smul_right (n a b : Vec3) (α β : ℝ) : dot n (α • a + β • b) = α * dot n a + β * dot n b := by
  unfold dot; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma dot_expand (x y z : Vec3) (α β : ℝ) :
    dot (x - α • y - β • z) (x - α • y - β • z) =
      dot x x - 2 * α * dot x y - 2 * β * dot x z + α ^ 2 * dot y y + 2 * α * β * dot y z
        + β ^ 2 * dot z z := by
  unfold dot; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma eq_zero_of_dot_self (x : Vec3) (h : dot x x = 0) : x = 0 := N5Shrink.dot_eq_zero_iff x h

/-- A vertex lies in the closed region of its own triangle. -/
lemma vertex_mem_closedRegion (T : SphericalTriangle) (j : Fin 3) : T.v j ∈ T.closedRegion :=
  ⟨T.unit_vertices j, fun k => edgeNormal_dot_vertex_nonneg T k j⟩

/-- **Strict bound** (given rigid uniqueness): no packing of five triangles with edge cosine `c < -1/8`. -/
theorem no_packing_below (hU : RigidUniqueness) (c : ℝ) (hc : c < optimalCosEdge) :
    IsEmpty (FiveTrianglePacking c) := by
  refine ⟨fun P => ?_⟩
  obtain ⟨Q, hQ⟩ := exists_shrink hc optimalCosEdge_lt_one P
  obtain ⟨L, hL, σ, hσ, hv⟩ := hU Q
  obtain ⟨q0, h0⟩ := hv 0 0
  obtain ⟨qa, ha⟩ := hv 2 0
  obtain ⟨qb, hb⟩ := hv 2 1
  set w := (Q.triangles (σ 0)).v q0
  set a := (Q.triangles (σ 2)).v qa
  set b := (Q.triangles (σ 2)).v qb
  have hLc : L w - (5 / 6 : ℝ) • L a - (2 / 3 : ℝ) • L b = 0 := by
    rw [← h0, ← ha, ← hb, contact]; abel
  have hd : dot (w - (5 / 6 : ℝ) • a - (2 / 3 : ℝ) • b) (w - (5 / 6 : ℝ) • a - (2 / 3 : ℝ) • b) = 0 := by
    rw [dot_expand, ← hL w w, ← hL w a, ← hL w b, ← hL a a, ← hL a b, ← hL b b, ← dot_expand, hLc]
    unfold dot; simp
  have hw : w = (5 / 6 : ℝ) • a + (2 / 3 : ℝ) • b := by
    have := eq_zero_of_dot_self _ hd
    rw [sub_sub, sub_eq_zero] at this
    exact this
  have hw2 : w ∈ (Q.triangles (σ 2)).closedRegion := by
    refine ⟨(Q.triangles (σ 0)).unit_vertices q0, fun k => ?_⟩
    rw [hw, dot_add_smul_right]
    have := edgeNormal_dot_vertex_nonneg (Q.triangles (σ 2)) k qa
    have := edgeNormal_dot_vertex_nonneg (Q.triangles (σ 2)) k qb
    show (0 : ℝ) ≤ _
    positivity
  have hw0 : w ∈ (Q.triangles (σ 0)).closedRegion := vertex_mem_closedRegion _ q0
  have hne : σ 0 ≠ σ 2 := fun h => absurd (hσ h) (by decide)
  have hdis := P.pairwise_disjoint (σ 0) (σ 2) hne
  rw [DisjointInteriors, Set.disjoint_left] at hdis
  exact hdis (hQ (σ 0) hw0) (hQ (σ 2) hw2)

/-- Vertices of a triangle that is equilateral with edge cosine `c ≠ 1` are distinct. -/
lemma v_injective {T : SphericalTriangle} {c : ℝ} (hT : T.IsEquilateralWithEdgeCos c) (hc : c ≠ 1) :
    Function.Injective T.v := by
  intro a b hab
  by_contra hne
  have h := dot_v hT a b
  simp only [hne, ↓reduceIte] at h
  rw [← hab, T.unit_vertices] at h
  exact hc h.symm

/-- **Uniqueness** (given rigid uniqueness): every packing at `-1/8` is congruent to `optimalK23Packing`. -/
theorem congruent_of_rigid (hU : RigidUniqueness) (P : FiveTrianglePacking optimalCosEdge) :
    CongruentPacking P optimalK23Packing := by
  obtain ⟨L, hL, σ, hσ, hv⟩ := hU P
  choose q hq using hv
  have hσb : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ
  let S : Fin 5 ≃ Fin 5 := Equiv.ofBijective σ hσb
  have hne1 : optimalCosEdge ≠ 1 := ne_of_lt optimalCosEdge_lt_one
  have hqinj : ∀ n, Function.Injective (q n) := by
    intro n p₁ p₂ h
    apply v_injective (optimalK23Packing.equilateral n) hne1
    rw [hq n p₁, hq n p₂, h]
  have hqb : ∀ n, Function.Bijective (q n) := fun n => Finite.injective_iff_bijective.mp (hqinj n)
  refine ⟨L, hL, S.symm, fun i => (Equiv.ofBijective (q (S.symm i)) (hqb _)).symm, fun i k => ?_⟩
  set n := S.symm i
  have hn : σ n = i := by
    show S (S.symm i) = i
    exact S.apply_symm_apply i
  rw [hq n, Equiv.ofBijective_apply_symm_apply (q n) (hqb n) k, hn]

/-- The `hRed` interface of `SphereTriangles.Theorem`, discharged from rigid uniqueness. -/
theorem globalToLocalReduction_of_rigid (hU : RigidUniqueness) : GlobalToLocalReduction where
  toLocalPerturbation := by
    intro cos_a hle P
    rcases hle.lt_or_eq with hlt | heq
    · exact ((no_packing_below hU cos_a hlt).false P).elim
    · subst heq
      refine ⟨0, 0, 0, 0, 0, ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
      · unfold Vec12.InCube rad_2p65deg_ub; norm_num
      · unfold Vec12.Nonneg; simp
      · unfold s_flex_sq dot12; simp
      · unfold normSq_perp normSq12 dot12; simp
      · unfold dot12; simp
      · intro _ heq'
        exact congruent_of_rigid hU P

/-- **Main theorem** (given rigid uniqueness): existence at `-1/8`, no packing below, uniqueness at `-1/8`. -/
theorem sharp_bound_of_rigid (hU : RigidUniqueness) :
    Nonempty (FiveTrianglePacking optimalCosEdge) ∧
    (∀ (cos_a : ℝ), cos_a < optimalCosEdge → IsEmpty (FiveTrianglePacking cos_a)) ∧
    (∀ (P : FiveTrianglePacking optimalCosEdge), CongruentPacking P optimalK23Packing) :=
  ⟨n5_existence_at_optimal_angle, no_packing_below hU, congruent_of_rigid hU⟩

/-- The same, via the `hRed` route of `SphereTriangles.Theorem`. -/
theorem sharp_bound_of_rigid' (hU : RigidUniqueness) :
    Nonempty (FiveTrianglePacking optimalCosEdge) ∧
    (∀ (cos_a : ℝ), cos_a < optimalCosEdge → IsEmpty (FiveTrianglePacking cos_a)) ∧
    (∀ (P : FiveTrianglePacking optimalCosEdge), CongruentPacking P optimalK23Packing) :=
  n5_equilateral_spherical_triangles_sharp_bound (globalToLocalReduction_of_rigid hU)

/-- The feasible edge cosines (given rigid uniqueness): a packing with edge cosine `c` exists iff
`-1/8 ≤ c < 1`. -/
theorem nonempty_iff_of_rigid (hU : RigidUniqueness) (c : ℝ) :
    Nonempty (FiveTrianglePacking c) ↔ optimalCosEdge ≤ c ∧ c < 1 := by
  constructor
  · rintro ⟨P⟩
    refine ⟨?_, packing_edgeCos_lt_one P⟩
    by_contra h
    push Not at h
    exact (no_packing_below hU c h).false P
  · rintro ⟨h1, h2⟩
    rcases h1.lt_or_eq with hlt | heq
    · exact nonempty_of_lt hlt h2 n5_existence_at_optimal_angle
    · subst heq; exact n5_existence_at_optimal_angle

end

end SphereTriangles.N5Opt
