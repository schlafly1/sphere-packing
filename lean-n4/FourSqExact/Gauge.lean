/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.Shrink

/-! # Four squares, exact optimality: the gauge normalization

The global search runs in the gauge coordinates of `FourSquares.Gauge` (`gaugeSquare x`,
`x : Fin 9 → ℝ`): square 0 centred at the north pole, square 1 in the `xz` half-plane, and `(0, 1)` a
closest pair of centres.  The 0.01 theorem (`lean-realfp`) took this normalization as the paper
`GaugeLemma`.  It has two parts:

1. **Combinatorial part (proved here).**  Among the six pairs of centres there is a closest pair;
   relabel it `(0, 1)`.  Its centre cosine `cos θ₁` satisfies `-1/3 ≤ cos θ₁` (Tammes for four points:
   `|Σ cᵢ|² ≥ 0`, so `Σ_{i<j} cᵢ·cⱼ ≥ -2`) and `cos θ₁ ≤ cos 2r = 2t² − 1` (inscribed caps,
   `SquaresN3.centre_bound`), i.e. `θ₁ ∈ [2r, arccos(-1/3)]`.  As a corollary every packing has
   `t² ≥ 1/3` (`tammes_t_sq`).
2. **Euler part (to do: `EulerGauge` below).**  A rotation (or reflection) of ℝ³ carries the
   relabeled packing to `gaugeSquare x` with `x` in the gauge domain, preserving each square up to the
   symmetries of its frame.  This is the analog of `N6/Global/Pose.lean` and `N6/Global/Euler.lean`.

Status: part 1 is proved (standard axioms only); part 2 is stated as the `Prop` `EulerGauge` and is a
hypothesis of `FourSqExact.Main` until it is proved. -/

namespace FourSqExact

open Real SphereTriangles SquaresN3 FourSquares

/-- **Tammes for four points.**  Among four unit vectors some pair has `cᵢ · cⱼ ≥ -1/3`. -/
theorem tammes4 (c : Fin 4 → Vec3) (hc : ∀ i, dot (c i) (c i) = 1) :
    ∃ i j, i ≠ j ∧ -1 / 3 ≤ dot (c i) (c j) := by
  by_contra hno
  push Not at hno
  have h01 := hno 0 1 (by decide); have h02 := hno 0 2 (by decide)
  have h03 := hno 0 3 (by decide); have h12 := hno 1 2 (by decide)
  have h13 := hno 1 3 (by decide); have h23 := hno 2 3 (by decide)
  set S : Vec3 := fun j => c 0 j + c 1 j + c 2 j + c 3 j
  have hS : 0 ≤ dot S S := by
    unfold dot
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hexp : dot S S = dot (c 0) (c 0) + dot (c 1) (c 1) + dot (c 2) (c 2) + dot (c 3) (c 3)
      + 2 * (dot (c 0) (c 1) + dot (c 0) (c 2) + dot (c 0) (c 3) + dot (c 1) (c 2)
        + dot (c 1) (c 3) + dot (c 2) (c 3)) := by
    simp only [S]; unfold dot; ring
  rw [hexp, hc 0, hc 1, hc 2, hc 3] at hS
  linarith

/-- A closest pair of centres exists: a pair `(i, j)`, `i ≠ j`, whose centre cosine is maximal. -/
theorem exists_closest_pair (c : Fin 4 → Vec3) :
    ∃ i j, i ≠ j ∧ ∀ k l, k ≠ l → dot (c k) (c l) ≤ dot (c i) (c j) := by
  set P : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hP : P.Nonempty := ⟨(0, 1), by simp [P]⟩
  obtain ⟨p, hp, hmax⟩ := P.exists_max_image (fun p => dot (c p.1) (c p.2)) hP
  refine ⟨p.1, p.2, (Finset.mem_filter.1 hp).2, fun k l hkl => ?_⟩
  exact hmax (k, l) (by simp [P, hkl])

/-- A permutation of `Fin 4` sending `0 ↦ i` and `1 ↦ j` for any `i ≠ j`. -/
theorem exists_perm_01 {i j : Fin 4} (hij : i ≠ j) : ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
  obtain ⟨j', hj'⟩ : ∃ j', j' = Equiv.swap 0 i j := ⟨_, rfl⟩
  have hj'0 : j' ≠ 0 := by
    intro h
    apply hij
    have e : Equiv.swap 0 i j = Equiv.swap 0 i i := by rw [← hj', h, Equiv.swap_apply_right]
    exact ((Equiv.swap 0 i).injective e).symm
  refine ⟨(Equiv.swap 1 j').trans (Equiv.swap 0 i), ?_, ?_⟩
  · simp only [Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hj'0), Equiv.swap_apply_left]
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    rw [hj', Equiv.swap_apply_self]

/-- **Combinatorial gauge.**  Every packing can be relabeled so that `(0, 1)` is a closest pair of
    centres, with `-1/3 ≤ c₀ · c₁ ≤ 2t² − 1`. -/
theorem gauge_relabel {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    {Q : Fin 4 → RegSquare} (hQ : IsPacking4 s t Q) :
    ∃ σ : Equiv.Perm (Fin 4), IsPacking4 s t (Q ∘ σ) ∧
      (∀ k l, k ≠ l → dot (Q (σ k)).c (Q (σ l)).c ≤ dot (Q (σ 0)).c (Q (σ 1)).c) ∧
      -1 / 3 ≤ dot (Q (σ 0)).c (Q (σ 1)).c ∧ dot (Q (σ 0)).c (Q (σ 1)).c ≤ 2 * t ^ 2 - 1 := by
  obtain ⟨i, j, hij, hmax⟩ := exists_closest_pair (fun k => (Q k).c)
  obtain ⟨σ, h0, h1⟩ := exists_perm_01 hij
  obtain ⟨a, b, hab, htam⟩ := tammes4 (fun k => (Q k).c) (fun k => (Q k).hc)
  refine ⟨σ, isPacking4_perm hQ σ, fun k l hkl => ?_, ?_, ?_⟩
  · rw [h0, h1]; exact hmax (σ k) (σ l) (fun h => hkl (σ.injective h))
  · rw [h0, h1]; exact htam.trans (hmax a b hab)
  · rw [h0, h1]; exact centre_bound hs ht hst (Q i) (Q j) (hQ i j hij)

/-- **A priori bound (Tammes).**  Every packing of four squares has `t² ≥ 1/3`, i.e. inradius
    `r ≤ arccos(1/√3)`. -/
theorem tammes_t_sq {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    {Q : Fin 4 → RegSquare} (hQ : IsPacking4 s t Q) : 1 / 3 ≤ t ^ 2 := by
  obtain ⟨σ, -, -, h1, h2⟩ := gauge_relabel hs ht hst hQ
  linarith

/-- The gauge domain at circumradius `R` (`FourSquares.trueDomain` with `r_T` replaced by `rOf R`):
    `θ₁ ∈ [2r, arccos(−1/3)]`, `ψₖ ∈ [0, π/2]`, `θ₂, θ₃ ∈ [2r, π]`, `φ₂ ∈ [0, π]`, `φ₃ ∈ [0, 2π]`. -/
noncomputable def domainAt (R : ℝ) : Box where
  lo := ![2 * rOf R, 0, 0, 2 * rOf R, 0, 0, 2 * rOf R, 0, 0]
  hi := ![arccos (-1 / 3), π / 2, π / 2, π, π, π / 2, π, 2 * π, π / 2]

/-- **Euler part of the gauge lemma** (proved as `FourSqExact.eulerGauge` in `Main.lean`, via `Euler.lean`).  Every packing at circumradius `R` is congruent,
    square by square and vertex by vertex, to the gauge configuration `gaugeSquare x` for some `x` in the
    gauge domain that is admissible (a packing with `(0, 1)` a closest pair).  The relabeling is
    `gauge_relabel`; what remains is the Euler-angle decomposition of the rotation and the quarter-turn
    and mirror reductions of `ψₖ` and `φ₂` (the paper `GaugeLemma` of the 0.01 theorem, with congruence
    added for uniqueness). -/
def EulerGauge (R : ℝ) : Prop :=
  ∀ Q : Fin 4 → RegSquare, Packing4At R Q →
    ∃ x, (domainAt R).Mem x ∧ Admissible (sOf R) (tOf R) x ∧
      CongruentToVerts (sOf R) (tOf R) Q (fun i k => vert (sOf R) (tOf R) (gaugeSquare x i) k)

end FourSqExact
