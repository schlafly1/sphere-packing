/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.LocalModel
import FourSqExact.TableGeom
import FourSqExact.Center
import FourSqExact.ShellCert
import FourSqExact.TableCert

/-! # Four squares, exact optimality: the final statements

* `st_unique`: inradius parameters `(s, t)` (`s > 0`, `t ≥ 0`, `s² + t² = 1`) with circumradius `R*` are
  `(sOf R*, tOf R*)`.
* `exactFacts_of_certificates`: the two remaining fields of `ExactFacts` for the concrete `InCollar` follow from a
  valid global certificate tree with a sound pair table and from the local data (reduction, shell tree, center).
* `four_squares_exact`: the full statement, in `(s, t)` form, conditional on `ExactFacts InCollar`. -/

namespace FourSqExact

open Real SphereTriangles SquaresN3 FourSquares

/-- **(s, t) uniqueness.** -/
theorem st_unique {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    (h : circumradius s t = Rstar) : s = sOf Rstar ∧ t = tOf Rstar := by
  have hq : 0 < √(1 + s ^ 2) := sqrt_pos.2 (by positivity)
  have hq2 : √(1 + s ^ 2) ^ 2 = 1 + s ^ 2 := sq_sqrt (by positivity)
  have hle : t / √(1 + s ^ 2) ≤ 1 := by
    rw [div_le_one hq]
    have h1 : (1 : ℝ) ≤ √(1 + s ^ 2) := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + s ^ 2 by nlinarith); rwa [Real.sqrt_one] at this
    have ht1 : t ≤ 1 := by nlinarith [sq_nonneg s]
    linarith
  have hge : -1 ≤ t / √(1 + s ^ 2) := by have := div_nonneg ht hq.le; linarith
  have e1 : t / √(1 + s ^ 2) = cos Rstar := by
    unfold circumradius at h; rw [← h, cos_arccos hge hle]
  have e2 := tOf_div Rstar_pos Rstar_lt_pi_div_two
  set C := cos Rstar
  have hs' := sOf_pos Rstar_pos Rstar_lt_pi_div_two
  have ht' := tOf_pos Rstar
  have hst' := sOf_sq_add_tOf_sq Rstar
  have hq' : 0 < √(1 + sOf Rstar ^ 2) := sqrt_pos.2 (by positivity)
  have hq2' : √(1 + sOf Rstar ^ 2) ^ 2 = 1 + sOf Rstar ^ 2 := sq_sqrt (by positivity)
  have f1 : t ^ 2 = C ^ 2 * (1 + s ^ 2) := by
    rw [div_eq_iff hq.ne'] at e1; rw [e1, mul_pow, hq2]
  have f2 : tOf Rstar ^ 2 = C ^ 2 * (1 + sOf Rstar ^ 2) := by
    rw [div_eq_iff hq'.ne'] at e2; rw [e2, mul_pow, hq2']
  have hC : 0 ≤ C ^ 2 := sq_nonneg _
  have g1 : t ^ 2 * (1 + C ^ 2) = 2 * C ^ 2 := by linear_combination f1 + C ^ 2 * hst
  have g2 : tOf Rstar ^ 2 * (1 + C ^ 2) = 2 * C ^ 2 := by linear_combination f2 + C ^ 2 * hst'
  have tt : t ^ 2 = tOf Rstar ^ 2 := by
    have : (0 : ℝ) < 1 + C ^ 2 := by positivity
    exact mul_right_cancel₀ this.ne' (g1.trans g2.symm)
  have teq : t = tOf Rstar := by
    have := congrArg Real.sqrt tt; rwa [sqrt_sq ht, sqrt_sq ht'.le] at this
  have ss : s ^ 2 = sOf Rstar ^ 2 := by linear_combination hst - hst' - tt
  refine ⟨?_, teq⟩
  have := congrArg Real.sqrt ss; rwa [sqrt_sq hs.le, sqrt_sq hs'.le] at this

/-- **The two certificate fields from concrete certificates** (no abstract `LocalModel`, `LocalReduction`,
    or `hcenter` hypotheses; uses `n4LocalModel`, `n4LocalReduction`, and `center_ball_unique` at
    `rhoIn = 53 / 2500 = 0.0212`, leaving only the pair table, global cover tree, and local shell tree). -/
theorem exactFacts_of_concrete_certificates {T : TabData} (hT : TableSound T) (gt : GTree) (B : Box)
    (hB : ∀ x, (domainAt Rd).Mem x → B.Mem x) (hgt : gt.Valid T B)
    {ρout : ℝ} (hout : rhoC ≤ ρout) (lt : LTree)
    (hlt : lt.Valid n4LocalModel rhoIn ρout (shellBox ρout)) :
    ExactFacts InCollar :=
  ⟨cover_of_tree hT gt B hB hgt, local_of_shell_and_center hout lt hlt center_ball_unique⟩

/-- **The two certificate fields from global certificates only** (discharges both the center ball
    via `center_ball_unique` and the local shell `[rhoIn, 3 / 20]` via `n4_local_unconditional`,
    leaving only the pair table `hT` and global cover tree `hgt`).  Only `n4_local_unconditional`
    uses `native_decide` (isolated in `ShellCert.lean`); `exactFacts_of_concrete_certificates` above
    remains 100% standard axioms only. -/
theorem exactFacts_of_global_certificates {T : TabData} (hT : TableSound T) (gt : GTree) (B : Box)
    (hB : ∀ x, (domainAt Rd).Mem x → B.Mem x) (hgt : gt.Valid T B) :
    ExactFacts InCollar :=
  ⟨cover_of_tree hT gt B hB hgt, n4_local_unconditional⟩

/-- **The two certificate fields from a global cover tree alone** (discharges the center ball via
    `center_ball_unique`, the local shell `[rhoIn, 3 / 20]` via `n4_local_unconditional`, and the
    90×90 pair table via `n4_table_sound : TableSound n4TabData`, leaving ONLY the global cover
    tree `hgt : gt.Valid n4TabData B` over `domainAt Rd`). -/
theorem exactFacts_of_global_tree (gt : GTree) (B : Box)
    (hB : ∀ x, (domainAt Rd).Mem x → B.Mem x) (hgt : gt.Valid n4TabData B) :
    ExactFacts InCollar :=
  exactFacts_of_global_certificates n4_table_sound gt B hB hgt

/-- **The two certificate fields from the certificates.** -/
theorem exactFacts_of_certificates {T : TabData} (hT : TableSound T) (gt : GTree) (B : Box)
    (hB : ∀ x, (domainAt Rd).Mem x → B.Mem x) (hgt : gt.Valid T B)
    {M : LocalModel} (red : LocalReduction M) {ρin ρout : ℝ} (hout : rhoC ≤ ρout) (lt : LTree)
    (hlt : lt.Valid M ρin ρout (shellBox ρout)) (hcenter : ∀ ω, M.Pack ω → nsq ω ≤ ρin ^ 2 → ω = 0) :
    ExactFacts InCollar :=
  ⟨cover_of_tree hT gt B hB hgt, local_of_certificates red hout lt hlt hcenter⟩

/-- **Four squares, exact (modulo `ExactFacts InCollar`).**  The candidate is a packing at `R*`; every packing of
    four congruent regular spherical squares (inradius parameters `(s, t)`) has circumradius `≤ R*`; and at
    circumradius `R*` the parameters are `(sOf R*, tOf R*)` and the packing is congruent to the candidate. -/
theorem four_squares_exact (H : ExactFacts InCollar) :
    (∃ Q : Fin 4 → RegSquare, Packing4At Rstar Q ∧ ∀ i k, vert (sOf Rstar) (tOf Rstar) (Q i) k = candVerts i k) ∧
    (∀ s t : ℝ, 0 < s → 0 ≤ t → s ^ 2 + t ^ 2 = 1 → ∀ Q : Fin 4 → RegSquare, IsPacking4 s t Q →
      circumradius s t ≤ Rstar) ∧
    (∀ s t : ℝ, 0 < s → 0 ≤ t → s ^ 2 + t ^ 2 = 1 → ∀ Q : Fin 4 → RegSquare, IsPacking4 s t Q →
      circumradius s t = Rstar →
      s = sOf Rstar ∧ t = tOf Rstar ∧ CongruentToVerts (sOf Rstar) (tOf Rstar) Q candVerts) := by
  refine ⟨n4_exists, fun s t hs ht hst Q hQ => circumradius_le_Rstar H hs ht hst Q hQ, ?_⟩
  intro s t hs ht hst Q hQ hR
  obtain ⟨rfl, rfl⟩ := st_unique hs ht hst hR
  exact ⟨rfl, rfl, unique_at_Rstar H hQ⟩

end FourSqExact
