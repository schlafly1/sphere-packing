/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.Gauge
import FourSqExact.Candidate
import FourSqExact.Congr
import FourSqExact.Numeric
import FourSqExact.Tight
import FourSqExact.CandPacking
import FourSqExact.Euler

/-! # Four squares, exact optimality: the main theorems, assembled from named facts

Main theorems (all three proved here from `ExactFacts`):

* `n4_exists`: the exact `D₂` candidate is a packing at `R* = arctan √(1 + √5)`;
* `no_packing_above` / `circumradius_le_Rstar`: no packing of four congruent regular spherical squares
  has circumradius `> R*`, i.e. `R_opt(4) = R*`;
* `unique_at_Rstar`: every packing at `R*` is congruent to the candidate.

The proof is the assembly below.  `ExactFacts` lists the two certificate ingredients.  Both are now
proved in Lean (see the generated `FourSqExact.Unconditional`, `n4_exact_facts`), modulo `native_decide`.
There is no `sorry` and no `axiom` in this package.

| field      | content                                                        | status now                                   |
|------------|----------------------------------------------------------------|----------------------------------------------|
| `cover`    | every admissible gauge point at `R_d` is in the collar          | C/realfp certificate, 551,233,372 nodes, verified by `n4global_check`; done in Lean: `GlobalCheck` + generated `GlobalCert.*` (`native_decide`) |
| `local`    | a packing at `R*` in the collar is congruent to the candidate   | center bound (exact `K` + mpmath intervals + exact `LDLᵀ`, `ρ_cert = 0.021326`) and shell certificate (77,745 nodes, `n4shell_check`); done in Lean: `center_ball_unique` + `ShellCert` (`native_decide`) |

Former fields, now proved in Lean (standard axioms only):

| former field | theorem                                                                  | module            |
|--------------|--------------------------------------------------------------------------|-------------------|
| `Rd_lt`      | `Rd_lt_Rstar` (arctan series with rigorous alternating-series bounds)     | `Numeric.lean`     |
| `congr`      | `isPacking4_of_frameCongruent`, `congruentToVerts_of_frameCongruent`       | `Congr.lean`       |
| `tight`      | `candidate_tight`                                                         | `Tight.lean`       |
| `exists`     | `candidate_exists` (exact algebra in `ℚ(√2, √τ)`)                           | `CandPacking.lean` |
| `gauge`      | `euler_gauge`, `eulerGaugeF_Rd` (Euler angles, quarter-turn and mirror reductions) | `Euler.lean`       |

`InCollar` is the collar atom of the global search (body-coordinate distance `≤ 0.15` from an image of the
exact candidate under the gauge, `n4-exact/n4glob_common.h`).  The assembly is generic in it; it will be
fixed concretely when the certificates are replayed (planned `FourSqExact/Collar.lean`). -/

namespace FourSqExact

open Real SphereTriangles SquaresN3 FourSquares

/-- Elementary congruence facts (proved: `congruenceFacts`). -/
structure CongruenceFacts : Prop where
  /-- Frame congruence preserves packings (at any `(s, t)`). -/
  packing : ∀ (s t : ℝ) (Q Q' : Fin 4 → RegSquare), FrameCongruent Q Q' → IsPacking4 s t Q →
    IsPacking4 s t Q'
  /-- Vertex congruence pulls back along frame congruence. -/
  verts : ∀ (s t : ℝ) (Q Q' : Fin 4 → RegSquare) (V : Fin 4 → Fin 4 → Vec3), FrameCongruent Q Q' →
    CongruentToVerts s t Q' V → CongruentToVerts s t Q V

/-- The congruence facts, proved in `Congr.lean`. -/
theorem congruenceFacts : CongruenceFacts :=
  ⟨fun _ _ _ _ hc hQ => isPacking4_of_frameCongruent hc hQ,
   fun _ _ _ _ _ hc hV => congruentToVerts_of_frameCongruent hc hV⟩

/-- Euler part of the gauge lemma with frame congruence (cf. `EulerGauge`, which records vertex
    congruence): the form used by the assembly. -/
def EulerGaugeF (R : ℝ) : Prop :=
  ∀ Q : Fin 4 → RegSquare, Packing4At R Q →
    ∃ x, (domainAt R).Mem x ∧ Admissible (sOf R) (tOf R) x ∧ FrameCongruent Q (gaugeSquare x)

/-- The Euler gauge at the test radius (proved in `Euler.lean`). -/
theorem eulerGaugeF_Rd : EulerGaugeF Rd :=
  fun Q hQ => euler_gauge Rd_pos (Rd_lt_Rstar.trans Rstar_lt_pi_div_two) Q hQ

/-- The vertex-congruence form `EulerGauge` (stated in `Gauge.lean`), for every `R ∈ (0, π/2)`. -/
theorem eulerGauge {R : ℝ} (h0 : 0 < R) (h1 : R < π / 2) : EulerGauge R := by
  intro Q hQ
  obtain ⟨x, hx, hadm, hc⟩ := euler_gauge h0 h1 Q hQ
  refine ⟨x, hx, hadm, congruentToVerts_of_frameCongruent hc ?_⟩
  exact ⟨id, fun _ _ => rfl, 1, fun _ => 1, fun _ _ => rfl⟩

/-- The facts behind the exact four-squares theorem that are not yet proved in Lean (see the table
    in the module docstring). -/
structure ExactFacts (InCollar : (Fin 9 → ℝ) → Prop) : Prop where
  /-- The global certificate: every admissible gauge point at `R_d` lies in the collar. -/
  cover : ∀ x, (domainAt Rd).Mem x → Admissible (sOf Rd) (tOf Rd) x → InCollar x
  /-- The local certificate (center ball and weighted-leaf shell). -/
  local_ : ∀ x, InCollar x → Packing4At Rstar (gaugeSquare x) →
    CongruentToVerts (sOf Rstar) (tOf Rstar) (gaugeSquare x) candVerts

variable {InCollar : (Fin 9 → ℝ) → Prop}

/-- **Uniqueness.**  Every packing at `R*` is congruent to the exact `D₂` candidate. -/
theorem unique_at_Rstar (H : ExactFacts InCollar) {Q : Fin 4 → RegSquare} (hQ : Packing4At Rstar Q) :
    CongruentToVerts (sOf Rstar) (tOf Rstar) Q candVerts := by
  -- shrink to the test radius, where the gauge and the global certificate apply
  have hQd : Packing4At Rd Q := packing_mono Rd_pos Rd_lt_Rstar.le Rstar_lt_pi_div_two hQ
  obtain ⟨x, hx, hadm, hcong⟩ := eulerGaugeF_Rd Q hQd
  have hcol : InCollar x := H.cover x hx hadm
  -- the gauge configuration is a packing at R* too (same frames)
  have hx' : Packing4At Rstar (gaugeSquare x) := isPacking4_of_frameCongruent hcong hQ
  exact congruentToVerts_of_frameCongruent hcong (H.local_ x hcol hx')

/-- **No packing above `R*`.** -/
theorem no_packing_above (H : ExactFacts InCollar) {R : ℝ} (hR : Rstar < R) (hR1 : R < π / 2)
    (Q : Fin 4 → RegSquare) : ¬ Packing4At R Q := by
  intro hQ
  exact candidate_tight hR hR1 Q hQ (unique_at_Rstar H (packing_mono Rstar_pos hR.le hR1 hQ))

/-- **Upper bound, `(s, t)` form.**  Every packing of four congruent regular spherical squares has
    circumradius `≤ R* = arctan √(1 + √5)`. -/
theorem circumradius_le_Rstar (H : ExactFacts InCollar) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hst : s ^ 2 + t ^ 2 = 1) (Q : Fin 4 → RegSquare) (hQ : IsPacking4 s t Q) :
    circumradius s t ≤ Rstar := by
  by_contra h
  rw [not_le] at h
  have hpi := circumradius_le_pi_div_two (s := s) ht
  set R' := (Rstar + circumradius s t) / 2
  have h1 : Rstar < R' := by simp only [R']; linarith
  have h2 : R' ≤ circumradius s t := by simp only [R']; linarith
  have h3 : R' < π / 2 := by simp only [R']; linarith [Rstar_lt_pi_div_two]
  exact no_packing_above H h1 h3 Q
    (packing_at_of_le_circumradius (Rstar_pos.trans h1) h3 hs ht hst h2 hQ)

/-- **Existence.**  The exact `D₂` candidate is a packing at `R*`. -/
theorem n4_exists :
    ∃ Q : Fin 4 → RegSquare, Packing4At Rstar Q ∧
      ∀ i k, vert (sOf Rstar) (tOf Rstar) (Q i) k = candVerts i k :=
  candidate_exists

/-- **Four squares, exact (modulo `ExactFacts`).**  The candidate is a packing at `R*`, there is no
    packing at any `R ∈ (R*, π/2)`, and every packing at `R*` is congruent to the candidate
    (the analog of `N6.n6_main`). -/
theorem n4_main (H : ExactFacts InCollar) :
    (∃ Q : Fin 4 → RegSquare, Packing4At Rstar Q ∧
      ∀ i k, vert (sOf Rstar) (tOf Rstar) (Q i) k = candVerts i k) ∧
    (∀ R, Rstar < R → R < π / 2 → ∀ Q : Fin 4 → RegSquare, ¬ Packing4At R Q) ∧
    (∀ Q : Fin 4 → RegSquare, Packing4At Rstar Q →
      CongruentToVerts (sOf Rstar) (tOf Rstar) Q candVerts) :=
  ⟨n4_exists, fun _ hR hR1 Q => no_packing_above H hR hR1 Q, fun _ hQ => unique_at_Rstar H hQ⟩

end FourSqExact
