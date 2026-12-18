/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.GlobalAtoms
import FourSqExact.Main

/-! # Four squares, exact optimality: local soundness (shell and center)

The local analysis of `n4-exact/local` (`n4shell_check.c`) and `n4-exact/center` (`center_rig.py`), abstracted over the
contact functions.  A local model is a predicate `Pack ω` on body-frame perturbations `ω ∈ ℝ⁹` (rotation vectors of
squares 1, 2, 3; square 0 fixed) and contact functions `h_m` (C: `h_m(ω) = −(E_j n_m) · (E_i P_m)`) with the wedge
property: on a box where contact `m` is wedge-valid, a packing has `h_m ≥ 0`.

* Shell (`LTree`, `shell_cover`): leaves `O` (box outside the `ρ_out` ball), `C` (box inside the `ρ_in` ball), `W`
  (`Σ w_m h_m < 0` on the box with `w_m > 0` and every weighted contact wedge-valid): a valid tree over
  `[−ρ_out, ρ_out]⁹` shows that every packing with `|ω| ≤ ρ_out` has `|ω| ≤ ρ_in` (`weighted_leaf_sound` is the W leaf).
* Center (`center_unique`): if `λ_c ≥ 0`, packings have `f_c(ω) ≤ 0`, and `Σ λ_c f_c(ω) > 0` for
  `0 < |ω| ≤ ρ`, then a packing in the `ρ` ball has `ω = 0`; `pos_of_quadratic` gives the positivity from a quadratic
  lower bound `μ|ω|² − C|ω|³` (first-order equilibrium, second-order form, cubic remainder) when `Cρ < μ`.
* `local_of_certificates`: shell + center + the collar-to-body-frame reduction (`LocalReduction`) give the field
  `local_` of `ExactFacts`.

The norm is `nsq ω = Σ ωᵢ²` (C `check_O`/`check_C` compare `Σ ωᵢ²` with `ρ²`). -/

namespace FourSqExact

open Real SphereTriangles SquaresN3 FourSquares

/-- `|ω|²`. -/
def nsq (ω : Fin 9 → ℝ) : ℝ := ∑ i, ω i ^ 2

lemma nsq_nonneg (ω : Fin 9 → ℝ) : 0 ≤ nsq ω := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sq_le_nsq (ω : Fin 9 → ℝ) (i : Fin 9) : ω i ^ 2 ≤ nsq ω :=
  Finset.single_le_sum (f := fun i => ω i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma eq_zero_of_nsq {ω : Fin 9 → ℝ} (h : nsq ω = 0) : ω = 0 := by
  funext i
  have := sq_le_nsq ω i
  rw [h] at this
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))

/-- A local model: packings in body-frame coordinates and the contact functions with their wedge property. -/
structure LocalModel where
  Pack : (Fin 9 → ℝ) → Prop
  h : Fin 24 → (Fin 9 → ℝ) → ℝ
  wedge : Box → Fin 24 → Prop
  wedge_sound : ∀ B m ω, wedge B m → B.Mem ω → Pack ω → 0 ≤ h m ω

/-- Shell leaves: `O`, `C`, `W` with a list of (contact, weight). -/
inductive LAtom
  | out
  | center
  | weighted (ms : List (Fin 24 × ℝ))

/-- What each leaf test certifies on its box. -/
def LAtom.Holds (M : LocalModel) (ρin ρout : ℝ) (B : Box) : LAtom → Prop
  | .out => ∀ ω, B.Mem ω → ρout ^ 2 < nsq ω
  | .center => ∀ ω, B.Mem ω → nsq ω ≤ ρin ^ 2
  | .weighted ms => (∀ mw ∈ ms, 0 < mw.2 ∧ M.wedge B mw.1) ∧
      ∀ ω, B.Mem ω → (ms.map fun mw => mw.2 * M.h mw.1 ω).sum < 0

inductive LTree
  | leaf (a : LAtom)
  | node (v : Fin 9) (m : ℝ) (l r : LTree)

def LTree.Valid (M : LocalModel) (ρin ρout : ℝ) : LTree → Box → Prop
  | .leaf a, B => a.Holds M ρin ρout B
  | .node v m l r, B => l.Valid M ρin ρout (boxLower B v m) ∧ r.Valid M ρin ρout (boxUpper B v m)

lemma sum_nonneg_of_list (M : LocalModel) (ω : Fin 9 → ℝ) :
    ∀ ms : List (Fin 24 × ℝ), (∀ mw ∈ ms, 0 < mw.2 ∧ 0 ≤ M.h mw.1 ω) →
      0 ≤ (ms.map fun mw => mw.2 * M.h mw.1 ω).sum
  | [], _ => by simp
  | mw :: ms, h => by
      simp only [List.map_cons, List.sum_cons]
      have h1 := h mw (by simp)
      have h2 := sum_nonneg_of_list M ω ms (fun x hx => h x (by simp [hx]))
      have := mul_nonneg h1.1.le h1.2
      linarith

/-- **Weighted-leaf soundness.**  On a `W` leaf there is no packing. -/
theorem weighted_leaf_sound {M : LocalModel} {ρin ρout : ℝ} {B : Box} {ms : List (Fin 24 × ℝ)}
    (h : (LAtom.weighted ms).Holds M ρin ρout B) {ω : Fin 9 → ℝ} (hω : B.Mem ω) (hP : M.Pack ω) : False := by
  obtain ⟨hw, hneg⟩ := h
  have := sum_nonneg_of_list M ω ms fun mw hm =>
    ⟨(hw mw hm).1, M.wedge_sound B mw.1 ω (hw mw hm).2 hω hP⟩
  linarith [hneg ω hω]

theorem LTree.sound {M : LocalModel} {ρin ρout : ℝ} : ∀ (t : LTree) (B : Box), t.Valid M ρin ρout B →
    ∀ ω, B.Mem ω → M.Pack ω → nsq ω ≤ ρout ^ 2 → nsq ω ≤ ρin ^ 2
  | .leaf .out, _, h, ω, hω, _, hn => absurd hn (not_le.2 (h ω hω))
  | .leaf .center, _, h, ω, hω, _, _ => h ω hω
  | .leaf (.weighted _), _, h, ω, hω, hP, _ => (weighted_leaf_sound h hω hP).elim
  | .node v m l r, B, h, ω, hω, hP, hn => by
      rcases box_mem_split hω v m with h1 | h1
      · exact LTree.sound l _ h.1 ω h1 hP hn
      · exact LTree.sound r _ h.2 ω h1 hP hn

/-- The shell root box `[−ρ_out, ρ_out]⁹`. -/
def shellBox (ρout : ℝ) : Box := ⟨fun _ => -ρout, fun _ => ρout⟩

lemma mem_shellBox {ρout : ℝ} (h0 : 0 ≤ ρout) {ω : Fin 9 → ℝ} (h : nsq ω ≤ ρout ^ 2) :
    (shellBox ρout).Mem ω := by
  intro i
  have := sq_le_nsq ω i
  have h2 : ω i ^ 2 ≤ ρout ^ 2 := this.trans h
  have ha : |ω i| ≤ ρout := by rw [← sqrt_sq_eq_abs, ← sqrt_sq h0]; exact sqrt_le_sqrt h2
  have := neg_abs_le (ω i); have := le_abs_self (ω i)
  simp only [shellBox]
  constructor <;> linarith

/-- **Shell cover.**  A valid shell tree over `[−ρ_out, ρ_out]⁹`: every packing with `|ω| ≤ ρ_out` has
    `|ω| ≤ ρ_in`. -/
theorem shell_cover {M : LocalModel} {ρin ρout : ℝ} (h0 : 0 ≤ ρout) (t : LTree)
    (ht : t.Valid M ρin ρout (shellBox ρout)) :
    ∀ ω, M.Pack ω → nsq ω ≤ ρout ^ 2 → nsq ω ≤ ρin ^ 2 :=
  fun ω hP hn => t.sound _ ht ω (mem_shellBox h0 hn) hP hn

/-! ### The center ball -/

/-- **Center-ball uniqueness.** -/
theorem center_unique {ι : Type*} [Fintype ι] {Pack : (Fin 9 → ℝ) → Prop} {f : ι → (Fin 9 → ℝ) → ℝ}
    {lam : ι → ℝ} {ρ : ℝ} (hlam : ∀ c, 0 ≤ lam c) (hsign : ∀ ω, Pack ω → ∀ c, f c ω ≤ 0)
    (hpos : ∀ ω, 0 < nsq ω → nsq ω ≤ ρ ^ 2 → 0 < ∑ c, lam c * f c ω) :
    ∀ ω, Pack ω → nsq ω ≤ ρ ^ 2 → ω = 0 := by
  intro ω hP hn
  by_contra hne
  have h0 : 0 < nsq ω := by
    rcases (nsq_nonneg ω).lt_or_eq with h | h
    · exact h
    · exact absurd (eq_zero_of_nsq h.symm) hne
  have := hpos ω h0 hn
  have : ∑ c, lam c * f c ω ≤ 0 :=
    Finset.sum_nonpos fun c _ => mul_nonpos_of_nonneg_of_nonpos (hlam c) (hsign ω hP c)
  linarith

/-- **Quadratic domination.**  A lower bound `μ|ω|² − C|ω|³` with `Cρ < μ` is positive on `0 < |ω| ≤ ρ`. -/
theorem pos_of_quadratic {F : (Fin 9 → ℝ) → ℝ} {μ C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ : C * ρ < μ)
    (hF : ∀ ω, nsq ω ≤ ρ ^ 2 → μ * nsq ω - C * nsq ω * √(nsq ω) ≤ F ω) :
    ∀ ω, 0 < nsq ω → nsq ω ≤ ρ ^ 2 → 0 < F ω := by
  intro ω h0 hn
  have hs : √(nsq ω) ≤ ρ := by
    rw [show ρ = √(ρ ^ 2) from (sqrt_sq hρ0).symm]; exact sqrt_le_sqrt hn
  have h1 : C * √(nsq ω) ≤ C * ρ := mul_le_mul_of_nonneg_left hs hC
  have h2 : 0 < nsq ω * (μ - C * √(nsq ω)) := mul_pos h0 (by linarith)
  have := hF ω hn
  nlinarith

/-! ### Combination -/

/-- The collar-to-body-frame reduction: a collar point that is a packing at `R*` yields a body-frame
    perturbation `ω` with `|ω| ≤ ρ` that is a local packing, and `ω = 0` means congruence to the candidate.
    (Geometric input: rotation vectors of the `Rp q` of `collar_handoff`, `|ω_q| = angle(Rp q)`.) -/
structure LocalReduction (M : LocalModel) : Prop where
  toLocal : ∀ x, InCollar x → Packing4At Rstar (gaugeSquare x) →
    ∃ ω, nsq ω ≤ rhoC ^ 2 ∧ M.Pack ω ∧
      (ω = 0 → CongruentToVerts (sOf Rstar) (tOf Rstar) (gaugeSquare x) candVerts)

/-- **The field `local_` from the certificates.**  Shell tree from `ρ_out ≥ ρ` down to `ρ_in`, and center
    uniqueness in the `ρ_in` ball. -/
theorem local_of_certificates {M : LocalModel} (red : LocalReduction M) {ρin ρout : ℝ}
    (hout : rhoC ≤ ρout) (t : LTree) (ht : t.Valid M ρin ρout (shellBox ρout))
    (hcenter : ∀ ω, M.Pack ω → nsq ω ≤ ρin ^ 2 → ω = 0) :
    ∀ x, InCollar x → Packing4At Rstar (gaugeSquare x) →
      CongruentToVerts (sOf Rstar) (tOf Rstar) (gaugeSquare x) candVerts := by
  intro x hx hP
  obtain ⟨ω, hn, hPω, hcong⟩ := red.toLocal x hx hP
  have hr0 : 0 ≤ rhoC := by unfold rhoC; positivity
  have hn' : nsq ω ≤ ρout ^ 2 := hn.trans (pow_le_pow_left₀ hr0 hout 2)
  exact hcong (hcenter ω hPω (shell_cover (hr0.trans hout) t ht ω hPω hn'))

end FourSqExact
