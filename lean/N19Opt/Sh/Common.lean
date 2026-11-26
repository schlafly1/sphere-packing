/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Entries of the shell certificates at `u = uStar`: the 63 constraint entries (as in
  `N19Opt.BrCommon`, at the new level) and the shell entry `144 - 10²⁰ · |x|² ≤ 0`, valid whenever
  the squared distance to `what` is at least `rhoSq = (1.2·10⁻⁹)²`.
-/
module

public import N19Opt.BrCommon
public meta import N19Opt.BrCommon
public import N19Opt.Sh.Cons
public meta import N19Opt.Sh.Cons

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Sh

open Pl Real

noncomputable section

/-- Squared radius of the localization ball: `ρ = 1.2·10⁻⁹`. -/
def rhoSq : ℝ := (12 / 10 ^ 10) ^ 2

/-- Squared distance of `w` to the reference point `what`. -/
def distSq (w : Fin 19 → Vec3) : ℝ :=
  ∑ i, ((w i 0 - what i 0) ^ 2 + (w i 1 - what i 1) ^ 2 + (w i 2 - what i 2) ^ 2)

/-- The shell polynomial `144 - 10²⁰ · Σ_j x_j²`. -/
def shP : Poly := ([], 144) :: (List.range 54).map (fun j => ([j, j], -(10 : ℤ) ^ 20))

/-- The shell entry (exact, remainder `0`). -/
def shT : TM := (shP, 0)

lemma eval_shP (x : ℕ → ℝ) :
    eval shP x = 144 - 10 ^ 20 * ((List.range 54).map fun j => x j ^ 2).sum := by
  have h : ∀ l : List ℕ, eval (l.map (fun j => ([j, j], -(10 : ℤ) ^ 20))) x =
      -(10 ^ 20 * (l.map fun j => x j ^ 2).sum) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, eval_cons, ih, List.map_cons, List.sum_cons]
      simp only [evalM, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      push_cast; ring
  rw [shP, eval_cons, h]
  simp only [evalM, List.map_nil, List.prod_nil]
  push_cast; ring

lemma sum_xOf (w : Fin 19 → Vec3) (hw0 : w 0 = 0) :
    ((List.range 54).map fun j => xOf w j ^ 2).sum = distSq w := by
  rw [sum_reindex, distSq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three]
  by_cases hi : i = 0
  · subst hi; simp [hw0, what_zero]
  · simp only [if_neg hi, xOf_var w i _ hi]

/-- The shell entry is valid outside the open ball of radius `ρ`. -/
lemma shellFact (w : Fin 19 → Vec3) (hw : InNbhd w) (hs : rhoSq ≤ distSq w) : EntFact w shT := by
  refine ⟨eval shP (xOf w), ?_, rep_exact _⟩
  rw [eval_shP, sum_xOf w hw.1]
  unfold rhoSq at hs
  nlinarith

/-- Constraint entries at the level `uStar`. -/
lemma entFactS (w : Fin 19 → Vec3) (hw : InNbhd w) {J : Fin 19} {E : Fin 3} {I : Fin 19} {A : Fin 3}
    {T : TM} (hd : dot (nrmD (vert uStar w J) E) (vert uStar w I A) ≤ 0)
    (hT : chkC (consTMS J E I A) T = true) : EntFact w T :=
  ⟨_, mul_nonpos_iff.2 (Or.inl ⟨by positivity, hd⟩),
    rep_of_chkC (ctx_of w hw).1 (consRepS w hw.1 _ (ctx_of w hw).1 J E I A) hT⟩

end

end Sh
end N19Opt
end SphereTriangles
