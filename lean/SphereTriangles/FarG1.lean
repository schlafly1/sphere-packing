/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Gap 4 (cont.): soundness of the `G1` kill (`G1.prune_with_valid` in the former `n5_far.py`) at the level
  of the arc-consistency pruning. Spins are binned into `M` bins of the 120° period; `dom i b`
  says bin b of triangle i is still allowed; `unary i b` is the single-triangle test
  `P[k,b,·] ≤ thresh`, `compat i j bi bj` the pair test.

  The kill is sound once every true configuration's spin bins `a` satisfy the tests
  (`Admissible`). That is the geometric link to `Table.sound`: a disjoint pair at distance d has
  its reduced relative spins in a residual cell, and the reference/perturbation slack
  (Dᵢ + Dⱼ + dd + sinR(db+ds) + EPS) moves the table lookup by at most the threshold. This file
  proves the combinatorial step; the geometric link (true config ⇒ `Admissible`, via
  `Table.sound`) is still an obligation.
-/
module

public import SphereTriangles.TableCert
public meta import SphereTriangles.TableCert


@[expose] public section

namespace SphereTriangles.Far.G1

variable {n M : ℕ}

/-- Tests applied by the pruning. -/
structure Tests (n M : ℕ) where
  unary : Fin n → Fin M → Bool
  compat : Fin n → Fin n → Fin M → Fin M → Bool

/-- A bin assignment passing every test. -/
def Admissible (T : Tests n M) (a : Fin n → Fin M) : Prop :=
  (∀ i, T.unary i (a i) = true) ∧ ∀ i j, i ≠ j → T.compat i j (a i) (a j) = true

/-- One pruning step (unary filter, or AC revision of `i` against `j`). -/
def revise (T : Tests n M) (dom : Fin n → Fin M → Bool) (i j : Fin n) :
    Fin n → Fin M → Bool :=
  fun k b => dom k b && (k ≠ i || i = j ||
    (T.unary i b && (List.finRange M).any fun c => dom j c && T.compat i j b c))

lemma revise_keeps (T : Tests n M) {a : Fin n → Fin M} (ha : Admissible T a)
    {dom : Fin n → Fin M → Bool} (hd : ∀ k, dom k (a k) = true) (i j : Fin n) :
    ∀ k, revise T dom i j k (a k) = true := by
  intro k
  simp only [revise, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_finRange, true_and]
  refine ⟨hd k, ?_⟩
  by_cases hk : k = i
  · subst hk
    by_cases hij : k = j
    · exact Or.inl (Or.inr hij)
    · exact Or.inr ⟨ha.1 k, a j, hd j, ha.2 k j hij⟩
  · exact Or.inl (Or.inl hk)

/-- Any sequence of revisions. -/
def run (T : Tests n M) (dom : Fin n → Fin M → Bool) : List (Fin n × Fin n) → Fin n → Fin M → Bool
  | [] => dom
  | (i, j) :: s => run T (revise T dom i j) s

lemma run_keeps (T : Tests n M) {a : Fin n → Fin M} (ha : Admissible T a) :
    ∀ (s : List (Fin n × Fin n)) (dom : Fin n → Fin M → Bool), (∀ k, dom k (a k) = true) →
      ∀ k, run T dom s k (a k) = true
  | [], _, hd => hd
  | (i, j) :: s, dom, hd => run_keeps T ha s _ (revise_keeps T ha hd i j)

/-- G1 kill soundness: if the pruning (started from the full domain) empties some triangle's
    domain, then no admissible bin assignment exists. -/
theorem kill_sound (T : Tests n M) (s : List (Fin n × Fin n)) (k : Fin n)
    (hk : ∀ b, run T (fun _ _ => true) s k b = false) (a : Fin n → Fin M) :
    ¬ Admissible T a := by
  intro ha
  have := run_keeps T ha s (fun _ _ => true) (fun _ => rfl) k
  rw [hk] at this; exact Bool.false_ne_true this

end SphereTriangles.Far.G1
