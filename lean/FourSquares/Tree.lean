/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Four squares, part 1: boxes, certificate trees, and multi-pass certificates.

  This file is pure combinatorics of boxes in ℝ⁹ and has no geometry.  It models the
  `N4CERT01` certificate trees of `programs/squares_cert/` (depth-first preorder records of
  splits and leaves) and proves the two facts that the search and the replay take for granted:

  * `CTree.cover`: the leaves of a split tree cover its root box, for any split points; and
  * `PassCertified.excluded`: a multi-pass certificate, in which the open (`survivor`) leaves of
    one pass are the roots of the next pass, excludes a predicate from its root box as soon as
    every non-survivor leaf box excludes it.

  Whether a particular leaf box really excludes a configuration is not decided here.  For the
  four-squares search that is the per-leaf fact checked outside Lean by the Python replay.
-/
module

public import Mathlib.Basic.Real.Basic
public meta import Mathlib.Basic.Real.Basic


@[expose] public section

namespace FourSquares

/-- A closed box `∏ᵢ [lo i, hi i]` in the nine gauge coordinates. -/
structure Box where
  lo : Fin 9 → ℝ
  hi : Fin 9 → ℝ

namespace Box

/-- Membership in a closed box. -/
def Mem (B : Box) (x : Fin 9 → ℝ) : Prop := ∀ i, B.lo i ≤ x i ∧ x i ≤ B.hi i

/-- The lower child of a split of variable `v` at `m`: the upper end of `v` becomes `m`. -/
def lower (B : Box) (v : Fin 9) (m : ℝ) : Box := ⟨B.lo, Function.update B.hi v m⟩

/-- The upper child of a split of variable `v` at `m`: the lower end of `v` becomes `m`. -/
def upper (B : Box) (v : Fin 9) (m : ℝ) : Box := ⟨Function.update B.lo v m, B.hi⟩

/-- A point of a box lies in one of the two closed children of any split.  No condition on the
    split point is needed: if `m` is outside `[lo v, hi v]`, one child simply contains the box. -/
theorem mem_lower_or_upper {B : Box} {x : Fin 9 → ℝ} (hx : B.Mem x) (v : Fin 9) (m : ℝ) :
    (B.lower v m).Mem x ∨ (B.upper v m).Mem x := by
  unfold Box.Mem at hx ⊢
  rcases le_total (x v) m with h | h
  · left
    intro i
    simp only [lower, Function.update_apply]
    split_ifs with hi
    · subst hi; exact ⟨(hx _).1, h⟩
    · exact hx i
  · right
    intro i
    simp only [upper, Function.update_apply]
    split_ifs with hi
    · subst hi; exact ⟨h, (hx _).2⟩
    · exact hx i

end Box

/-- Leaf kinds of an `N4CERT01` tree.  `cap`, `minpair`, `overlap`, and `pairref` are kills; the
    pair `(i, j)` and the overlap witness point are recorded in the file.  A `pairref` leaf
    carries a pair-local sub-tree in the file; here it is one leaf whose box must be excluded.
    A `survivor` leaf is an open box left at the node cap, to be covered by the next pass. -/
inductive Leaf where
  | cap (i j : Fin 4)
  | minpair (i j : Fin 4)
  | overlap (i j : Fin 4) (p : Fin 3 → ℝ)
  | pairref (i j : Fin 4)
  | survivor

/-- The open (non-kill) leaf kind. -/
def Leaf.IsSurvivor : Leaf → Prop
  | .survivor => True
  | _ => False

/-- A certificate tree: a leaf, or a split of variable `v` at the point `m` with a lower and an
    upper child.  In the file, `m` is a binary64 word, read as an exact dyadic rational. -/
inductive CTree where
  | leaf (k : Leaf)
  | split (v : Fin 9) (m : ℝ) (lo hi : CTree)

namespace CTree

/-- The leaf boxes of a tree with root box `B`, in preorder, each with its leaf kind. -/
def leaves : CTree → Box → List (Box × Leaf)
  | leaf k, B => [(B, k)]
  | split v m l h, B => l.leaves (B.lower v m) ++ h.leaves (B.upper v m)

/-- **Coverage.** Every point of the root box lies in some leaf box. -/
theorem cover (T : CTree) {B : Box} {x : Fin 9 → ℝ} (hx : B.Mem x) :
    ∃ p ∈ T.leaves B, p.1.Mem x := by
  induction T generalizing B with
  | leaf k => exact ⟨(B, k), by simp [leaves], hx⟩
  | split v m l h ihl ihh =>
    rcases B.mem_lower_or_upper hx v m with h1 | h1
    · obtain ⟨p, hp, hpx⟩ := ihl h1
      exact ⟨p, by simp [leaves, hp], hpx⟩
    · obtain ⟨p, hp, hpx⟩ := ihh h1
      exact ⟨p, by simp [leaves, hp], hpx⟩

end CTree

/-- `Excluded P B`: no point of the box `B` satisfies `P`. -/
def Excluded (P : (Fin 9 → ℝ) → Prop) (B : Box) : Prop := ∀ x, B.Mem x → ¬ P x

/-- If every leaf box of a tree excludes `P`, the root box excludes `P`. -/
theorem CTree.excluded (T : CTree) {P : (Fin 9 → ℝ) → Prop} {B : Box}
    (h : ∀ p ∈ T.leaves B, Excluded P p.1) : Excluded P B := by
  intro x hx hP
  obtain ⟨p, hp, hpx⟩ := T.cover hx
  exact h p hp x hpx hP

/-- An `(n+1)`-pass certificate for the box `B`.  With `n = 0` it is a single tree with no
    survivor leaves.  With `n + 1` passes it is a tree whose non-survivor leaves exclude `P` and
    whose survivor leaves have `n`-pass certificates of their own.  The four-squares run has three
    passes, `PassCertified P 2 root`: pass 0 is the 12-level pre-split of the root followed by the
    4096 chunk trees; each pass-0 survivor box is split 3 levels into 8 pass-1 chunks; and each
    pass-1 survivor box is split 3 levels into 8 pass-2 chunks, which leave no survivors. -/
def PassCertified (P : (Fin 9 → ℝ) → Prop) : ℕ → Box → Prop
  | 0, B => ∃ T : CTree, ∀ p ∈ T.leaves B, ¬ p.2.IsSurvivor ∧ Excluded P p.1
  | n + 1, B => ∃ T : CTree, ∀ p ∈ T.leaves B,
      (p.2.IsSurvivor → PassCertified P n p.1) ∧ (¬ p.2.IsSurvivor → Excluded P p.1)

/-- **Multi-pass soundness.** A multi-pass certificate excludes `P` from its root box. -/
theorem PassCertified.excluded {P : (Fin 9 → ℝ) → Prop} :
    ∀ (n : ℕ) (B : Box), PassCertified P n B → Excluded P B
  | 0, B, ⟨T, hT⟩ => T.excluded fun p hp => (hT p hp).2
  | n + 1, B, ⟨T, hT⟩ => T.excluded fun p hp => by
      by_cases hs : p.2.IsSurvivor
      · exact PassCertified.excluded n p.1 ((hT p hp).1 hs)
      · exact (hT p hp).2 hs

/-- Monotonicity of exclusion in the box. -/
theorem Excluded.mono {P : (Fin 9 → ℝ) → Prop} {B B' : Box} (h : Excluded P B)
    (hsub : ∀ x, B'.Mem x → B.Mem x) : Excluded P B' :=
  fun x hx => h x (hsub x hx)

end FourSquares
