/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Gap 4, part 1: the combinatorial skeleton of the far-region leaf log (of the former
  Python far search; see docs/HISTORY.md).
  A shard is a binary tree of boxes in the 8 B&B coordinates. Lines: K (killed input box),
  S (tightened box split on coordinate k at m), C (collar leaf), V (small leaf), P (collar peel).
  `LT.check` checks that the tree is consistent: the logged input boxes match, and the children are
  the two halves of the tightened box. `LT.sound` then shows that every point of the root box is
  covered by one of the remaining *obligations*:
  · `kill b r`: b was killed for reason r (tighten/pairdist/G1/G2/G3/exact). This is the replay
    of filter_and_tighten / AC-3, still to do.
  · `removed a b`: x ∈ a \ b (the tightening step removed it). Same replay.
  · `peeled a b`: x ∈ a \ b, removed by the collar peel (local certificate).
  · `collar b`, `small b`: leaves handed to the collar certificate, or (for V) a failure.
-/
module

public import Mathlib
public meta import Mathlib


@[expose] public section

namespace SphereTriangles.Leaf

/-- Box with rational bounds `lo i ≤ x i ≤ hi i`, i < 8 (lists of length 8). -/
structure Box where
  lo : List ℚ
  hi : List ℚ
  deriving DecidableEq

def Box.mem (b : Box) (x : Fin 8 → ℝ) : Prop :=
  ∀ i : Fin 8, (b.lo.getD i 0 : ℝ) ≤ x i ∧ x i ≤ (b.hi.getD i 0 : ℝ)

def Box.ok (b : Box) : Bool := b.lo.length == 8 && b.hi.length == 8

inductive LT
  | kill (b : Box) (r : String)
  | collar (b : Box)
  | small (b : Box)
  | split (t : Box) (k : Fin 8) (m : ℚ) (l r : LT)
  | peel (a c : Box) (t : LT)

inductive Ob
  | kill (b : Box) (r : String)
  | collar (b : Box)
  | small (b : Box)
  | removed (a b : Box)
  | peeled (a b : Box)

def Ob.holds (x : Fin 8 → ℝ) : Ob → Prop
  | .kill b _ => b.mem x
  | .collar b => b.mem x
  | .small b => b.mem x
  | .removed a b => a.mem x ∧ ¬ b.mem x
  | .peeled a b => a.mem x ∧ ¬ b.mem x

/-- `inp` is the node's input box (given by the parent). -/
def LT.check : LT → Box → Bool
  | .kill b _, inp => b == inp
  | .collar b, _ => b.ok
  | .small b, _ => b.ok
  | .split t k m l r, inp =>
      t.ok && l.check ⟨t.lo, t.hi.set k m⟩ && r.check ⟨t.lo.set k m, t.hi⟩
  | .peel a c t, inp => a == inp && t.check c

def LT.obls : LT → Box → List Ob
  | .kill b r, _ => [.kill b r]
  | .collar b, inp => [.collar b, .removed inp b]
  | .small b, inp => [.small b, .removed inp b]
  | .split t k m l r, inp =>
      .removed inp t :: (l.obls ⟨t.lo, t.hi.set k m⟩ ++ r.obls ⟨t.lo.set k m, t.hi⟩)
  | .peel a c t, _ => .peeled a c :: t.obls c

lemma getD_set_ne {l : List ℚ} {k i : ℕ} {m : ℚ} (h : i ≠ k) : (l.set k m).getD i 0 = l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

lemma getD_set_eq {l : List ℚ} {k : ℕ} {m : ℚ} (hk : k < l.length) : (l.set k m).getD k 0 = m := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hk, Option.getD_some]

theorem LT.sound : ∀ (t : LT) (inp : Box), t.check inp = true → ∀ x, inp.mem x →
    ∃ o ∈ t.obls inp, o.holds x
  | .kill b r, inp, h, x, hx => by
      simp only [LT.check, beq_iff_eq] at h; subst h
      exact ⟨_, List.mem_singleton_self _, hx⟩
  | .collar b, inp, _, x, hx => by
      by_cases hb : b.mem x
      · exact ⟨.collar b, by simp [LT.obls], hb⟩
      · exact ⟨.removed inp b, by simp [LT.obls], hx, hb⟩
  | .small b, inp, _, x, hx => by
      by_cases hb : b.mem x
      · exact ⟨.small b, by simp [LT.obls], hb⟩
      · exact ⟨.removed inp b, by simp [LT.obls], hx, hb⟩
  | .split t k m l r, inp, h, x, hx => by
      simp only [LT.check, Bool.and_eq_true, Box.ok, beq_iff_eq] at h
      obtain ⟨⟨⟨hlo, hhi⟩, hl⟩, hr⟩ := h
      by_cases ht : t.mem x
      · by_cases hk : x k ≤ m
        · obtain ⟨o, ho, ho'⟩ := LT.sound l _ hl x (by
            intro i; obtain ⟨a, b⟩ := ht i
            refine ⟨a, ?_⟩
            by_cases e : (i : ℕ) = k
            · have : i = k := Fin.ext e
              subst this; rw [getD_set_eq (by omega)]; exact hk
            · rw [getD_set_ne e]; exact b)
          exact ⟨o, by simp [LT.obls, ho], ho'⟩
        · push_neg at hk
          obtain ⟨o, ho, ho'⟩ := LT.sound r _ hr x (by
            intro i; obtain ⟨a, b⟩ := ht i
            refine ⟨?_, b⟩
            by_cases e : (i : ℕ) = k
            · have : i = k := Fin.ext e
              subst this; rw [getD_set_eq (by omega)]; exact hk.le
            · rw [getD_set_ne e]; exact a)
          exact ⟨o, by simp [LT.obls, ho], ho'⟩
      · exact ⟨.removed inp t, by simp [LT.obls], hx, ht⟩
  | .peel a c t, inp, h, x, hx => by
      simp only [LT.check, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, ht⟩ := h
      by_cases hc : c.mem x
      · obtain ⟨o, ho, ho'⟩ := LT.sound t c ht x hc
        exact ⟨o, by simp [LT.obls, ho], ho'⟩
      · exact ⟨.peeled a c, by simp [LT.obls], hx, hc⟩

end SphereTriangles.Leaf
