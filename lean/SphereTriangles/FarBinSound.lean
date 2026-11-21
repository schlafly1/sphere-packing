/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  G1 tests recomputed from the Lean `Table`. A test is a rational box in (β, d, σ) and passes iff
  some residual cell of the table meets it (`Table.hits`, decidable). This over-approximates
  residual-cell membership: if the reduced pose lies in the box and in a residual cell, the test
  passes (`Table.hits_of_resid`). Hence `BinSound` reduces to `BoxCover`: the reduced pose of each
  pair lies in the box of its bins (reference pose enlarged by the slack
  D_i + D_j + dd + sinR·(db + ds), as in `prune_with_valid`).
  The same `hits = false` certificate gives the forbidden-region facts behind `psi_min_at` and
  `d_min_tab` (`forbid_of_not_hits`).
-/
module

public import SphereTriangles.FarG1Link
public meta import SphereTriangles.FarG1Link


@[expose] public section

namespace SphereTriangles.AtomGlue

structure QBox where
  bl : ℚ
  bh : ℚ
  dl : ℚ
  dh : ℚ
  sl : ℚ
  sh : ℚ

def QBox.mem (B : QBox) (β d σ : ℝ) : Prop :=
  (B.bl : ℝ) ≤ β ∧ β ≤ B.bh ∧ (B.dl : ℝ) ≤ d ∧ d ≤ B.dh ∧ (B.sl : ℝ) ≤ σ ∧ σ ≤ B.sh

def Cell.hits (r : Cell) (B : QBox) : Bool :=
  decide (r.b - r.w ≤ B.bh) && decide (B.bl ≤ r.b + r.w) &&
  decide (r.d - r.hd ≤ B.dh) && decide (B.dl ≤ r.d + r.hd) &&
  decide (r.s - r.w ≤ B.sh) && decide (B.sl ≤ r.s + r.w)

lemma Cell.hits_of_mem {r : Cell} {B : QBox} {β d σ : ℝ} (hr : r.mem β d σ) (hB : B.mem β d σ) :
    r.hits B = true := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨b1, b2, d1, d2, s1, s2⟩ := hB
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  obtain ⟨h3a, h3b⟩ := abs_le.1 h3
  simp only [Cell.hits, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> (rw [← Rat.cast_le (K := ℝ)]; push_cast; linarith)

def Table.allResids (T : Table) : List Cell :=
  T.ds.flatMap fun d₀ => T.bs.flatMap fun b₀ => T.ss.flatMap fun s₀ => (T.tree d₀ b₀ s₀).resids

def Table.hits (T : Table) (B : QBox) : Bool := T.allResids.any (·.hits B)

theorem Table.hits_of_resid {T : Table} {B : QBox} {β d σ : ℝ} (hr : T.Resid β d σ)
    (hB : B.mem β d σ) : T.hits B = true := by
  obtain ⟨d₀, hd, b₀, hb, s₀, hs, r, hr, hm⟩ := hr
  simp only [Table.hits, List.any_eq_true]
  exact ⟨r, by simp only [Table.allResids, List.mem_flatMap]; exact ⟨d₀, hd, b₀, hb, s₀, hs, hr⟩,
    Cell.hits_of_mem hm hB⟩

/-- A box missing every residual cell is forbidden: every pose all of whose reduced forms lie in
    it overlaps. -/
theorem forbid_of_not_hits (T : Table) (hT : T.ok = true) (B : QBox) (hB : T.hits B = false)
    (β d σ : ℝ) (hd1 : 1.3 * Real.arcsin (Real.sqrt (3 / 7)) ≤ d) (hd2 : d ≤ 2 * Real.pi / 3)
    (hcov : ∀ β' σ', (DisjointInteriors ((rotZ β).tri T0star) ((rotY d).tri ((rotZ σ).tri T0star)) ↔
      DisjointInteriors ((rotZ β').tri T0star) ((rotY d).tri ((rotZ σ').tri T0star))) →
      B.mem β' d σ') :
    ¬ DisjointInteriors ((rotZ β).tri T0star) ((rotY d).tri ((rotZ σ).tri T0star)) := by
  rcases Table.sound T hT β d σ hd1 hd2 with h | ⟨β', σ', he, hr⟩
  · exact h
  · have := Table.hits_of_resid hr (hcov β' σ' he); rw [hB] at this; exact absurd this (by simp)

end SphereTriangles.AtomGlue

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.AtomGlue

variable {n M : ℕ} {Cfg : Type}

/-- G1 tests from per-bin boxes, decided against the table. -/
def testsOf (T : Table) (ub : Fin n → Fin M → QBox) (cb : Fin n → Fin n → Fin M → Fin M → QBox) :
    Tests n M :=
  ⟨fun i u => T.hits (ub i u), fun i j u v => T.hits (cb i j u v)⟩

/-- The geometric obligation: the boxes cover the reduced poses. -/
def BoxCover (T : Table) (F : PairFrame Cfg n) (ub : Fin n → Fin M → QBox)
    (cb : Fin n → Fin n → Fin M → Fin M → QBox) (bin : Cfg → Fin n → Fin M) : Prop :=
  (∀ c i, ∃ β d σ, T.Resid β d σ ∧ (ub i (bin c i)).mem β d σ) ∧
  ∀ c i j, i ≠ j → ∀ β' σ',
    (DisjointInteriors ((rotZ (F.β c i j)).tri T0star)
        ((rotY (F.d c i j)).tri ((rotZ (F.σ c i j)).tri T0star)) ↔
      DisjointInteriors ((rotZ β').tri T0star) ((rotY (F.d c i j)).tri ((rotZ σ').tri T0star))) →
    (cb i j (bin c i) (bin c j)).mem β' (F.d c i j) σ'

theorem binSound_of_cover (T : Table) (F : PairFrame Cfg n) (ub : Fin n → Fin M → QBox)
    (cb : Fin n → Fin n → Fin M → Fin M → QBox) (bin : Cfg → Fin n → Fin M)
    (h : BoxCover T F ub cb bin) : BinSound T F (testsOf T ub cb) bin := by
  refine ⟨fun c i => ?_, fun c i j hij β' σ' he hr => ?_⟩
  · obtain ⟨β, d, σ, hr, hm⟩ := h.1 c i
    exact Table.hits_of_resid hr hm
  · exact Table.hits_of_resid hr (h.2 c i j hij β' σ' he)

end SphereTriangles.Far.G1
