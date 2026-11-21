/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Whole spin-table certificate for the θ* base triangle. A table is: the d-centres `ds`
  (half-width `hd`), β-centres `bs` and σ-centres `ss` (half-width `w`), the inradius witness
  `q`, and a cell tree for each grid cell. `tableOK` (decidable) ⇒ every pose with
  1.3·r ≤ d ≤ 2π/3 (r = arcsin √(3/7) the inradius) either overlaps, or is equivalent under the
  120° symmetry to a pose in a residual leaf.
  Convention: Lean β = −β_table, so the β axis covers [−2π/3, 0].
-/
module

public import SphereTriangles.CellTree
public meta import SphereTriangles.CellTree
public import SphereTriangles.Symmetry
public meta import SphereTriangles.Symmetry


@[expose] public section

namespace SphereTriangles.AtomGlue
open IV

/-- Rational upper bound for 2π/3 (π < 3.14159265358979323847). -/
def tpu : ℚ := 2 * 3.14159265358979323847 / 3
/-- Rational lower bound for 2π/3. -/
def tpl : ℚ := 2 * 3.14159265358979323846 / 3

lemma tp_bounds : (tpl : ℝ) < 2 * Real.pi / 3 ∧ 2 * Real.pi / 3 < (tpu : ℝ) := by
  have h1 := Real.pi_gt_d20; have h2 := Real.pi_lt_d20
  constructor <;> simp only [tpl, tpu] <;> push_cast <;> linarith

structure Table where
  k : ℕ
  q : ℚ
  hd : ℚ
  w : ℚ
  ds : List ℚ
  bs : List ℚ
  ss : List ℚ
  tree : ℚ → ℚ → ℚ → CT

def Table.gridOK (T : Table) (d₀ b₀ s₀ : ℚ) : Bool :=
  decide ((T.tree d₀ b₀ s₀).cell = ⟨b₀, d₀, s₀, T.hd, T.w⟩) && (T.tree d₀ b₀ s₀).check

def Table.ok (T : Table) : Bool :=
  decide (0 ≤ T.q) && decide (T.q ≤ 1) && decide (0 ≤ (csK T.k T.q).1.hi) &&
  decide ((csK T.k T.q).1.hi ^ 2 ≤ 3 / 7) &&
  coverOK T.hd tpu (13 / 10 * T.q) T.ds && coverOK T.w 0 (-tpu) T.bs && coverOK T.w tpu 0 T.ss &&
  T.ds.all (fun d₀ => T.bs.all (fun b₀ => T.ss.all (fun s₀ => T.gridOK d₀ b₀ s₀)))

/-- Residual leaves of the whole table. -/
def Table.Resid (T : Table) (β d σ : ℝ) : Prop :=
  ∃ d₀ ∈ T.ds, ∃ b₀ ∈ T.bs, ∃ s₀ ∈ T.ss, ∃ r ∈ (T.tree d₀ b₀ s₀).resids, r.mem β d σ

theorem Table.sound (T : Table) (h : T.ok = true) (β d σ : ℝ)
    (hd1 : 1.3 * Real.arcsin (Real.sqrt (3 / 7)) ≤ d) (hd2 : d ≤ 2 * Real.pi / 3) :
    ¬ DisjointInteriors ((rotZ β).tri T0star) ((rotY d).tri ((rotZ σ).tri T0star)) ∨
    ∃ β' σ', (DisjointInteriors ((rotZ β).tri T0star) ((rotY d).tri ((rotZ σ).tri T0star)) ↔
      DisjointInteriors ((rotZ β').tri T0star) ((rotY d).tri ((rotZ σ').tri T0star))) ∧
      T.Resid β' d σ' := by
  simp only [Table.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨q0, q1⟩, s0⟩, s1⟩, cd⟩, cb⟩, cs⟩, hg⟩ := h
  have hq := le_inradius T.k T.q q0 q1 s0 s1
  obtain ⟨tb1, tb2⟩ := tp_bounds
  obtain ⟨β₁, σ', hb0, hb1, hs0, hs1, he⟩ := Symmetry.disjoint_reduce β d σ
  obtain ⟨β', hβ'⟩ : ∃ x : ℝ, x = β₁ - 2 * Real.pi / 3 := ⟨_, rfl⟩
  have he' : DisjointInteriors ((rotZ β₁).tri T0star) ((rotY d).tri ((rotZ σ').tri T0star)) ↔
      DisjointInteriors ((rotZ β').tri T0star) ((rotY d).tri ((rotZ σ').tri T0star)) := by
    have e := Symmetry.interior_rotZ_add (β₁ - 2 * Real.pi / 3)
    rw [sub_add_cancel] at e; rw [hβ']
    unfold DisjointInteriors; rw [e]
  have hpos : (0 : ℝ) < 2 * Real.pi / 3 := by linarith
  obtain ⟨d₀, hd₀, hdd⟩ := coverOK_sound _ _ _ _ cd d (by push_cast; linarith) (by linarith)
  obtain ⟨b₀, hb₀, hbb⟩ := coverOK_sound _ _ _ _ cb β' (by push_cast; linarith [hβ']) (by push_cast; linarith [hβ'])
  obtain ⟨s₀, hs₀, hss⟩ := coverOK_sound _ _ _ _ cs σ' (by push_cast; linarith) (by linarith)
  have hgo := hg d₀ hd₀ b₀ hb₀ s₀ hs₀
  simp only [Table.gridOK, Bool.and_eq_true, decide_eq_true_eq] at hgo
  have hm : (T.tree d₀ b₀ s₀).cell.mem β' d σ' := by rw [hgo.1]; exact ⟨hbb, hdd, hss⟩
  rcases CT.sound _ hgo.2 hm with h' | ⟨r, hr, hr'⟩
  · left; rwa [he, he']
  · right; exact ⟨β', σ', he.trans he', d₀, hd₀, b₀, hb₀, s₀, hs₀, r, hr, hr'⟩

end SphereTriangles.AtomGlue
