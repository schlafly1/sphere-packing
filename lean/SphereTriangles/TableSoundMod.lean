/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  `Table.sound` with the 120° wrap made explicit: the reduced pose (β', σ') returned for a
  residual leaf is congruent to (β, σ) modulo 2π/3. This is what lets a perturbation bound on
  (β, σ) be transported to the table's coordinates (`BoxCover` through the wrap).
-/
module

public import SphereTriangles.TableCert
public meta import SphereTriangles.TableCert


@[expose] public section

namespace SphereTriangles.Symmetry
open AtomGlue

theorem disjoint_reduce_mod (β d σ : ℝ) : ∃ (n m : ℤ),
    0 ≤ β - n * (2 * Real.pi / 3) ∧ β - n * (2 * Real.pi / 3) < 2 * Real.pi / 3 ∧
    0 ≤ σ - m * (2 * Real.pi / 3) ∧ σ - m * (2 * Real.pi / 3) < 2 * Real.pi / 3 ∧
    (DisjointInteriors ((rotZ β).tri T0star) ((rotY d).tri ((rotZ σ).tri T0star)) ↔
     DisjointInteriors ((rotZ (β - n * (2 * Real.pi / 3))).tri T0star)
       ((rotY d).tri ((rotZ (σ - m * (2 * Real.pi / 3))).tri T0star))) := by
  have pA : Function.Periodic (fun b => ((rotZ b).tri T0star).openInterior) (2 * Real.pi / 3) :=
    fun b => interior_rotZ_add b
  have pB : Function.Periodic (fun s => ((rotY d).tri ((rotZ s).tri T0star)).openInterior)
      (2 * Real.pi / 3) := fun s => interior_B_add d s
  obtain ⟨n, hn0, hn1⟩ := reduce β
  obtain ⟨m, hm0, hm1⟩ := reduce σ
  refine ⟨n, m, hn0, hn1, hm0, hm1, ?_⟩
  have eA := pA.sub_int_mul_eq (x := β) n
  have eB := pB.sub_int_mul_eq (x := σ) m
  unfold DisjointInteriors; rw [eA, eB]

end SphereTriangles.Symmetry

namespace SphereTriangles.AtomGlue
open IV

theorem Table.sound_mod (T : Table) (h : T.ok = true) (β d σ : ℝ)
    (hd1 : 1.3 * Real.arcsin (Real.sqrt (3 / 7)) ≤ d) (hd2 : d ≤ 2 * Real.pi / 3) :
    ¬ DisjointInteriors ((rotZ β).tri T0star) ((rotY d).tri ((rotZ σ).tri T0star)) ∨
    ∃ (n m : ℤ), T.Resid (β - n * (2 * Real.pi / 3)) d (σ - m * (2 * Real.pi / 3)) ∧
      -(2 * Real.pi / 3) ≤ β - n * (2 * Real.pi / 3) ∧ β - n * (2 * Real.pi / 3) < 0 ∧
      0 ≤ σ - m * (2 * Real.pi / 3) ∧ σ - m * (2 * Real.pi / 3) < 2 * Real.pi / 3 := by
  simp only [Table.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨q0, q1⟩, s0⟩, s1⟩, cd⟩, cb⟩, cs⟩, hg⟩ := h
  have hq := le_inradius T.k T.q q0 q1 s0 s1
  obtain ⟨tb1, tb2⟩ := tp_bounds
  obtain ⟨n, m, hb0, hb1, hs0, hs1, he⟩ := Symmetry.disjoint_reduce_mod β d σ
  generalize hB : β - (n : ℝ) * (2 * Real.pi / 3) = β₁ at hb0 hb1 he
  generalize hS : σ - (m : ℝ) * (2 * Real.pi / 3) = σ' at hs0 hs1 he
  obtain ⟨β', hβ'⟩ : ∃ x : ℝ, x = β₁ - 2 * Real.pi / 3 := ⟨_, rfl⟩
  have hβn : β' = β - ((n + 1 : ℤ) : ℝ) * (2 * Real.pi / 3) := by rw [hβ', ← hB]; push_cast; ring
  have he' : DisjointInteriors ((rotZ β₁).tri T0star) ((rotY d).tri ((rotZ σ').tri T0star)) ↔
      DisjointInteriors ((rotZ β').tri T0star) ((rotY d).tri ((rotZ σ').tri T0star)) := by
    have e := Symmetry.interior_rotZ_add (β₁ - 2 * Real.pi / 3)
    rw [sub_add_cancel] at e; rw [hβ']
    unfold DisjointInteriors; rw [e]
  have hpos : (0 : ℝ) < 2 * Real.pi / 3 := by positivity
  have hpi := Real.pi_pos
  obtain ⟨d₀, hd₀, hdd⟩ := coverOK_sound _ _ _ _ cd d (by push_cast; linarith) (by linarith)
  obtain ⟨b₀, hb₀, hbb⟩ := coverOK_sound _ _ _ _ cb β' (by push_cast; linarith [hβ']) (by push_cast; linarith [hβ'])
  obtain ⟨s₀, hs₀, hss⟩ := coverOK_sound _ _ _ _ cs σ' (by push_cast; linarith) (by linarith)
  have hgo := hg d₀ hd₀ b₀ hb₀ s₀ hs₀
  simp only [Table.gridOK, Bool.and_eq_true, decide_eq_true_eq] at hgo
  have hm : (T.tree d₀ b₀ s₀).cell.mem β' d σ' := by rw [hgo.1]; exact ⟨hbb, hdd, hss⟩
  rcases CT.sound _ hgo.2 hm with h' | ⟨r, hr, hr'⟩
  · left; rwa [he, he']
  · right
    refine ⟨n + 1, m, ?_, ?_, ?_, hS ▸ hs0, hS ▸ hs1⟩
    · rw [← hβn, hS]; exact ⟨d₀, hd₀, b₀, hb₀, s₀, hs₀, r, hr, hr'⟩
    · rw [← hβn, hβ']; linarith
    · rw [← hβn, hβ']; linarith

end SphereTriangles.AtomGlue
