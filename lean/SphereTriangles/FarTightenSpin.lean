/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Spin-table tighten rules (psi_min_at, d_min_tab) in Table-hits form. A list of rational boxes
  all missing the table's residual cells (`Bs.all (T.hits · = false)`, decidable) forbids every
  pose whose reduced forms fall in their union. `d_min` is the instance where the boxes cover
  d ∈ [1.3·r, D] for a β-range: a disjoint pair with β there has d > D. `psi_min` is the same
  with the roles of d and β swapped.
-/
module

public import SphereTriangles.FarBinSound
public meta import SphereTriangles.FarBinSound


@[expose] public section

namespace SphereTriangles.AtomGlue

theorem forbid_list (T : Table) (hT : T.ok = true) (Bs : List QBox)
    (hB : Bs.all (fun B => !T.hits B) = true) (β d σ : ℝ)
    (hd1 : 1.3 * Real.arcsin (Real.sqrt (3 / 7)) ≤ d) (hd2 : d ≤ 2 * Real.pi / 3)
    (hcov : ∀ β' σ', (DisjointInteriors ((rotZ β).tri T0star) ((rotY d).tri ((rotZ σ).tri T0star)) ↔
      DisjointInteriors ((rotZ β').tri T0star) ((rotY d).tri ((rotZ σ').tri T0star))) →
      ∃ B ∈ Bs, B.mem β' d σ') :
    ¬ DisjointInteriors ((rotZ β).tri T0star) ((rotY d).tri ((rotZ σ).tri T0star)) := by
  rcases Table.sound T hT β d σ hd1 hd2 with h | ⟨β', σ', he, hr⟩
  · exact h
  · obtain ⟨B, hBm, hm⟩ := hcov β' σ' he
    have h1 := Table.hits_of_resid hr hm
    have h2 := List.all_eq_true.1 hB B hBm
    rw [h1] at h2; exact absurd h2 (by simp)

/-- d_min rule: disjoint ⇒ d > D whenever the boxes forbid [1.3r, D] on the pose's reduced forms. -/
theorem d_min_rule (T : Table) (hT : T.ok = true) (Bs : List QBox)
    (hB : Bs.all (fun B => !T.hits B) = true) (D : ℝ) (hD : D ≤ 2 * Real.pi / 3) (β d σ : ℝ)
    (hd1 : 1.3 * Real.arcsin (Real.sqrt (3 / 7)) ≤ d)
    (hcov : d ≤ D → ∀ β' σ',
      (DisjointInteriors ((rotZ β).tri T0star) ((rotY d).tri ((rotZ σ).tri T0star)) ↔
        DisjointInteriors ((rotZ β').tri T0star) ((rotY d).tri ((rotZ σ').tri T0star))) →
      ∃ B ∈ Bs, B.mem β' d σ')
    (hdisj : DisjointInteriors ((rotZ β).tri T0star) ((rotY d).tri ((rotZ σ).tri T0star))) :
    D < d := by
  by_contra h; push_neg at h
  exact forbid_list T hT Bs hB β d σ hd1 (le_trans h hD) (hcov h) hdisj

end SphereTriangles.AtomGlue
