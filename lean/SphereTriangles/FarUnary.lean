/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 17 (gap 2): unary witness wiring. One residual cell r of the table (located
  by its tree keys d₀ ∈ ds, b₀ ∈ bs, s₀ ∈ ss) supplies the unary half of `BoxCoverMod` whenever
  every unary list contains a box around r's centre — e.g. the point box `QBox.pt r`.
-/
module

public import SphereTriangles.FarKnownRef
public meta import SphereTriangles.FarKnownRef


@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.Far SphereTriangles.AtomGlue

def QBox.pt (r : Cell) : QBox := ⟨r.b, r.b, r.d, r.d, r.s, r.s⟩

lemma QBox.pt_mem (r : Cell) : (QBox.pt r).mem r.b r.d r.s := by
  simp [QBox.pt, QBox.mem]

theorem unary_of_cell {Cfg : Type} {n M : ℕ} (T : Table) {d₀ b₀ s₀ : ℚ}
    (hd : d₀ ∈ T.ds) (hb : b₀ ∈ T.bs) (hs : s₀ ∈ T.ss) {r : Cell}
    (hr : r ∈ (T.tree d₀ b₀ s₀).resids) (hw : 0 ≤ r.w) (hh : 0 ≤ r.hd)
    (ub : Fin n → Fin M → List QBox) (bin : Cfg → Fin n → Fin M)
    (hbox : ∀ i u, QBox.pt r ∈ ub i u) :
    ∀ c i, ∃ β d σ, T.Resid β d σ ∧ ∃ B ∈ ub i (bin c i), B.mem β d σ :=
  unary_witness T ub bin (resid_centre T hd hb hs hr hw hh)
    fun i u => ⟨QBox.pt r, hbox i u, QBox.pt_mem r⟩

end SphereTriangles.Far.G1
