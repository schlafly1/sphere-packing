/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 13 (final wiring pieces).
  * `beta_known` / `sigma_known`: compare the actual pair angles to a reference pose pair whose
    relative rotation has an explicitly known ZYZ decomposition (a₀, d₀, b₀) — no choice involved,
    so rational references enter with δ = 0.
  * `unary_witness`: the unary half of `BoxCoverMod` from one residual cell centre per bin.
-/
module

public import SphereTriangles.FarS0Bound
public meta import SphereTriangles.FarS0Bound


@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.Far SphereTriangles.AtomGlue

variable {Cfg : Type} {n : ℕ}

theorem beta_known (S : Poses Cfg n) (c : Cfg) (i j : Fin n) {P0i P0j Q0i : Rot}
    (a₀ d₀ b₀ εi εj s₀ : ℝ)
    (hi : Close (S.P c i) P0i εi) (hj : Close (S.P c j) P0j εj)
    (l0 : ∀ x, Q0i.app (P0i.app x) = x) (r0 : ∀ x, P0i.app (Q0i.app x) = x)
    (hrel : ∀ x, Q0i.app (P0j.app x) = (rotZ a₀).app ((rotY d₀).app ((rotZ b₀).app x)))
    (hd₀ : 0 ≤ Real.sin d₀) (hs0 : 0 < s₀) (hs : s₀ ≤ Real.sin (S.ang c i j).2.1) :
    ∃ k : ℤ, |(S.ang c i j).1 - (a₀ + k * (2 * Real.pi))| ≤ Real.pi * (εi + εj) / s₀ := by
  obtain ⟨-, -, -, he⟩ := S.ang_spec c i j
  have hc := rel_close hi hj (S.left c i) (S.right c i) l0 r0
  have hu := he (ev 2); rw [rel_e2] at hu
  have hu₀ : (Q0i.comp P0j).app (ev 2) = _ := hrel (ev 2)
  rw [rel_e2] at hu₀
  have un : ∀ Q : Rot, dot (Q.app (ev 2)) (Q.app (ev 2)) = 1 := fun Q => unit_rot Q ev2_unit
  exact azimuth_angle _ _ _ _ _ _ s₀ _ hu hu₀ (un _) (un _) hs0 hs hd₀ (hc (ev 2) ev2_unit)

theorem sigma_known (S : Poses Cfg n) (c : Cfg) (i j : Fin n) {P0i P0j Q0i Q0j : Rot}
    (a₀ d₀ b₀ εi εj s₀ : ℝ)
    (hi : Close (S.P c i) P0i εi) (hj : Close (S.P c j) P0j εj)
    (l0 : ∀ x, Q0i.app (P0i.app x) = x) (r0 : ∀ x, P0i.app (Q0i.app x) = x)
    (l0j : ∀ x, Q0j.app (P0j.app x) = x) (r0j : ∀ x, P0j.app (Q0j.app x) = x)
    (hrel : ∀ x, Q0i.app (P0j.app x) = (rotZ a₀).app ((rotY d₀).app ((rotZ b₀).app x)))
    (hd₀ : 0 ≤ Real.sin d₀) (hs0 : 0 < s₀) (hs : s₀ ≤ Real.sin (S.ang c i j).2.1) :
    ∃ k : ℤ, |(Real.pi - (S.ang c i j).2.2) - ((Real.pi - b₀) + k * (2 * Real.pi))| ≤
      Real.pi * (εi + εj) / s₀ := by
  obtain ⟨-, -, -, he⟩ := S.ang_spec c i j
  have hc := rel_close hj hi (S.left c j) (S.right c j) l0j r0j
  have hl : ∀ x, ((S.Pi c j).comp (S.P c i)).app ((S.rel c i j).app x) = x := fun x => by
    show (S.Pi c j).app ((S.P c i).app ((S.Pi c i).app ((S.P c j).app x))) = x
    rw [S.right, S.left]
  have hl₀ : ∀ x, (Q0j.comp P0i).app ((Q0i.comp P0j).app x) = x := fun x => by
    show Q0j.app (P0i.app (Q0i.app (P0j.app x))) = x
    rw [r0, l0j]
  have hu := inv_e2 _ _ _ _ _ he hl
  have hu₀ := inv_e2 (Q0i.comp P0j) _ _ _ _ hrel hl₀
  have un : ∀ Q : Rot, dot (Q.app (ev 2)) (Q.app (ev 2)) = 1 := fun Q => unit_rot Q ev2_unit
  have := azimuth_angle _ _ _ _ _ _ s₀ _ hu hu₀ (un _) (un _) hs0 hs hd₀ (hc (ev 2) ev2_unit)
  rwa [add_comm εj εi] at this

/-- A residual cell's centre is a residual point (widths are nonnegative). -/
lemma resid_centre (T : Table) {d₀ b₀ s₀ : ℚ} (hd : d₀ ∈ T.ds) (hb : b₀ ∈ T.bs) (hs : s₀ ∈ T.ss)
    {r : Cell} (hr : r ∈ (T.tree d₀ b₀ s₀).resids) (hw : 0 ≤ r.w) (hh : 0 ≤ r.hd) :
    T.Resid r.b r.d r.s := by
  have hw' : (0 : ℝ) ≤ r.w := by exact_mod_cast hw
  have hh' : (0 : ℝ) ≤ r.hd := by exact_mod_cast hh
  exact ⟨d₀, hd, b₀, hb, s₀, hs, r, hr, by simp [hw'], by simp [hh'], by simp [hw']⟩

/-- Unary half of `BoxCoverMod`: one residual point inside a box of every unary list. -/
theorem unary_witness {M : ℕ} (T : Table) (ub : Fin n → Fin M → List QBox) (bin : Cfg → Fin n → Fin M)
    {β d σ : ℝ} (hr : T.Resid β d σ) (hb : ∀ i u, ∃ B ∈ ub i u, B.mem β d σ) :
    ∀ c i, ∃ β d σ, T.Resid β d σ ∧ ∃ B ∈ ub i (bin c i), B.mem β d σ :=
  fun c i => ⟨β, d, σ, hr, hb i (bin c i)⟩

end SphereTriangles.Far.G1
