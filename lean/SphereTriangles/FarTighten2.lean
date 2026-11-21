/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Gap 4 (cont.): the perimeter rules of `tighten` (in the former `n5_far.py`). For centres i ≠ j
  among T₁..T₄: t₁ ≤ d(cᵢ,cⱼ) ≤ d(cᵢ,S) + d(S,cⱼ) ≤ (π − tᵢ) + (π − tⱼ), so
  tᵢ + tⱼ + t₁ ≤ 2π, which gives hiᵢ ≤ 2π − lo₀ − loⱼ and hi₀ ≤ 2π − loᵢ − loⱼ; with t₂, t₃ ≤ t₄
  it also gives t₂, t₃ ≤ π − t₁/2. (EPS slack only widens these.)
  Not covered yet: `psi_min_at` azimuth windows and the `d_min_tab` lower bound on t₁, which both
  depend on the G2 spin table.
-/
module

public import SphereTriangles.FarCentre
public meta import SphereTriangles.FarCentre


@[expose] public section

namespace SphereTriangles.Far

lemma S_unit : dot S S = 1 := by simp [dot, S]

lemma centre_succ (x : Fin 8 → ℝ) (i : Fin 4) :
    centre x i.succ = cen (x ⟨2 * i, by omega⟩) (x ⟨2 * i + 1, by omega⟩) := by
  fin_cases i <;> rfl

/-- Colatitudes of the four moving centres lie in [0, π]. -/
def TRange (x : Fin 8 → ℝ) : Prop := ∀ i : Fin 4, 0 ≤ x ⟨2 * i, by omega⟩ ∧ x ⟨2 * i, by omega⟩ ≤ Real.pi

lemma perim_core {ti pi tj pj t1 : ℝ} (hi : 0 ≤ ti ∧ ti ≤ Real.pi) (hj : 0 ≤ tj ∧ tj ≤ Real.pi)
    (p : t1 ≤ sdist (cen ti pi) (cen tj pj)) : ti + tj + t1 ≤ 2 * Real.pi := by
  have tri := sdist_triangle (cen_unit ti pi) S_unit (cen_unit tj pj)
  have a := centre_bound_south (ψ := pi) ⟨le_refl ti, hi.2⟩ hi.1
  have b := centre_bound_south (ψ := pj) ⟨le_refl tj, hj.2⟩ hj.1
  have e : sdist S (cen tj pj) = sdist (cen tj pj) S := sdist_comm _ _
  linarith

theorem perimeter {x : Fin 8 → ℝ} (hx : Normalized x) (hr : TRange x) {i j : Fin 4} (hij : i ≠ j) :
    x ⟨2 * i, by omega⟩ + x ⟨2 * j, by omega⟩ + x 0 ≤ 2 * Real.pi := by
  have p := hx.pin i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
  rw [centre_succ, centre_succ] at p
  exact perim_core (hr i) (hr j) p

/-- t₂ ≤ π − t₁/2 and t₃ ≤ π − t₁/2. -/
theorem t2_t3_le {x : Fin 8 → ℝ} (hx : Normalized x) (hr : TRange x) :
    x 2 ≤ Real.pi - x 0 / 2 ∧ x 4 ≤ Real.pi - x 0 / 2 := by
  have a : x 2 + x 6 + x 0 ≤ 2 * Real.pi := perimeter hx hr (i := 1) (j := 3) (by decide)
  have b : x 4 + x 6 + x 0 ≤ 2 * Real.pi := perimeter hx hr (i := 2) (j := 3) (by decide)
  have := hx.t24; have := hx.t34
  exact ⟨by linarith, by linarith⟩

end SphereTriangles.Far
