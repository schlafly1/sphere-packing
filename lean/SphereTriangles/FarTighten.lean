/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Gap 4 (cont.): soundness of the order-propagation part of `tighten` (in the former `n5_far.py`):
  lo₂ ← max lo₂ lo₀, lo₄ ← max lo₄ lo₀, lo₆ ← max lo₆ (max lo₂ lo₄), hi₀ ← min hi₀ (min hi₂ hi₄),
  hi₂ ← min hi₂ hi₆, hi₄ ← min hi₄ hi₆, lo₅ ← max lo₅ lo₃, hi₃ ← min hi₃ hi₅,
  followed by the kill when some lo > hi. Not yet covered: the 2π − … perimeter rule, the
  `_root_up/_root_dn` colatitude roots, `psi_min_at`, and the `d_min_tab` bound on t₁.
-/
module

public import SphereTriangles.FarCoords
public meta import SphereTriangles.FarCoords


@[expose] public section

namespace SphereTriangles.Far

def InBox (lo hi x : Fin 8 → ℝ) : Prop := ∀ k, lo k ≤ x k ∧ x k ≤ hi k

noncomputable def tightenLo (lo : Fin 8 → ℝ) : Fin 8 → ℝ
  | ⟨2, _⟩ => max (lo 2) (lo 0)
  | ⟨4, _⟩ => max (lo 4) (lo 0)
  | ⟨6, _⟩ => max (lo 6) (max (max (lo 2) (lo 0)) (max (lo 4) (lo 0)))
  | ⟨5, _⟩ => max (lo 5) (lo 3)
  | k => lo k

noncomputable def tightenHi (hi : Fin 8 → ℝ) : Fin 8 → ℝ
  | ⟨0, _⟩ => min (hi 0) (min (hi 2) (hi 4))
  | ⟨2, _⟩ => min (hi 2) (hi 6)
  | ⟨4, _⟩ => min (hi 4) (hi 6)
  | ⟨3, _⟩ => min (hi 3) (hi 5)
  | k => hi k

theorem tighten_sound {lo hi x : Fin 8 → ℝ} (hx : Normalized x) (hb : InBox lo hi x) :
    InBox (tightenLo lo) (tightenHi hi) x := by
  have := hx.t12; have := hx.t13; have := hx.t24; have := hx.t34; have := hx.psi23
  obtain ⟨l0, u0⟩ := hb 0; obtain ⟨l2, u2⟩ := hb 2; obtain ⟨l3, u3⟩ := hb 3
  obtain ⟨l4, u4⟩ := hb 4; obtain ⟨l5, u5⟩ := hb 5; obtain ⟨l6, u6⟩ := hb 6
  obtain ⟨l1, u1⟩ := hb 1; obtain ⟨l7, u7⟩ := hb 7
  intro k
  match k with
  | ⟨0, _⟩ => exact (show lo 0 ≤ x 0 ∧ x 0 ≤ min (hi 0) (min (hi 2) (hi 4)) from
      ⟨l0, le_min u0 (le_min (by linarith) (by linarith))⟩)
  | ⟨1, _⟩ => exact (show lo 1 ≤ x 1 ∧ x 1 ≤ hi 1 from ⟨l1, u1⟩)
  | ⟨2, _⟩ => exact (show max (lo 2) (lo 0) ≤ x 2 ∧ x 2 ≤ min (hi 2) (hi 6) from
      ⟨max_le l2 (by linarith), le_min u2 (by linarith)⟩)
  | ⟨3, _⟩ => exact (show lo 3 ≤ x 3 ∧ x 3 ≤ min (hi 3) (hi 5) from
      ⟨l3, le_min u3 (by linarith)⟩)
  | ⟨4, _⟩ => exact (show max (lo 4) (lo 0) ≤ x 4 ∧ x 4 ≤ min (hi 4) (hi 6) from
      ⟨max_le l4 (by linarith), le_min u4 (by linarith)⟩)
  | ⟨5, _⟩ => exact (show max (lo 5) (lo 3) ≤ x 5 ∧ x 5 ≤ hi 5 from
      ⟨max_le l5 (by linarith), u5⟩)
  | ⟨6, _⟩ => exact (show max (lo 6) (max (max (lo 2) (lo 0)) (max (lo 4) (lo 0))) ≤ x 6 ∧
      x 6 ≤ hi 6 from ⟨max_le l6 (max_le (max_le (by linarith) (by linarith))
        (max_le (by linarith) (by linarith))), u6⟩)
  | ⟨7, _⟩ => exact (show lo 7 ≤ x 7 ∧ x 7 ≤ hi 7 from ⟨l7, u7⟩)

/-- The `tighten` kill: an empty tightened coordinate interval excludes every normalized point. -/
theorem tighten_kill {lo hi x : Fin 8 → ℝ} (hx : Normalized x) (hb : InBox lo hi x) (k : Fin 8)
    (hk : tightenHi hi k < tightenLo lo k) : False := by
  have h := tighten_sound hx hb k; linarith [h.1, h.2]

end SphereTriangles.Far
