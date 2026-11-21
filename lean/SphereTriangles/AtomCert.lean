/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Full per-atom certificate for the θ* base triangle: `fullOK` (decidable) ⇒ every pose
  (β, d, σ) in the rational cell [β₀ ± w] × [d₀ ± hd] × [σ₀ ± w] has overlapping interiors.
-/
module

public import SphereTriangles.BaseTri
public meta import SphereTriangles.BaseTri


@[expose] public section

namespace SphereTriangles.AtomGlue
open IV

/-- Rounding radius allowed between mid-pose vertices and the atom's integer vertices. -/
def ρq : ℚ := 1 / 2 ^ 27
/-- Rational `S ≥ sin R = √3/2`. -/
def Sq : ℚ := 1732050808 / 2000000000

def fullOK (A B : Fin 3 → AtomCore.ZV) (P : AtomCore.ZV) (D Dp E : Int)
    (β₀ d₀ σ₀ hd w : ℚ) : Bool :=
  decide (0 ≤ hd) && decide (0 ≤ w) && decide (hd + Sq * w + ρq ≤ (E : ℚ) / D) &&
  cellOK tvI β₀ d₀ σ₀ ρq A B D && AtomCore.atomCheckZ A B P D Dp E

theorem fullOK_sound {A B : Fin 3 → AtomCore.ZV} {P : AtomCore.ZV} {D Dp E : Int}
    {β₀ d₀ σ₀ hd w : ℚ} (h : fullOK A B P D Dp E β₀ d₀ σ₀ hd w = true)
    {β d σ : ℝ} (hb : |β - β₀| ≤ w) (hdd : |d - d₀| ≤ hd) (hs : |σ - σ₀| ≤ w) :
    ¬ DisjointInteriors ((rotZ β).tri T0star) ((rotY d).tri ((rotZ σ).tri T0star)) := by
  simp only [fullOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, hbud⟩, hc⟩, ha⟩ := h
  have hS : (0 : ℝ) ≤ (Sq : ℝ) := by norm_num [Sq]
  have hS2 : (3 / 4 : ℝ) ≤ (Sq : ℝ) ^ 2 := by norm_num [Sq]
  have hbud' : ((hd : ℚ) : ℝ) + (Sq : ℝ) * (w : ℝ) + (ρq : ℝ) ≤ (E : ℝ) / D := by
    have := (Rat.cast_le (K := ℝ)).2 hbud; push_cast at this; exact this
  exact cell_of_check T0star tvI T0star_X hS (T0star_hT hS2) (by exact_mod_cast h0)
    (by exact_mod_cast h1) (by norm_num [ρq]) hb hdd hs hbud' hc ha

end SphereTriangles.AtomGlue
