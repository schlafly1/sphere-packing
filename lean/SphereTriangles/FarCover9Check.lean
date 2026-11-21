/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 11 (item 4): a Bool check for `Cover9` with rational reference data, using
  π ∈ [3.141592, 3.141593]. `cover9_of_check` makes generated box lists checkable by `norm_num` (kernel `decide` gets stuck on ℚ).
-/
module

public import SphereTriangles.FarPairCover
public meta import SphereTriangles.FarPairCover


@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.Far SphereTriangles.AtomGlue

def piLo : ℚ := 3141592 / 1000000
def piHi : ℚ := 3141593 / 1000000

/-- Rational lower/upper bounds for t·2π/3. -/
def shLo (t : ℤ) : ℚ := if 0 ≤ t then t * (2 * piLo / 3) else t * (2 * piHi / 3)
def shHi (t : ℤ) : ℚ := if 0 ≤ t then t * (2 * piHi / 3) else t * (2 * piLo / 3)

lemma pi_bounds : (piLo : ℝ) ≤ Real.pi ∧ Real.pi ≤ piHi := by
  have a := Real.pi_gt_d6; have b := Real.pi_lt_d6
  unfold piLo piHi; push_cast; constructor <;> linarith

lemma sh_bounds (t : ℤ) : ((shLo t : ℚ) : ℝ) ≤ t * (2 * Real.pi / 3) ∧
    t * (2 * Real.pi / 3) ≤ ((shHi t : ℚ) : ℝ) := by
  obtain ⟨l, h⟩ := pi_bounds
  unfold shLo shHi
  split_ifs with ht
  · have : (0 : ℝ) ≤ t := by exact_mod_cast ht
    push_cast; constructor <;> nlinarith
  · have : (t : ℝ) < 0 := by push_neg at ht; exact_mod_cast ht
    push_cast; constructor <;> nlinarith

def boxOK (B : QBox) (β₀ d₀ σ₀ eb ed es : ℚ) (tb ts : ℤ) : Bool :=
  decide (B.bl ≤ β₀ + shLo tb - eb) && decide (β₀ + shHi tb + eb ≤ B.bh) &&
  decide (B.dl ≤ d₀ - ed) && decide (d₀ + ed ≤ B.dh) &&
  decide (B.sl ≤ σ₀ + shLo ts - es) && decide (σ₀ + shHi ts + es ≤ B.sh)

def cover9Check (Bs : List QBox) (β₀ d₀ σ₀ eb ed es : ℚ) : Bool :=
  [(-1 : ℤ), 0, 1].all fun tb => [(-1 : ℤ), 0, 1].all fun ts =>
    Bs.any fun B => boxOK B β₀ d₀ σ₀ eb ed es tb ts

theorem cover9_of_check {Bs : List QBox} {β₀ d₀ σ₀ eb ed es : ℚ}
    (h : cover9Check Bs β₀ d₀ σ₀ eb ed es = true) :
    Cover9 Bs β₀ d₀ σ₀ eb ed es := by
  intro tb ts htb hts
  have tb3 : tb = -1 ∨ tb = 0 ∨ tb = 1 := by rw [abs_le] at htb; omega
  have ts3 : ts = -1 ∨ ts = 0 ∨ ts = 1 := by rw [abs_le] at hts; omega
  have hm : tb ∈ [(-1 : ℤ), 0, 1] := by rcases tb3 with rfl | rfl | rfl <;> simp
  have hn : ts ∈ [(-1 : ℤ), 0, 1] := by rcases ts3 with rfl | rfl | rfl <;> simp
  unfold cover9Check at h
  rw [List.all_eq_true] at h
  have h2 := h tb hm; rw [List.all_eq_true] at h2
  obtain ⟨B, hB, hok⟩ := List.any_eq_true.1 (h2 ts hn)
  simp only [boxOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := hok
  obtain ⟨b1, b2⟩ := sh_bounds tb; obtain ⟨s1, s2⟩ := sh_bounds ts
  have q1 : ((B.bl : ℚ) : ℝ) ≤ ((β₀ + shLo tb - eb : ℚ) : ℝ) := by exact_mod_cast o1
  have q2 : ((β₀ + shHi tb + eb : ℚ) : ℝ) ≤ ((B.bh : ℚ) : ℝ) := by exact_mod_cast o2
  have q3 : ((B.dl : ℚ) : ℝ) ≤ ((d₀ - ed : ℚ) : ℝ) := by exact_mod_cast o3
  have q4 : ((d₀ + ed : ℚ) : ℝ) ≤ ((B.dh : ℚ) : ℝ) := by exact_mod_cast o4
  have q5 : ((B.sl : ℚ) : ℝ) ≤ ((σ₀ + shLo ts - es : ℚ) : ℝ) := by exact_mod_cast o5
  have q6 : ((σ₀ + shHi ts + es : ℚ) : ℝ) ≤ ((B.sh : ℚ) : ℝ) := by exact_mod_cast o6
  push_cast at q1 q2 q3 q4 q5 q6
  exact ⟨B, hB, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Smoke test: one box enclosing all nine windows passes the check by `norm_num`. -/
example : Cover9 [⟨-5, 3, 1, 2, -3, 5⟩] ((-1 : ℚ) : ℝ) ((3/2 : ℚ) : ℝ) ((1 : ℚ) : ℝ)
    ((1/10 : ℚ) : ℝ) ((1/10 : ℚ) : ℝ) ((1/10 : ℚ) : ℝ) :=
  cover9_of_check (by norm_num [cover9Check, boxOK, shLo, shHi, piLo, piHi])

end SphereTriangles.Far.G1
