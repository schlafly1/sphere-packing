/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Sub-cell / residual coverage: a cell tree whose leaves are certified atoms (`fullOK`) or
  residual cells, and whose internal nodes split a cell 2×2×2 with rationally rounded children.
  `CT.check t` ⇒ every pose in `t.cell` overlaps or lies in a residual leaf.
-/
module

public import SphereTriangles.AtomCert
public meta import SphereTriangles.AtomCert


@[expose] public section

namespace SphereTriangles.AtomGlue

/-- Rational pose cell: centre (b, d, s), half-widths hd (d) and w (β, σ). -/
structure Cell where
  b : ℚ
  d : ℚ
  s : ℚ
  hd : ℚ
  w : ℚ
  deriving DecidableEq

def Cell.mem (c : Cell) (β d σ : ℝ) : Prop :=
  |β - c.b| ≤ c.w ∧ |d - c.d| ≤ c.hd ∧ |σ - c.s| ≤ c.w

inductive CT
  | atom (c : Cell) (A B : Fin 3 → AtomCore.ZV) (P : AtomCore.ZV) (D Dp E : Int)
  | resid (c : Cell)
  | split (c : Cell) (ch : Bool → Bool → Bool → CT)

def CT.cell : CT → Cell
  | atom c .. => c
  | resid c => c
  | split c _ => c

/-- Child (centre c, half-width h) covers the lower (`false`) or upper (`true`) half of
    [x₀ − H, x₀ + H]. -/
def halfOK (x₀ H c h : ℚ) : Bool → Bool
  | false => decide (c - h ≤ x₀ - H) && decide (x₀ ≤ c + h)
  | true => decide (c - h ≤ x₀) && decide (x₀ + H ≤ c + h)

def childOK (p q : Cell) (i j k : Bool) : Bool :=
  halfOK p.d p.hd q.d q.hd i && halfOK p.b p.w q.b q.w j && halfOK p.s p.w q.s q.w k

def all8 (f : Bool → Bool → Bool → Bool) : Bool :=
  f false false false && f false false true && f false true false && f false true true &&
  f true false false && f true false true && f true true false && f true true true

lemma all8_sound {f : Bool → Bool → Bool → Bool} (h : all8 f = true) (i j k : Bool) :
    f i j k = true := by
  simp only [all8, Bool.and_eq_true] at h
  cases i <;> cases j <;> cases k <;> tauto

def CT.check : CT → Bool
  | atom c A B P D Dp E => fullOK A B P D Dp E c.b c.d c.s c.hd c.w
  | resid _ => true
  | split c ch => all8 (fun i j k => childOK c (ch i j k).cell i j k && (ch i j k).check)

def CT.resids : CT → List Cell
  | atom .. => []
  | resid c => [c]
  | split _ ch =>
    (ch false false false).resids ++ (ch false false true).resids ++ (ch false true false).resids ++
    (ch false true true).resids ++ (ch true false false).resids ++ (ch true false true).resids ++
    (ch true true false).resids ++ (ch true true true).resids

lemma halfOK_mem {x₀ H c h : ℚ} {x : ℝ} (hx : |x - x₀| ≤ H) (bit : Bool)
    (ht : bit = true → (x₀ : ℝ) ≤ x) (hf : bit = false → x ≤ x₀)
    (hk : halfOK x₀ H c h bit = true) : |x - c| ≤ h := by
  obtain ⟨l, u⟩ := abs_le.1 hx
  cases bit
  · simp only [halfOK, Bool.and_eq_true, decide_eq_true_eq] at hk
    have a : (c : ℝ) - h ≤ x₀ - H := by exact_mod_cast hk.1
    have b : (x₀ : ℝ) ≤ c + h := by exact_mod_cast hk.2
    have := hf rfl; exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp only [halfOK, Bool.and_eq_true, decide_eq_true_eq] at hk
    have a : (c : ℝ) - h ≤ x₀ := by exact_mod_cast hk.1
    have b : (x₀ : ℝ) + H ≤ c + h := by exact_mod_cast hk.2
    have := ht rfl; exact abs_le.2 ⟨by linarith, by linarith⟩

open Classical in
lemma child_mem {p : Cell} {ch : Bool → Bool → Bool → CT}
    (h : ∀ i j k, childOK p (ch i j k).cell i j k = true) {β d σ : ℝ} (hm : p.mem β d σ) :
    ∃ i j k, (ch i j k).cell.mem β d σ := by
  obtain ⟨hb, hd, hs⟩ := hm
  refine ⟨decide ((p.d : ℝ) < d), decide ((p.b : ℝ) < β), decide ((p.s : ℝ) < σ), ?_⟩
  have hc := h (decide ((p.d : ℝ) < d)) (decide ((p.b : ℝ) < β)) (decide ((p.s : ℝ) < σ))
  simp only [childOK, Bool.and_eq_true] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  refine ⟨halfOK_mem hb _ ?_ ?_ h2, halfOK_mem hd _ ?_ ?_ h1, halfOK_mem hs _ ?_ ?_ h3⟩ <;>
    intro e <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at e <;>
    first | exact e | exact e.le

theorem CT.sound : ∀ t : CT, t.check = true → ∀ {β d σ : ℝ}, t.cell.mem β d σ →
    ¬ DisjointInteriors ((rotZ β).tri T0star) ((rotY d).tri ((rotZ σ).tri T0star)) ∨
    ∃ r ∈ t.resids, r.mem β d σ
  | .atom c A B P D Dp E, h, β, d, σ, hm =>
      Or.inl (fullOK_sound (A := A) (B := B) h hm.1 hm.2.1 hm.2.2)
  | .resid c, _, β, d, σ, hm => Or.inr ⟨c, List.mem_singleton_self _, hm⟩
  | .split c ch, h, β, d, σ, hm => by
      have hh := all8_sound h
      simp only [Bool.and_eq_true] at hh
      obtain ⟨i, j, k, hk⟩ := child_mem (fun i j k => (hh i j k).1) hm
      rcases CT.sound (ch i j k) (hh i j k).2 hk with h' | ⟨r, hr, hr'⟩
      · exact Or.inl h'
      · refine Or.inr ⟨r, ?_, hr'⟩
        simp only [CT.resids, List.mem_append]
        cases i <;> cases j <;> cases k <;> simp_all

end SphereTriangles.AtomGlue
