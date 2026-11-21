/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Per-atom glue: the rounding hypotheses `hA`/`hB` of `cell_not_disjoint` are discharged by the
  decidable check `cellOK` (rational cell centre β₀, d₀, σ₀; interval cos/sin via `csK`;
  vertex enclosures `X`). Includes the √3 enclosure and the θ* base-triangle vertex enclosures
  (R = 60°: vertices (√3/2,0,1/2), (−√3/4,±3/4,1/2)).
-/
module

public import SphereTriangles.TrigK
public meta import SphereTriangles.TrigK
public import SphereTriangles.CellGlue
public meta import SphereTriangles.CellGlue


@[expose] public section

namespace SphereTriangles.AtomGlue
open OverlapCert IV

/-- Rational enclosure of √3. -/
def s3 : I := ⟨1732050807 / 1000000000, 1732050808 / 1000000000⟩

lemma mem_sqrt3 : mem (Real.sqrt 3) s3 := by
  simp only [mem, s3]; push_cast
  constructor
  · have h := Real.sqrt_le_sqrt (show ((1732050807 / 1000000000 : ℝ)) ^ 2 ≤ 3 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  · have h := Real.sqrt_le_sqrt (show (3 : ℝ) ≤ (1732050808 / 1000000000 : ℝ) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h

/-- θ* base-triangle vertices (circumradius 60°). -/
noncomputable def tv : Fin 3 → Vec3 :=
  ![![(1 / 2 : ℝ) * Real.sqrt 3, 0, 1 / 2], ![(-1 / 4 : ℝ) * Real.sqrt 3, 3 / 4, 1 / 2],
    ![(-1 / 4 : ℝ) * Real.sqrt 3, -3 / 4, 1 / 2]]

def tvI : Fin 3 → Fin 3 → I :=
  ![![mul (const (1 / 2)) s3, const 0, const (1 / 2)],
    ![mul (const (-1 / 4)) s3, const (3 / 4), const (1 / 2)],
    ![mul (const (-1 / 4)) s3, const (-3 / 4), const (1 / 2)]]

lemma mem_c (q : ℚ) (x : ℝ) (h : x = q) : mem x (const q) := h ▸ mem_const q

lemma mem_tv : ∀ k i, mem (tv k i) (tvI k i) := by
  have h2 : mem ((1 / 2 : ℝ) * Real.sqrt 3) (mul (const (1 / 2)) s3) := by
    have := mem_mul (mem_const (1 / 2)) mem_sqrt3; push_cast at this; exact this
  have h4 : mem ((-1 / 4 : ℝ) * Real.sqrt 3) (mul (const (-1 / 4)) s3) := by
    have := mem_mul (mem_const (-1 / 4)) mem_sqrt3; push_cast at this; exact this
  intro k i
  fin_cases k <;> fin_cases i <;> simp only [tv, tvI] <;>
    first | exact h2 | exact h4 | (apply mem_c; norm_num)

lemma tv_unit : ∀ k, dot (tv k) (tv k) = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  intro k; fin_cases k
  · have e : dot (tv 0) (tv 0) = ((1 / 2 : ℝ) * Real.sqrt 3) * ((1 / 2 : ℝ) * Real.sqrt 3)
        + 0 * 0 + (1 / 2) * (1 / 2) := rfl
    refine e.trans ?_; linear_combination (1 / 4 : ℝ) * h3
  · have e : dot (tv 1) (tv 1) = ((-1 / 4 : ℝ) * Real.sqrt 3) * ((-1 / 4 : ℝ) * Real.sqrt 3)
        + (3 / 4) * (3 / 4) + (1 / 2) * (1 / 2) := rfl
    refine e.trans ?_; linear_combination (1 / 16 : ℝ) * h3
  · have e : dot (tv 2) (tv 2) = ((-1 / 4 : ℝ) * Real.sqrt 3) * ((-1 / 4 : ℝ) * Real.sqrt 3)
        + (-3 / 4) * (-3 / 4) + (1 / 2) * (1 / 2) := rfl
    refine e.trans ?_; linear_combination (1 / 16 : ℝ) * h3

/-- Rounded target `A/D` as rationals. -/
def Qv (A : AtomCore.ZV) (D : Int) : Fin 3 → ℚ := fun i => (A i : ℚ) / D

lemma scl_eq (A : AtomCore.ZV) (D : Int) (i : Fin 3) : scl A D i = ((Qv A D i : ℚ) : ℝ) := by
  simp [scl, Qv]

/-- Number of halvings in the interval trig (|angle| ≤ 4 needs ≥ 2; 24 gives ~2^-50 width). -/
def KT : ℕ := 24

/-- The decidable per-atom rounding check. -/
def cellOK (X : Fin 3 → Fin 3 → I) (β₀ d₀ σ₀ ρ : ℚ) (A B : Fin 3 → AtomCore.ZV) (D : Int) : Bool :=
  decide (|β₀| ≤ 2 ^ KT) && decide (|d₀| ≤ 2 ^ KT) && decide (|σ₀| ≤ 2 ^ KT) &&
  (List.finRange 3).all fun k =>
    roundOK (rotZI (csK KT β₀).2 (csK KT β₀).1 (X k)) (Qv (A k) D) ρ &&
    roundOK (rotYI (csK KT d₀).2 (csK KT d₀).1 (rotZI (csK KT σ₀).2 (csK KT σ₀).1 (X k))) (Qv (B k) D) ρ

lemma round_to_scl {v : Vec3} {V : Fin 3 → I} {A : AtomCore.ZV} {D : Int} {ρ : ℚ}
    (hv : ∀ i, mem (v i) (V i)) (h : roundOK V (Qv A D) ρ = true) :
    dot (fun i => v i - scl A D i) (fun i => v i - scl A D i) ≤ (ρ : ℝ) ^ 2 := by
  have e : (fun i => v i - scl A D i) = (fun i => v i - ((Qv A D i : ℚ) : ℝ)) := by
    funext i; rw [scl_eq]
  rw [e]; exact roundOK_sound hv h

/-- **Atom certificate for a rational cell.** -/
theorem cell_of_check (T₀ : SphericalTriangle) (X : Fin 3 → Fin 3 → I)
    (hX : ∀ k i, mem (T₀.v k i) (X k i)) {A B : Fin 3 → AtomCore.ZV} {P : AtomCore.ZV}
    {D Dp E : Int} {β₀ d₀ σ₀ ρ : ℚ} {β d σ hd w S : ℝ}
    (hS : 0 ≤ S) (hT : ∀ k, (T₀.v k) 0 ^ 2 + (T₀.v k) 1 ^ 2 ≤ S ^ 2)
    (hhd : 0 ≤ hd) (hw : 0 ≤ w) (hρ : 0 ≤ ρ)
    (hbb : |β - β₀| ≤ w) (hdd : |d - d₀| ≤ hd) (hss : |σ - σ₀| ≤ w)
    (hbud : hd + S * w + ρ ≤ (E : ℝ) / D)
    (hc : cellOK X β₀ d₀ σ₀ ρ A B D = true)
    (h : AtomCore.atomCheckZ A B P D Dp E = true) :
    ¬ DisjointInteriors ((rotZ β).tri T₀) ((rotY d).tri ((rotZ σ).tri T₀)) := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies, forall_const] at hc
  obtain ⟨⟨⟨hb4, hd4⟩, hs4⟩, hk⟩ := hc
  obtain ⟨sb, cb⟩ := csK_mem KT β₀ hb4
  obtain ⟨sd, cd⟩ := csK_mem KT d₀ hd4
  obtain ⟨ss, cs⟩ := csK_mem KT σ₀ hs4
  refine cell_not_disjoint T₀ (β₀ := β₀) (d₀ := d₀) (σ₀ := σ₀) (ρ := ρ) hS hT hhd hw
    (by exact_mod_cast hρ) hbb hdd hss ?_ ?_ hbud h
  · intro k
    exact round_to_scl (mem_rotZ cb sb (hX k)) (hk k).1
  · intro k
    exact round_to_scl (mem_rotY cd sd (mem_rotZ cs ss (hX k))) (hk k).2

end SphereTriangles.AtomGlue
