/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.FrameP
import N5Pilot.AC.ShiftD
/-! Item 1, layer 5'': the VX problem in half-angle coordinates `t = tan(x/2)`, stated with the exact polynomial
vectors (`vS, nS` for S, `vE m, nE m` for E_m, constants `vN, nN` for N), and the exclusion-witness lemmas:
a witness is a vertex plus three edge normals whose Taylor models (checked by `boxTMD`) give `ubPair < 0`. -/
namespace N5Pilot
namespace AC

open Finset

noncomputable def evalV (D : Fin 3 → Dense) (t : Fin 3 → ℝ) : Fin 3 → ℝ := fun c => evalD (D c) t
noncomputable def dot3 (a b : Fin 3 → ℝ) : ℝ := ∑ c, a c * b c

/-- polynomial data of the star N, S - E_0, E_1, E_2. -/
structure VData where
  vS : Fin 3 → Fin 3 → Dense
  nS : Fin 3 → Fin 3 → Dense
  vE : Fin 3 → Fin 3 → Fin 3 → Dense
  nE : Fin 3 → Fin 3 → Fin 3 → Dense
  vN : Fin 3 → Fin 3 → Dense
  nN : Fin 3 → Fin 3 → Dense

/-- VX for (A, B): no vertex of A strictly inside B (some edge function of B is ≥ 0) and vice versa. -/
def VX (vA nA vB nB : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ p, ∃ e, 0 ≤ dot3 (nB e) (vA p)) ∧ (∀ q, ∃ e, 0 ≤ dot3 (nA e) (vB q))

def JJ : ℕ := 40
/-- grid of an axis with half-width `num / 2^k0`: endpoints `j * num / 2^(JJ + k0)`. -/
noncomputable def grid (h : Fin 3 → ℕ × ℕ) : Fin 3 → ℝ := fun d => ((h d).1 : ℝ) / 2 ^ (JJ + (h d).2)
def axOf (h : Fin 3 → ℕ × ℕ) (b : Box) : Fin 3 → Ax :=
  fun d => (JJ + 1 + (h d).2, (b.lo d + b.hi d) * (h d).1, (b.hi d - b.lo d) * (h d).1)

noncomputable def VData.prob (V : VData) (hS : Fin 3 → ℕ × ℕ) (hE : Fin 3 → Fin 3 → ℕ × ℕ) : ProblemP where
  gS := grid hS
  gE := fun m => grid (hE m)
  CSE := fun m tS tE => VX (fun p => evalV (V.vS p) tS) (fun e => evalV (V.nS e) tS)
                          (fun q => evalV (V.vE m q) tE) (fun e => evalV (V.nE m e) tE)
  CU := fun m tE => VX (fun p => evalV (V.vN p) 0) (fun e => evalV (V.nN e) 0)
                       (fun q => evalV (V.vE m q) tE) (fun e => evalV (V.nE m e) tE)

lemma prob_sound (V : VData) (hS : Fin 3 → ℕ × ℕ) (hE : Fin 3 → Fin 3 → ℕ × ℕ) : (V.prob hS hE).Sound :=
  ⟨fun d => by simp only [VData.prob, grid]; positivity, fun m d => by simp only [VData.prob, grid]; positivity⟩

/-- every point of a box is `tOf (axOf h b) u` for some `u` in the unit cube. -/
lemma param (h : Fin 3 → ℕ × ℕ) (hpos : ∀ d, 0 < (h d).1) (b : Box) (t : Fin 3 → ℝ) (ht : InBox (grid h) b t) :
    ∃ u : Fin 3 → ℝ, (∀ d, |u d| ≤ 1) ∧ tOf (axOf h b) u = t := by
  have key : ∀ d, ∃ x : ℝ, |x| ≤ 1 ∧ tAx (axOf h b d) x = t d := by
    intro d
    obtain ⟨h1, h2⟩ := ht d
    have hg : (0 : ℝ) < ((h d).1 : ℝ) := by exact_mod_cast hpos d
    have hp : (0 : ℝ) < 2 ^ (JJ + (h d).2) := by positivity
    simp only [grid] at h1 h2
    set g : ℝ := ((h d).1 : ℝ) / 2 ^ (JJ + (h d).2) with hgdef
    have gpos : 0 < g := div_pos hg hp
    have hlh : (b.lo d : ℝ) ≤ b.hi d := le_of_mul_le_mul_right (h1.trans h2) gpos
    have tA : ∀ x, tAx (axOf h b d) x = g * (((b.lo d : ℝ) + b.hi d) + ((b.hi d : ℝ) - b.lo d) * x) / 2 := by
      intro x; simp only [tAx, axOf, hgdef]; push_cast; rw [pow_add, pow_add, pow_one]; field_simp; ring
    rcases eq_or_lt_of_le hlh with e | lt
    · refine ⟨0, by simp, ?_⟩; rw [tA]; rw [← e] at h2 ⊢; nlinarith
    · refine ⟨(2 * t d / g - b.lo d - b.hi d) / (b.hi d - b.lo d), ?_, ?_⟩
      · have hd : (0 : ℝ) < b.hi d - b.lo d := by linarith
        rw [abs_le, le_div_iff₀ hd, div_le_iff₀ hd]
        have a1 : (b.lo d : ℝ) ≤ t d / g := (le_div_iff₀ gpos).mpr h1
        have a2 : t d / g ≤ b.hi d := (div_le_iff₀ gpos).mpr h2
        rw [mul_div_assoc]; constructor <;> nlinarith
      · rw [tA]; field_simp; ring
  choose u hu1 hu2 using key
  exact ⟨u, hu1, funext hu2⟩

/-- one exclusion witness `S vertex p strictly inside E_m` on boxes `b` (S) and `c` (E_m). -/
theorem exS_vtx (V : VData) (hS : Fin 3 → ℕ × ℕ) (hE : Fin 3 → Fin 3 → ℕ × ℕ)
    (hSp : ∀ d, 0 < (hS d).1) (hEp : ∀ m d, 0 < (hE m d).1) (m : Fin 3) (b c : Box) (p : Fin 3)
    (scV scN : ℤ) (hscV : 0 < scV) (hscN : 0 < scN) (TV : TM) (TN : Fin 3 → TM)
    (hV : boxTMD scV (axOf hS b) TV (V.vS p) = true)
    (hN : ∀ e, boxTMD scN (axOf (hE m) c) (TN e) (V.nE m e) = true)
    (hub : ∀ e, ubPair (TN e) TV < 0) : (V.prob hS hE).ExSE m b c := by
  intro tS tE hb hc hC
  obtain ⟨uS, huS, rfl⟩ := param hS hSp b tS hb
  obtain ⟨uE, huE, rfl⟩ := param (hE m) (hEp m) c tE hc
  obtain ⟨e, he⟩ := hC.1 p
  have := ubPair_sound _ _ _ _ (boxTMD_sound _ _ _ _ (hN e)) (boxTMD_sound _ _ _ _ hV) uE uS huE huS
  have hlt : ((ubPair (TN e) TV : ℤ) : ℝ) < 0 := by exact_mod_cast hub e
  have : (scN : ℝ) * scV * dot3 (evalV (V.nE m e) (tOf (axOf (hE m) c) uE)) (evalV (V.vS p) (tOf (axOf hS b) uS)) < 0 := by
    refine lt_of_le_of_lt (le_of_eq ?_) (this.trans_lt hlt)
    simp only [dot3, evalV, mul_sum]; refine sum_congr rfl fun i _ => by ring
  have h1 : (0 : ℝ) < scN * scV := by exact_mod_cast mul_pos hscN hscV
  nlinarith [mul_nonneg h1.le he]

/-- one exclusion witness `E_m vertex q strictly inside S`. -/
theorem exE_vtx (V : VData) (hS : Fin 3 → ℕ × ℕ) (hE : Fin 3 → Fin 3 → ℕ × ℕ)
    (hSp : ∀ d, 0 < (hS d).1) (hEp : ∀ m d, 0 < (hE m d).1) (m : Fin 3) (b c : Box) (q : Fin 3)
    (scV scN : ℤ) (hscV : 0 < scV) (hscN : 0 < scN) (TV : TM) (TN : Fin 3 → TM)
    (hV : boxTMD scV (axOf (hE m) c) TV (V.vE m q) = true)
    (hN : ∀ e, boxTMD scN (axOf hS b) (TN e) (V.nS e) = true)
    (hub : ∀ e, ubPair (TN e) TV < 0) : (V.prob hS hE).ExSE m b c := by
  intro tS tE hb hc hC
  obtain ⟨uS, huS, rfl⟩ := param hS hSp b tS hb
  obtain ⟨uE, huE, rfl⟩ := param (hE m) (hEp m) c tE hc
  obtain ⟨e, he⟩ := hC.2 q
  have := ubPair_sound _ _ _ _ (boxTMD_sound _ _ _ _ (hN e)) (boxTMD_sound _ _ _ _ hV) uS uE huS huE
  have hlt : ((ubPair (TN e) TV : ℤ) : ℝ) < 0 := by exact_mod_cast hub e
  have : (scN : ℝ) * scV * dot3 (evalV (V.nS e) (tOf (axOf hS b) uS)) (evalV (V.vE m q) (tOf (axOf (hE m) c) uE)) < 0 := by
    refine lt_of_le_of_lt (le_of_eq ?_) (this.trans_lt hlt)
    simp only [dot3, evalV, mul_sum]; refine sum_congr rfl fun i _ => by ring
  have h1 : (0 : ℝ) < scN * scV := by exact_mod_cast mul_pos hscN hscV
  nlinarith [mul_nonneg h1.le he]

def ax0 : Fin 3 → Ax := fun _ => (0, 0, 0)
lemma tOf_ax0 (u : Fin 3 → ℝ) : tOf ax0 u = 0 := by funext d; simp [tOf, ax0, tAx]

/-- unary witness: N vertex p strictly inside E_m (constant N model on the dummy axes `ax0`). -/
theorem exU_N (V : VData) (hS : Fin 3 → ℕ × ℕ) (hE : Fin 3 → Fin 3 → ℕ × ℕ) (hEp : ∀ m d, 0 < (hE m d).1)
    (m : Fin 3) (c : Box) (p : Fin 3) (scV scN : ℤ) (hscV : 0 < scV) (hscN : 0 < scN) (TV : TM) (TN : Fin 3 → TM)
    (hV : boxTMD scV ax0 TV (V.vN p) = true)
    (hN : ∀ e, boxTMD scN (axOf (hE m) c) (TN e) (V.nE m e) = true)
    (hub : ∀ e, ubPair (TN e) TV < 0) : (V.prob hS hE).ExU m c := by
  intro tE hc hC
  obtain ⟨uE, huE, rfl⟩ := param (hE m) (hEp m) c tE hc
  obtain ⟨e, he⟩ := hC.1 p
  have h0 : ∀ l, |(0 : Fin 3 → ℝ) l| ≤ 1 := fun l => by simp
  have := ubPair_sound _ _ _ _ (boxTMD_sound _ _ _ _ (hN e)) (boxTMD_sound _ _ _ _ hV) uE 0 huE h0
  rw [tOf_ax0] at this
  have hlt : ((ubPair (TN e) TV : ℤ) : ℝ) < 0 := by exact_mod_cast hub e
  have : (scN : ℝ) * scV * dot3 (evalV (V.nE m e) (tOf (axOf (hE m) c) uE)) (evalV (V.vN p) 0) < 0 := by
    refine lt_of_le_of_lt (le_of_eq ?_) (this.trans_lt hlt)
    simp only [dot3, evalV, mul_sum]; refine sum_congr rfl fun i _ => by ring
  have h1 : (0 : ℝ) < scN * scV := by exact_mod_cast mul_pos hscN hscV
  nlinarith [mul_nonneg h1.le he]

/-- unary witness: E_m vertex q strictly inside N. -/
theorem exU_E (V : VData) (hS : Fin 3 → ℕ × ℕ) (hE : Fin 3 → Fin 3 → ℕ × ℕ) (hEp : ∀ m d, 0 < (hE m d).1)
    (m : Fin 3) (c : Box) (q : Fin 3) (scV scN : ℤ) (hscV : 0 < scV) (hscN : 0 < scN) (TV : TM) (TN : Fin 3 → TM)
    (hV : boxTMD scV (axOf (hE m) c) TV (V.vE m q) = true)
    (hN : ∀ e, boxTMD scN ax0 (TN e) (V.nN e) = true)
    (hub : ∀ e, ubPair (TN e) TV < 0) : (V.prob hS hE).ExU m c := by
  intro tE hc hC
  obtain ⟨uE, huE, rfl⟩ := param (hE m) (hEp m) c tE hc
  obtain ⟨e, he⟩ := hC.2 q
  have h0 : ∀ l, |(0 : Fin 3 → ℝ) l| ≤ 1 := fun l => by simp
  have := ubPair_sound _ _ _ _ (boxTMD_sound _ _ _ _ (hN e)) (boxTMD_sound _ _ _ _ hV) 0 uE h0 huE
  rw [tOf_ax0] at this
  have hlt : ((ubPair (TN e) TV : ℤ) : ℝ) < 0 := by exact_mod_cast hub e
  have : (scN : ℝ) * scV * dot3 (evalV (V.nN e) 0) (evalV (V.vE m q) (tOf (axOf (hE m) c) uE)) < 0 := by
    refine lt_of_le_of_lt (le_of_eq ?_) (this.trans_lt hlt)
    simp only [dot3, evalV, mul_sum]; refine sum_congr rfl fun i _ => by ring
  have h1 : (0 : ℝ) < scN * scV := by exact_mod_cast mul_pos hscN hscV
  nlinarith [mul_nonneg h1.le he]

end AC
end N5Pilot
