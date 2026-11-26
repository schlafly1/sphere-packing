/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Computable growth check (`gchk`) and its soundness (`gchk_sound`): at an exact KKT point `zb`
  (in the region `RG`, multipliers in the Krawczyk box) every `P` in the region satisfying the
  branch constraints has `P 0 - zb 0 ≥ μ' Σ_{c<55} (P c - zb c)²` with `μ' = μ'z / S > 0`.
  Positive definiteness of the interval quadratic form `Qr` (`Growth.lean`) is certified by a
  rational `L diag(d) Lᵀ` (`L` rows at scale `10²⁰`, `d` at scale `10²⁰`) with a row/column-sum bound
  on the residual.
-/
module

public import N19Opt.Kz.KChk
public meta import N19Opt.Kz.KChk
public import N19Opt.Kz.Growth
public meta import N19Opt.Kz.Growth

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Kz

open Iv Finset

def Dz : ℤ := 10 ^ 90

def dvD (a : I) : I := ⟨a.lo / Dz, -((-a.hi) / Dz)⟩

def unitAt (g : ℕ) (x : I) : List I := List.replicate g zI ++ [x]

def isum : ℕ → (ℕ → I) → I
  | 0, _ => zI
  | k + 1, f => add (isum k f) (f k)

def isumZ : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | k + 1, f => isumZ k f + f k

def dot3 : List ℤ → List ℤ → List ℤ → ℤ
  | x :: a, y :: b, z :: c => x * y * z + dot3 a b c
  | _, _, _ => 0

/-- Interval for `ℓₙ = Σₜ grₜ · (loc P t - loc zb t)`. -/
def ellI (RG : List I) (q : Cn) (J : Jt) : I :=
  isum 7 fun t => mul (gV J.s t) (sub (gV (regB RG q) t) (gV (regB RG q) t))

/-- Interval for `σ'ₙ = zb (55 + n) + ηₙ ℓₙ / D`. -/
def sgI (RG : List I) (L : List Cn) (JL : List Jt) (Mμ : List ℤ) (rz : ℤ) (ηz : List ℤ) (n : ℕ) : I :=
  add (muI Mμ rz n) (scI (gZ ηz n) (dvD (ellI RG (L.getD n dC) (JL.getD n dJt))))

/-- Interval for `η (grₜ/D)(grₜ'/D) + σ' (U t' t / D)`. -/
def wI (RG : List I) (L : List Cn) (JL : List Jt) (Mμ : List ℤ) (rz : ℤ) (ηz : List ℤ) (n t t' : ℕ) : I :=
  add (scI (gZ ηz n) (mul (dvD (gV (JL.getD n dJt).s t)) (dvD (gV (JL.getD n dJt).s t'))))
    (mul (sgI RG L JL Mμ rz ηz n) (dvD (gM (JL.getD n dJt).u t' t)))

def Qcol (RG : List I) (L : List Cn) (JL : List Jt) (Mμ : List ℤ) (rz : ℤ) (ηz : List ℤ) (d : ℕ) : List I :=
  vsum L.length fun n => vsum 7 fun t =>
    if gli (L.getD n dC) t < 55 then
      vsum 7 fun t' => if gli (L.getD n dC) t' = d then unitAt (gli (L.getD n dC) t) (wI RG L JL Mμ rz ηz n t t')
        else []
    else []

def Lz (Lr : List (List ℤ)) (c k : ℕ) : ℤ := gZ (Lr.getD c []) k

def Mcol (Lr : List (List ℤ)) (dz : List ℤ) (μz : ℤ) (d : ℕ) : List I :=
  rng 55 fun c => let v := dot3 (Lr.getD c []) dz (Lr.getD d []) + (if c = d then μz else 0); ⟨v, v⟩

def Ecol (RG : List I) (L : List Cn) (JL : List Jt) (Mμ : List ℤ) (rz : ℤ) (ηz : List ℤ)
    (Lr : List (List ℤ)) (dz : List ℤ) (μz : ℤ) (d : ℕ) : List I :=
  vadd (Qcol RG L JL Mμ rz ηz d) ((Mcol Lr dz μz d).map neg)

def gchk (RG : List I) (L : List Cn) (JL : List Jt) (Mμ : List ℤ) (rz : ℤ) (ηz : List ℤ)
    (Lr : List (List ℤ)) (dz : List ℤ) (μz μ'z : ℤ) : Bool :=
  let E := fun d => (Ecol RG L JL Mμ rz ηz Lr dz μz d).map mabs
  let rowE := zsum 55 E
  decide (0 < μ'z) && dz.all (fun x => decide (0 ≤ x)) && Lr.all (fun r => decide (r.length ≤ 55)) &&
  (List.range L.length).all (fun n => decide (0 ≤ (sgI RG L JL Mμ rz ηz n).lo)) &&
  (List.range 55).all (fun c => decide (gZ rowE c + isumZ 55 (fun c' => gZ (E c) c') ≤ 2 * (μz - μ'z)))

/-! ### Lemmas -/

lemma mem_dvD {x : ℝ} {a : I} (h : mem x a) : mem (x / Dsc) (dvD a) := by
  obtain ⟨h1, h2⟩ := h
  have hD : (0 : ℝ) < (Dz : ℝ) := by unfold Dz; positivity
  have hDD : (Dz : ℝ) = Dsc := by unfold Dz Dsc; norm_num
  have hDz : (0 : ℤ) < Dz := by unfold Dz; positivity
  constructor
  · show ((a.lo / Dz : ℤ) : ℝ) ≤ x / Dsc * S
    have : ((a.lo / Dz : ℤ) : ℝ) * Dz ≤ a.lo := by exact_mod_cast Int.ediv_mul_le a.lo hDz.ne'
    rw [← hDD, div_mul_eq_mul_div, le_div_iff₀ hD]; linarith
  · show x / Dsc * S ≤ ((-((-a.hi) / Dz) : ℤ) : ℝ)
    have : (((-a.hi) / Dz : ℤ) : ℝ) * Dz ≤ -a.hi := by exact_mod_cast Int.ediv_mul_le (-a.hi) hDz.ne'
    rw [← hDD, div_mul_eq_mul_div, div_le_iff₀ hD]; push_cast; linarith

lemma gV_unitAt (g c : ℕ) (x : I) : gV (unitAt g x) c = if c = g then x else zI := by
  unfold gV unitAt
  rw [List.getD_eq_getElem?_getD]
  rcases lt_trichotomy c g with h | h | h
  · rw [List.getElem?_append_left (by simpa using h)]; simp [h, Nat.ne_of_lt h]
  · subst h; rw [List.getElem?_append_right (by simp)]; simp
  · rw [List.getElem?_append_right (by simp; omega)]
    have : c - g ≠ 0 := by omega
    simp [Nat.ne_of_gt h, List.getElem?_eq_none, this]

lemma mem_isum (f : ℕ → I) (x : ℕ → ℝ) : ∀ k, (∀ t < k, mem (x t) (f t)) → mem (∑ t ∈ range k, x t) (isum k f)
  | 0, _ => by simp [isum, mem_zI]
  | k + 1, h => by
      rw [sum_range_succ]; exact mem_add (mem_isum f x k fun t ht => h t (by omega)) (h k (by omega))

lemma isumZ_eq (f : ℕ → ℤ) : ∀ k, isumZ k f = ∑ t ∈ range k, f t
  | 0 => by simp [isumZ]
  | k + 1 => by rw [sum_range_succ, ← isumZ_eq f k]; rfl

lemma dot3_eq : ∀ (a b c : List ℤ) (n : ℕ), a.length ≤ n →
    dot3 a b c = ∑ k ∈ range n, gZ a k * gZ b k * gZ c k
  | [], b, c, n, _ => by simp [dot3, gZ]
  | x :: a, [], c, n, _ => by
      simp only [dot3]; symm; refine sum_eq_zero fun k _ => ?_; simp [gZ]
  | x :: a, y :: b, [], n, _ => by
      simp only [dot3]; symm; refine sum_eq_zero fun k _ => ?_; simp [gZ]
  | x :: a, y :: b, z :: c, n, h => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
      rw [sum_range_succ']
      simp only [dot3, gZ, List.getD_cons_zero, List.getD_cons_succ]
      rw [dot3_eq a b c m (by simp at h; omega)]
      simp only [gZ]; ring

lemma all_gZ_nonneg {l : List ℤ} (h : l.all (fun x => decide (0 ≤ x)) = true) (k : ℕ) : 0 ≤ gZ l k := by
  unfold gZ
  by_cases hi : k < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [List.all_eq_true] at h; simpa using h _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

lemma all_len {Lr : List (List ℤ)} (h : Lr.all (fun r => decide (r.length ≤ 55)) = true) (c : ℕ) :
    (Lr.getD c []).length ≤ 55 := by
  by_cases hi : c < Lr.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [List.all_eq_true] at h; simpa using h _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; simp

noncomputable section

/-- Positive definiteness from an `L diag(d) Lᵀ` certificate. -/
lemma pd_bound (Q : ℕ → ℕ → ℝ) (Lr : List (List ℤ)) (dz : List ℤ) (μz μ'z : ℤ) (Ez : ℕ → ℕ → ℤ)
    (hL : ∀ c, (Lr.getD c []).length ≤ 55)
    (hE : ∀ c < 55, ∀ d < 55, |Q c d - ((dot3 (Lr.getD c []) dz (Lr.getD d []) + (if c = d then μz else 0) : ℤ) : ℝ) / S| * S ≤ Ez c d)
    (hd : ∀ k, 0 ≤ gZ dz k)
    (hs : ∀ c < 55, ∑ d ∈ range 55, Ez c d + ∑ d ∈ range 55, Ez d c ≤ 2 * (μz - μ'z)) (y : ℕ → ℝ) :
    (μ'z : ℝ) / S * ∑ c ∈ range 55, y c ^ 2 ≤ ∑ c ∈ range 55, ∑ d ∈ range 55, Q c d * y c * y d := by
  have hS := S_pos
  set T : ℕ → ℕ → ℝ := fun c d => ((dot3 (Lr.getD c []) dz (Lr.getD d []) + (if c = d then μz else 0) : ℤ) : ℝ) / S
  -- termwise lower bound
  have h1 : ∀ c ∈ range 55, ∀ d ∈ range 55, T c d * y c * y d - (Ez c d : ℝ) / S * ((y c ^ 2 + y d ^ 2) / 2) ≤
      Q c d * y c * y d := by
    intro c hc d hd'
    have hE' := hE c (mem_range.1 hc) d (mem_range.1 hd')
    have hR : |Q c d - T c d| ≤ (Ez c d : ℝ) / S := by rw [le_div_iff₀ hS]; exact hE'
    have hyy : |y c * y d| ≤ (y c ^ 2 + y d ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y c + y d), sq_nonneg (y c - y d)]
    have := abs_mul (Q c d - T c d) (y c * y d)
    have h3 : |(Q c d - T c d) * (y c * y d)| ≤ (Ez c d : ℝ) / S * ((y c ^ 2 + y d ^ 2) / 2) := by
      rw [this]; exact mul_le_mul hR hyy (abs_nonneg _) (le_trans (abs_nonneg _) hR)
    have h4 := neg_abs_le ((Q c d - T c d) * (y c * y d))
    nlinarith
  have hsum := sum_le_sum fun c hc => sum_le_sum fun d hd' => h1 c hc d hd'
  simp only [sum_sub_distrib] at hsum
  -- the L D Lᵀ part is nonnegative and the diagonal gives μ
  have hT : ∑ c ∈ range 55, ∑ d ∈ range 55, T c d * y c * y d =
      ∑ k ∈ range 55, (gZ dz k : ℝ) / S * (∑ c ∈ range 55, (Lz Lr c k : ℝ) * y c) ^ 2 +
        (μz : ℝ) / S * ∑ c ∈ range 55, y c ^ 2 := by
    have e : ∀ c d, T c d = (∑ k ∈ range 55, (Lz Lr c k : ℝ) * gZ dz k * Lz Lr d k) / S +
        (if c = d then (μz : ℝ) else 0) / S := by
      intro c d; simp only [T]; rw [dot3_eq _ _ _ 55 (hL c)]; push_cast
      rw [add_div]; congr 1; (try (split_ifs <;> simp))
    simp only [e, add_mul, sum_add_distrib]
    congr 1
    · have hk : ∀ k, (gZ dz k : ℝ) / S * (∑ c ∈ range 55, (Lz Lr c k : ℝ) * y c) ^ 2 =
          ∑ c ∈ range 55, ∑ d ∈ range 55, (Lz Lr c k : ℝ) * gZ dz k * Lz Lr d k / S * y c * y d := by
        intro k; rw [sq, sum_mul_sum, mul_sum]; refine sum_congr rfl fun c _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun d _ => ?_; ring
      simp only [hk]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_div, sum_mul, sum_mul]
    · rw [mul_sum]; refine sum_congr rfl fun c hc => ?_
      rw [sum_eq_single c]
      · simp; ring
      · intro d _ hdc; simp [Ne.symm hdc]
      · intro h; exact absurd hc h
  have hpos : 0 ≤ ∑ k ∈ range 55, (gZ dz k : ℝ) / S * (∑ c ∈ range 55, (Lz Lr c k : ℝ) * y c) ^ 2 :=
    sum_nonneg fun k _ => mul_nonneg (div_nonneg (by exact_mod_cast hd k) hS.le) (sq_nonneg _)
  have hEs : ∑ c ∈ range 55, ∑ d ∈ range 55, (Ez c d : ℝ) / S * ((y c ^ 2 + y d ^ 2) / 2) ≤
      ((μz : ℝ) - μ'z) / S * ∑ c ∈ range 55, y c ^ 2 := by
    have e : ∑ c ∈ range 55, ∑ d ∈ range 55, (Ez c d : ℝ) / S * ((y c ^ 2 + y d ^ 2) / 2) =
        ∑ c ∈ range 55, y c ^ 2 / (2 * S) * (∑ d ∈ range 55, (Ez c d : ℝ) + ∑ d ∈ range 55, (Ez d c : ℝ)) := by
      have e1 : ∀ c d, (Ez c d : ℝ) / S * ((y c ^ 2 + y d ^ 2) / 2) =
          y c ^ 2 / (2 * S) * Ez c d + y d ^ 2 / (2 * S) * Ez c d := by intro c d; field_simp; (try ring)
      simp only [e1, sum_add_distrib, mul_add]
      congr 1
      · refine sum_congr rfl fun c _ => ?_; rw [mul_sum]
      · rw [sum_comm]; refine sum_congr rfl fun c _ => ?_; rw [mul_sum]
    rw [e, mul_sum]
    refine sum_le_sum fun c hc => ?_
    have := hs c (mem_range.1 hc)
    have h' : (∑ d ∈ range 55, (Ez c d : ℝ) + ∑ d ∈ range 55, (Ez d c : ℝ)) ≤ 2 * ((μz : ℝ) - μ'z) := by
      exact_mod_cast this
    have hy : 0 ≤ y c ^ 2 / (2 * S) := div_nonneg (sq_nonneg _) (by positivity)
    calc y c ^ 2 / (2 * S) * (∑ d ∈ range 55, (Ez c d : ℝ) + ∑ d ∈ range 55, (Ez d c : ℝ))
        ≤ y c ^ 2 / (2 * S) * (2 * ((μz : ℝ) - μ'z)) := mul_le_mul_of_nonneg_left h' hy
      _ = ((μz : ℝ) - μ'z) / S * y c ^ 2 := by field_simp
  have hfin : (μ'z : ℝ) / S * ∑ c ∈ range 55, y c ^ 2 =
      (μz : ℝ) / S * ∑ c ∈ range 55, y c ^ 2 - ((μz : ℝ) - μ'z) / S * ∑ c ∈ range 55, y c ^ 2 := by ring
  rw [hT] at hsum
  linarith

end

noncomputable section

theorem gchk_sound (RG : List I) (L : List Cn) (JL : List Jt) (Mμ : List ℤ) (rz : ℤ) (ηz : List ℤ)
    (Lr : List (List ℤ)) (dz : List ℤ) (μz μ'z : ℤ)
    (hwf : ∀ n < L.length, wf 7 (L.getD n dC).e)
    (hJL : ∀ n < L.length, JtOk 7 (regB RG (L.getD n dC)) (L.getD n dC).e (JL.getD n dJt))
    (hg : gchk RG L JL Mμ rz ηz Lr dz μz μ'z = true)
    (zb : ℕ → ℝ) (hz : ∀ i < 55 + L.length, Fk L zb i = 0)
    (hzR : ∀ c < 55, mem (zb c) (gV RG c)) (hzμ : ∀ n < L.length, mem (zb (55 + n)) (muI Mμ rz n))
    (P : ℕ → ℝ) (hPR : ∀ c < 55, mem (P c) (gV RG c))
    (hfeas : ∀ n < L.length, ev (L.getD n dC).e (loc (L.getD n dC) P) ≤ 0) :
    (μ'z : ℝ) / S * ∑ c ∈ range 55, (P c - zb c) ^ 2 ≤ P 0 - zb 0 := by
  simp only [gchk, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hg
  have hS := S_pos
  have hD : (0 : ℝ) < Dsc := by unfold Dsc; positivity
  have inB : ∀ (x : ℕ → ℝ), (∀ c < 55, mem (x c) (gV RG c)) → ∀ q : Cn, inBox 7 (regB RG q) (loc q x) := by
    intro x hx q t ht
    unfold regB loc; rw [gV_rng 7 _ ht]
    split_ifs with hgl
    · exact hx _ hgl
    · exact mem_zI
  set η : ℕ → ℝ := fun n => (gZ ηz n : ℝ)
  -- ℓ and σ
  have hell : ∀ n < L.length, mem (ell (L.getD n dC) P zb) (ellI RG (L.getD n dC) (JL.getD n dJt)) := by
    intro n hn
    unfold ell ellI dl
    refine mem_isum _ _ 7 fun t ht => mem_mul ((hJL n hn).2.1 _ _ (inB zb hzR _) (inB zb hzR _) t ht)
      (mem_sub (inB P hPR _ t ht) (inB zb hzR _ t ht))
  have hsg : ∀ n < L.length, mem (zb (55 + n) + η n * (ell (L.getD n dC) P zb / Dsc))
      (sgI RG L JL Mμ rz ηz n) := fun n hn =>
    mem_add (hzμ n hn) (mem_scI _ (mem_dvD (hell n hn)))
  have hσ : ∀ n < L.length, 0 ≤ zb (55 + n) / Dsc + η n / Dsc ^ 2 * ell (L.getD n dC) P zb := by
    intro n hn
    have hlo := of_decide_eq_true ((List.all_eq_true.1 h4) n (List.mem_range.2 hn))
    have hm := (hsg n hn).1
    have h0 : (0 : ℝ) ≤ zb (55 + n) + η n * (ell (L.getD n dC) P zb / Dsc) := by
      have : (0 : ℝ) ≤ ((sgI RG L JL Mμ rz ηz n).lo : ℝ) := by exact_mod_cast hlo
      nlinarith
    have e : zb (55 + n) / Dsc + η n / Dsc ^ 2 * ell (L.getD n dC) P zb =
        (zb (55 + n) + η n * (ell (L.getD n dC) P zb / Dsc)) / Dsc := by field_simp
    rw [e]; exact div_nonneg h0 hD.le
  have hgrow := growth_ineq L hwf zb P hz η hfeas hσ
  rw [quad_eq] at hgrow
  -- Qr enclosure
  have hQ : ∀ c < 55, ∀ d, mem (Qr L zb P η c d) (gV (Qcol RG L JL Mμ rz ηz d) c) := by
    intro c hc d
    unfold Qr Qcol
    refine mem_vsum c _ _ _ fun n hn => mem_vsum c _ _ 7 fun t ht => ?_
    by_cases hgl : gli (L.getD n dC) t < 55
    · rw [if_pos hgl]
      refine mem_vsum c _ _ 7 fun t' ht' => ?_
      have e : ∀ X : ℝ, ind (gli (L.getD n dC) t) c * ind (gli (L.getD n dC) t') d * X =
          ind (gli (L.getD n dC) t') d * (ind (gli (L.getD n dC) t) c * X) := fun X => by ring
      rw [e]
      refine mem_ite_ind fun _ => ?_
      rw [gV_unitAt]
      unfold ind
      by_cases hcg : gli (L.getD n dC) t = c
      · rw [if_pos hcg, if_pos hcg.symm, one_mul]
        obtain ⟨_, j2, j3⟩ := hJL n hn
        have hw : η n / Dsc ^ 2 * gr (L.getD n dC).e (loc (L.getD n dC) zb) t *
              gr (L.getD n dC).e (loc (L.getD n dC) zb) t' +
            (zb (55 + n) / Dsc + η n / Dsc ^ 2 * ell (L.getD n dC) P zb) *
              U (L.getD n dC).e (loc (L.getD n dC) P) (loc (L.getD n dC) zb) (loc (L.getD n dC) zb) t' t =
            η n * (gr (L.getD n dC).e (loc (L.getD n dC) zb) t / Dsc *
              (gr (L.getD n dC).e (loc (L.getD n dC) zb) t' / Dsc)) +
            (zb (55 + n) + η n * (ell (L.getD n dC) P zb / Dsc)) *
              (U (L.getD n dC).e (loc (L.getD n dC) P) (loc (L.getD n dC) zb) (loc (L.getD n dC) zb) t' t / Dsc) := by
          field_simp
        rw [hw]
        unfold wI
        exact mem_add (mem_scI _ (mem_mul (mem_dvD (j2 _ _ (inB zb hzR _) (inB zb hzR _) t ht))
            (mem_dvD (j2 _ _ (inB zb hzR _) (inB zb hzR _) t' ht'))))
          (mem_mul (hsg n hn) (mem_dvD (j3 _ _ _ (inB P hPR _) (inB zb hzR _) (inB zb hzR _) t' ht' t ht)))
      · rw [if_neg hcg, if_neg (Ne.symm hcg), zero_mul]; exact mem_zI
    · rw [if_neg hgl, gV_nil]
      have : ∀ t' ∈ range 7, ind (gli (L.getD n dC) t) c * ind (gli (L.getD n dC) t') d *
          (η n / Dsc ^ 2 * gr (L.getD n dC).e (loc (L.getD n dC) zb) t *
              gr (L.getD n dC).e (loc (L.getD n dC) zb) t' +
            (zb (55 + n) / Dsc + η n / Dsc ^ 2 * ell (L.getD n dC) P zb) *
              U (L.getD n dC).e (loc (L.getD n dC) P) (loc (L.getD n dC) zb) (loc (L.getD n dC) zb) t' t) = 0 := by
        intro t' _
        have : gli (L.getD n dC) t ≠ c := fun e => hgl (e ▸ hc)
        simp only [ind, if_neg this, zero_mul]
      rw [sum_congr rfl this, sum_const_zero]; exact mem_zI
  set Ez : ℕ → ℕ → ℤ := fun c d => mabs (gV (Ecol RG L JL Mμ rz ηz Lr dz μz d) c)
  have hE : ∀ c < 55, ∀ d < 55, |Qr L zb P η c d -
      ((dot3 (Lr.getD c []) dz (Lr.getD d []) + (if c = d then μz else 0) : ℤ) : ℝ) / S| * S ≤ Ez c d := by
    intro c hc d hd
    refine abs_le_mabs ?_
    unfold Ecol Mcol
    rw [gV_vadd, gV_map_neg, gV_rng 55 _ hc, sub_eq_add_neg]
    exact mem_add (hQ c hc d) (mem_neg (mem_point _))
  have hs : ∀ c < 55, ∑ d ∈ range 55, Ez c d + ∑ d ∈ range 55, Ez d c ≤ 2 * (μz - μ'z) := by
    intro c hc
    have := of_decide_eq_true ((List.all_eq_true.1 h5) c (List.mem_range.2 hc))
    rw [gZ_zsum, isumZ_eq] at this
    simp only [gZ_map_mabs] at this
    exact this
  have hpd := pd_bound (Qr L zb P η) Lr dz μz μ'z Ez (all_len h3) hE (all_gZ_nonneg h2) hs
    (fun c => P c - zb c)
  have : ∑ c ∈ range 55, ∑ d ∈ range 55, Qr L zb P η c d * (P c - zb c) * (P d - zb d) ≤ P 0 - zb 0 := hgrow
  linarith

end

end Kz
end N19Opt
end SphereTriangles
