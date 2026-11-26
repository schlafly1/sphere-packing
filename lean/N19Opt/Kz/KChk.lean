/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  A computable Krawczyk check for the KKT map of one branch (`kchk`) and its soundness
  (`kchk_sound`): if `kchk … = true` then the KKT map `Fk L` has a zero in the box
  `|z c - m c| ≤ r` (`m c = MG c / S` for `c < 55`, `m (55 + n) = Mμ n / S`, `r = rz / S`).

  The preconditioner is `C i k = Cz i k / 10¹⁰` with `Cz` stored by columns. The matrix `C · Jk` over
  the box is enclosed column by column (vector operations over the row index), using interval jets
  of each constraint over the region box `RG` (`JL`) and at the point `m` (`JP`).
-/
module

public import N19Opt.Kz.Kkt
public meta import N19Opt.Kz.Kkt
public import N19Opt.Kz.Krawczyk
public meta import N19Opt.Kz.Krawczyk

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Kz

open Iv Finset

/-! ### Interval vectors (lists, zero-padded) -/

def gZ (l : List ℤ) (i : ℕ) : ℤ := l.getD i 0

def scI (c : ℤ) (x : I) : I := if 0 ≤ c then ⟨c * x.lo, c * x.hi⟩ else ⟨c * x.hi, c * x.lo⟩

def vadd : List I → List I → List I
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => add x y :: vadd a b

def vsc (col : List ℤ) (x : I) : List I := col.map (fun c => scI c x)

def vsum : ℕ → (ℕ → List I) → List I
  | 0, _ => []
  | n + 1, f => vadd (vsum n f) (f n)

def zadd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: zadd a b

def zsum : ℕ → (ℕ → List ℤ) → List ℤ
  | 0, _ => []
  | n + 1, f => zadd (zsum n f) (f n)

def mabs (a : I) : ℤ := max |a.lo| |a.hi|

lemma add_zI (y : I) : add zI y = y := by cases y; simp [add, zI]
lemma add_zI' (y : I) : add y zI = y := by cases y; simp [add, zI]

lemma gV_nil (i : ℕ) : gV [] i = zI := by simp [gV]

lemma gV_vadd : ∀ (a b : List I) (i : ℕ), gV (vadd a b) i = add (gV a i) (gV b i)
  | [], b, i => by simp [vadd, gV_nil, add_zI]
  | x :: a, [], i => by simp [vadd, gV_nil, add_zI']
  | x :: a, y :: b, 0 => by simp [vadd, gV]
  | x :: a, y :: b, i + 1 => by
      have := gV_vadd a b i
      simp only [gV] at this ⊢; simpa [vadd] using this

lemma scI_zero (x : I) : scI 0 x = zI := by simp [scI, zI]

lemma gV_vsc (col : List ℤ) (x : I) (i : ℕ) : gV (vsc col x) i = scI (gZ col i) x := by
  unfold gV vsc gZ
  by_cases h : i < col.length
  · simp [List.getD_eq_getElem?_getD, h]
  · have h' : col.length ≤ i := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h', scI_zero]

lemma mem_scI {y : ℝ} {x : I} (c : ℤ) (h : mem y x) : mem ((c : ℝ) * y) (scI c x) := by
  obtain ⟨h1, h2⟩ := h
  unfold scI
  split_ifs with hc
  · have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
    constructor
    · show ((c * x.lo : ℤ) : ℝ) ≤ c * y * S; push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hc'
    · show c * y * S ≤ ((c * x.hi : ℤ) : ℝ); push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hc'
  · have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.1 hc))
    constructor
    · show ((c * x.hi : ℤ) : ℝ) ≤ c * y * S; push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonpos_left h2 hc'
    · show c * y * S ≤ ((c * x.lo : ℤ) : ℝ); push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonpos_left h1 hc'

lemma mem_vsum (i : ℕ) (f : ℕ → List I) (x : ℕ → ℝ) :
    ∀ k, (∀ n < k, mem (x n) (gV (f n) i)) → mem (∑ n ∈ range k, x n) (gV (vsum k f) i)
  | 0, _ => by simp [vsum, gV_nil, mem_zI]
  | k + 1, h => by
      rw [sum_range_succ]; simp only [vsum, gV_vadd]
      exact mem_add (mem_vsum i f x k fun n hn => h n (by omega)) (h k (by omega))

lemma mem_ite_ind {a b : ℕ} {y : ℝ} {v : List I} {i : ℕ} (h : a = b → mem y (gV v i)) :
    mem (ind a b * y) (gV (if a = b then v else []) i) := by
  unfold ind; split_ifs with hab
  · simpa using h hab
  · simpa [gV_nil] using mem_zI

lemma gZ_zadd : ∀ (a b : List ℤ) (i : ℕ), gZ (zadd a b) i = gZ a i + gZ b i
  | [], b, i => by simp [zadd, gZ]
  | x :: a, [], i => by simp [zadd, gZ]
  | x :: a, y :: b, 0 => by simp [zadd, gZ]
  | x :: a, y :: b, i + 1 => by
      have := gZ_zadd a b i
      simp only [gZ] at this ⊢; simpa [zadd] using this

lemma gZ_zsum (i : ℕ) (f : ℕ → List ℤ) : ∀ k, gZ (zsum k f) i = ∑ n ∈ range k, gZ (f n) i
  | 0 => by simp [zsum, gZ]
  | k + 1 => by rw [sum_range_succ, ← gZ_zsum i f k]; simp only [zsum, gZ_zadd]

lemma gZ_map_mabs (l : List I) (i : ℕ) : gZ (l.map mabs) i = mabs (gV l i) := by
  unfold gZ gV
  by_cases h : i < l.length
  · simp [List.getD_eq_getElem?_getD, h]
  · have h' : l.length ≤ i := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h', mabs, zI]

lemma abs_le_mabs {x : ℝ} {a : I} (h : mem x a) : |x| * S ≤ mabs a := by
  obtain ⟨h1, h2⟩ := h
  have hS := S_pos
  unfold mabs; push_cast
  rw [show |x| * (S : ℝ) = |x * S| by rw [abs_mul, abs_of_pos hS]]
  rcases le_total 0 (x * S) with h | h
  · rw [abs_of_nonneg h]; exact le_trans h2 (le_trans (le_abs_self _) (le_max_right _ _))
  · rw [abs_of_nonpos h]
    have : -(a.lo : ℝ) ≤ |(a.lo : ℝ)| := neg_le_abs _
    exact le_trans (by linarith) (le_trans this (le_max_left _ _))

lemma gV_map_neg (l : List I) (i : ℕ) : gV (l.map neg) i = neg (gV l i) := by
  unfold gV
  by_cases h : i < l.length
  · simp [List.getD_eq_getElem?_getD, h]
  · have h' : l.length ≤ i := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h', neg, zI]

lemma all_gZ_le {l : List ℤ} {κ : ℤ} (h0 : 0 ≤ κ) (h : l.all (fun x => decide (x ≤ κ)) = true) (i : ℕ) :
    gZ l i ≤ κ := by
  unfold gZ
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [List.all_eq_true] at h
    simpa using h _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; exact h0

lemma all_gV {l : List I} {p : I → Bool} (hz : p zI = true) (h : l.all p = true) (i : ℕ) :
    p (gV l i) = true := by
  unfold gV
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [List.all_eq_true] at h; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; exact hz

/-! ### The check -/

def CS : ℤ := 10 ^ 10
def SCD : ℤ := CS * 10 ^ 90

def gCol (Cc : List (List ℤ)) (k : ℕ) : List ℤ := Cc.getD k []

def dJt : Jt := ⟨zI, [], []⟩

def regB (RG : List I) (q : Cn) : List I := rng 7 fun t => if gli q t < 55 then gV RG (gli q t) else zI

def ptB (MG : List ℤ) (q : Cn) : List I :=
  rng 7 fun t => if gli q t < 55 then ⟨gZ MG (gli q t), gZ MG (gli q t)⟩ else zI

/-- `Σₜ [gl t < 55] Cz(·, gl t) ⊗ x t`. -/
def gath (Cc : List (List ℤ)) (q : Cn) (x : ℕ → I) : List I :=
  vsum 7 fun t => if gli q t < 55 then vsc (gCol Cc (gli q t)) (x t) else []

def colV (Cc : List (List ℤ)) (L : List Cn) (JL : List Jt) (μI : ℕ → I) (c : ℕ) : List I :=
  vsum L.length fun n =>
    vsum 7 fun t' => if gli (L.getD n dC) t' = c then
      vadd (gath Cc (L.getD n dC) fun t =>
          mul (μI n) (add (gM (JL.getD n dJt).u t t') (gM (JL.getD n dJt).u t t')))
        (vsc (gCol Cc (55 + n)) (gV (JL.getD n dJt).s t'))
      else []

def colM (Cc : List (List ℤ)) (L : List Cn) (JL : List Jt) (n : ℕ) : List I :=
  gath Cc (L.getD n dC) fun t => gV (JL.getD n dJt).s t

def colK (Cc : List (List ℤ)) (L : List Cn) (JL : List Jt) (μI : ℕ → I) (c : ℕ) : List I :=
  if c < 55 then colV Cc L JL μI c else colM Cc L JL (c - 55)

def unitV (c : ℕ) : List I := List.replicate c zI ++ [⟨SCD * S, SCD * S⟩]

def rowS (Cc : List (List ℤ)) (L : List Cn) (JL : List Jt) (μI : ℕ → I) : List ℤ :=
  zsum (55 + L.length) fun c => (vadd (unitV c) ((colK Cc L JL μI c).map neg)).map mabs

def Fv (Cc : List (List ℤ)) (L : List Cn) (JP : List Jt) (Mμ : List ℤ) : List I :=
  vadd (vsc (gCol Cc 0) ⟨10 ^ 90 * S, 10 ^ 90 * S⟩) (vsum L.length fun n =>
    vadd (gath Cc (L.getD n dC) fun t => mul ⟨gZ Mμ n, gZ Mμ n⟩ (gV (JP.getD n dJt).s t))
      (vsc (gCol Cc (55 + n)) (JP.getD n dJt).v))

def muI (Mμ : List ℤ) (rz : ℤ) (n : ℕ) : I := ⟨gZ Mμ n - rz, gZ Mμ n + rz⟩

def kchk (RG : List I) (MG : List ℤ) (L : List Cn) (JL JP : List Jt) (Mμ : List ℤ) (rz κz : ℤ)
    (Cc : List (List ℤ)) : Bool :=
  decide (0 ≤ rz) && decide (0 ≤ κz) && decide (κz < SCD * S) &&
  (List.range 55).all (fun c => decide ((gV RG c).lo ≤ gZ MG c - rz ∧ gZ MG c + rz ≤ (gV RG c).hi)) &&
  (rowS Cc L JL (muI Mμ rz)).all (fun x => decide (x ≤ κz)) &&
  (Fv Cc L JP Mμ).all (fun a => decide (mabs a * S + κz * rz ≤ rz * SCD * S))

/-! ### Soundness -/

noncomputable section

def Cr (Cc : List (List ℤ)) (i k : ℕ) : ℝ := (gZ (gCol Cc k) i : ℝ) / CS

def mvec (MG Mμ : List ℤ) (c : ℕ) : ℝ := if c < 55 then (gZ MG c : ℝ) / S else (gZ Mμ (c - 55) : ℝ) / S

def Gq (Cc : List (List ℤ)) (q : Cn) (i t : ℕ) : ℝ := ∑ k ∈ range 55, (gZ (gCol Cc k) i : ℝ) * ind (gli q t) k

lemma sumG (Cc : List (List ℤ)) (q : Cn) (i : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range 55, (gZ (gCol Cc k) i : ℝ) * ∑ t ∈ range 7, ind (gli q t) k * f t =
      ∑ t ∈ range 7, Gq Cc q i t * f t := by
  unfold Gq; simp only [mul_sum, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun k _ => ?_; ring

lemma mem_gath (Cc : List (List ℤ)) (q : Cn) (x : ℕ → I) (y : ℕ → ℝ) (i : ℕ)
    (h : ∀ t < 7, mem (y t) (x t)) :
    mem (∑ t ∈ range 7, Gq Cc q i t * y t) (gV (gath Cc q x) i) := by
  unfold gath
  refine mem_vsum i _ _ 7 fun t ht => ?_
  unfold Gq ind
  by_cases hg : gli q t < 55
  · simp only [if_pos hg, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq (range 55) (gli q t) (fun k => (gZ (gCol Cc k) i : ℝ)), if_pos (mem_range.2 hg),
      gV_vsc]
    exact mem_scI _ (h t ht)
  · have : ∀ k ∈ range 55, (gZ (gCol Cc k) i : ℝ) * (if gli q t = k then 1 else 0) = 0 := by
      intro k hk; have : gli q t ≠ k := fun e => hg (e ▸ mem_range.1 hk); simp [this]
    rw [sum_congr rfl this, sum_const_zero, zero_mul, if_neg hg, gV_nil]; exact mem_zI

lemma SCD_Cr (Cc : List (List ℤ)) (i k : ℕ) (x : ℝ) :
    (SCD : ℝ) * (Cr Cc i k * (x / Dsc)) = (gZ (gCol Cc k) i : ℝ) * x := by
  unfold SCD Cr CS Dsc; push_cast; field_simp; ring

lemma Tq_eq (q : Cn) (z z' : ℕ → ℝ) (k c : ℕ) :
    Tq q z z' k c = ∑ t ∈ range 7, ind (gli q t) k * ∑ t' ∈ range 7, ind (gli q t') c * Wq q z z' t t' := by
  unfold Tq; refine sum_congr rfl fun t _ => ?_; rw [mul_sum]
  refine sum_congr rfl fun t' _ => ?_; ring

/-- Column `c < 55` of `SCD · C · Jk`. -/
lemma colV_eq (Cc : List (List ℤ)) (L : List Cn) (z z' : ℕ → ℝ) (i c : ℕ) (hc : c < 55) :
    (SCD : ℝ) * ∑ k ∈ range (55 + L.length), Cr Cc i k * Jk L z z' k c =
      ∑ n ∈ range L.length, ∑ t' ∈ range 7, ind (gli (L.getD n dC) t') c *
        (∑ t ∈ range 7, Gq Cc (L.getD n dC) i t * (z (55 + n) * Wq (L.getD n dC) z z' t t') +
          (gZ (gCol Cc (55 + n)) i : ℝ) * sl (L.getD n dC).e (loc (L.getD n dC) z) (loc (L.getD n dC) z') t') := by
  rw [sum_range_add, mul_add, mul_sum, mul_sum]
  have hA : ∀ k ∈ range 55, (SCD : ℝ) * (Cr Cc i k * Jk L z z' k c) =
      ∑ n ∈ range L.length, (gZ (gCol Cc k) i : ℝ) * (z (55 + n) * Tq (L.getD n dC) z z' k c) := by
    intro k hk
    simp only [Jk, if_pos (mem_range.1 hk), if_pos hc]
    rw [← sum_div, SCD_Cr, mul_sum]
  have hB : ∀ n ∈ range L.length, (SCD : ℝ) * (Cr Cc i (55 + n) * Jk L z z' (55 + n) c) =
      (gZ (gCol Cc (55 + n)) i : ℝ) * Sq (L.getD n dC) z z' c := by
    intro n _
    have h1 : ¬ (55 + n < 55) := by omega
    simp only [Jk, if_neg h1, if_pos hc, show 55 + n - 55 = n by omega]
    rw [SCD_Cr]
  rw [sum_congr rfl hA, sum_congr rfl hB, sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  have e1 : ∑ k ∈ range 55, (gZ (gCol Cc k) i : ℝ) * (z (55 + n) * Tq (L.getD n dC) z z' k c) =
      z (55 + n) * ∑ t ∈ range 7, Gq Cc (L.getD n dC) i t *
        ∑ t' ∈ range 7, ind (gli (L.getD n dC) t') c * Wq (L.getD n dC) z z' t t' := by
    rw [← sumG, mul_sum]
    refine sum_congr rfl fun k _ => ?_; rw [Tq_eq]; ring
  rw [e1]
  unfold Sq
  simp only [mul_sum, mul_add, sum_add_distrib]
  congr 1
  · rw [sum_comm]; refine sum_congr rfl fun t' _ => sum_congr rfl fun t _ => ?_; ring
  · refine sum_congr rfl fun t' _ => ?_; ring

/-- Column `55 + n` of `SCD · C · Jk`. -/
lemma colM_eq (Cc : List (List ℤ)) (L : List Cn) (z z' : ℕ → ℝ) (i n : ℕ) :
    (SCD : ℝ) * ∑ k ∈ range (55 + L.length), Cr Cc i k * Jk L z z' k (55 + n) =
      ∑ t ∈ range 7, Gq Cc (L.getD n dC) i t * gr (L.getD n dC).e (loc (L.getD n dC) z') t := by
  rw [sum_range_add, mul_add, mul_sum, mul_sum]
  have h1 : ¬ (55 + n < 55) := by omega
  have hA : ∀ k ∈ range 55, (SCD : ℝ) * (Cr Cc i k * Jk L z z' k (55 + n)) =
      (gZ (gCol Cc k) i : ℝ) * gG (L.getD n dC) z' k := by
    intro k hk
    simp only [Jk, if_pos (mem_range.1 hk), if_neg h1, show 55 + n - 55 = n by omega]
    rw [SCD_Cr]
  have hB : ∀ m ∈ range L.length, (SCD : ℝ) * (Cr Cc i (55 + m) * Jk L z z' (55 + m) (55 + n)) = 0 := by
    intro m _
    simp only [Jk, show ¬ (55 + m < 55) by omega, if_false, if_neg h1, mul_zero]
  rw [sum_congr rfl hA, sum_congr rfl hB, sum_const_zero, add_zero]
  unfold gG; exact sumG Cc _ i _

/-- `SCD · C · F(m)`. -/
lemma Fv_eq (Cc : List (List ℤ)) (L : List Cn) (m : ℕ → ℝ) (i : ℕ) :
    (SCD : ℝ) * ∑ k ∈ range (55 + L.length), Cr Cc i k * Fk L m k =
      (gZ (gCol Cc 0) i : ℝ) * 10 ^ 90 + ∑ n ∈ range L.length,
        (∑ t ∈ range 7, Gq Cc (L.getD n dC) i t * (m (55 + n) * gr (L.getD n dC).e (loc (L.getD n dC) m) t) +
          (gZ (gCol Cc (55 + n)) i : ℝ) * ev (L.getD n dC).e (loc (L.getD n dC) m)) := by
  rw [sum_range_add, mul_add, mul_sum, mul_sum]
  have hA : ∀ k ∈ range 55, (SCD : ℝ) * (Cr Cc i k * Fk L m k) =
      (gZ (gCol Cc k) i : ℝ) * (ind k 0 * 10 ^ 90) +
        ∑ n ∈ range L.length, (gZ (gCol Cc k) i : ℝ) * (m (55 + n) * gG (L.getD n dC) m k) := by
    intro k hk
    simp only [Fk, if_pos (mem_range.1 hk)]
    have e : ∀ a b : ℝ, a + b / Dsc = (a * 10 ^ 90 + b) / Dsc := by intro a b; unfold Dsc; field_simp
    rw [← sum_div, e, SCD_Cr, mul_add, mul_sum]
  have hB : ∀ n ∈ range L.length, (SCD : ℝ) * (Cr Cc i (55 + n) * Fk L m (55 + n)) =
      (gZ (gCol Cc (55 + n)) i : ℝ) * ev (L.getD n dC).e (loc (L.getD n dC) m) := by
    intro n _
    simp only [Fk, show ¬ (55 + n < 55) by omega, if_false, show 55 + n - 55 = n by omega]
    rw [SCD_Cr]
  rw [sum_congr rfl hA, sum_congr rfl hB, sum_add_distrib, sum_comm, add_assoc, ← sum_add_distrib]
  congr 1
  · unfold ind; simp [sum_ite_eq']
  · refine sum_congr rfl fun n _ => ?_
    congr 1
    unfold gG
    rw [← sumG]; refine sum_congr rfl fun k _ => ?_; rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun t _ => ?_; ring

lemma gV_unitV (c i : ℕ) : gV (unitV c) i = if i = c then ⟨SCD * S, SCD * S⟩ else zI := by
  unfold gV unitV
  rw [List.getD_eq_getElem?_getD]
  rcases lt_trichotomy i c with h | h | h
  · rw [List.getElem?_append_left (by simpa using h)]; simp [h, Nat.ne_of_lt h]
  · subst h; rw [List.getElem?_append_right (by simp)]; simp
  · rw [List.getElem?_append_right (by simp; omega)]
    have : i - c ≠ 0 := by omega
    simp [Nat.ne_of_gt h, List.getElem?_eq_none, this]

lemma mem_point (z : ℤ) : mem ((z : ℝ) / S) ⟨z, z⟩ := by
  constructor <;> (show _ ≤ _; field_simp [S_pos.ne']; rfl)

theorem kchk_sound (RG : List I) (MG : List ℤ) (L : List Cn) (JL JP : List Jt) (Mμ : List ℤ)
    (rz κz : ℤ) (Cc : List (List ℤ))
    (hwf : ∀ n < L.length, wf 7 (L.getD n dC).e)
    (hJL : ∀ n < L.length, JtOk 7 (regB RG (L.getD n dC)) (L.getD n dC).e (JL.getD n dJt))
    (hJP : ∀ n < L.length, JtOk 7 (ptB MG (L.getD n dC)) (L.getD n dC).e (JP.getD n dJt))
    (h : kchk RG MG L JL JP Mμ rz κz Cc = true) :
    ∃ z, boxR (55 + L.length) (mvec MG Mμ) ((rz : ℝ) / S) z ∧ ∀ i < 55 + L.length, Fk L z i = 0 := by
  simp only [kchk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hrz : 0 ≤ rz := of_decide_eq_true h1
  have hκz : 0 ≤ κz := of_decide_eq_true h2
  have hκ1z : κz < SCD * S := of_decide_eq_true h3
  have hreg : ∀ c < 55, (gV RG c).lo ≤ gZ MG c - rz ∧ gZ MG c + rz ≤ (gV RG c).hi := by
    intro c hc; rw [List.all_eq_true] at h4; exact of_decide_eq_true (h4 c (List.mem_range.2 hc))
  have hS := S_pos
  have hSCD : (0 : ℝ) < SCD := by unfold SCD CS; positivity
  set N := 55 + L.length with hN
  set m := mvec MG Mμ with hm
  set r : ℝ := (rz : ℝ) / S with hr
  set κ : ℝ := (κz : ℝ) / (SCD * S) with hκ
  have hr0 : 0 ≤ r := div_nonneg (by exact_mod_cast hrz) hS.le
  have hκ0 : 0 ≤ κ := div_nonneg (by exact_mod_cast hκz) (by positivity)
  have hκ1 : κ < 1 := by
    rw [hκ, div_lt_one (by positivity)]; exact_mod_cast hκ1z
  -- membership facts from the box
  have hzS : ∀ z, boxR N m r z → ∀ c < N, (m c * S - rz ≤ z c * S ∧ z c * S ≤ m c * S + rz) := by
    intro z hz c hc
    have := abs_le.1 (hz c hc)
    have e : r * S = rz := by rw [hr]; field_simp
    constructor <;> nlinarith
  have hinR : ∀ z, boxR N m r z → ∀ n < L.length, inBox 7 (regB RG (L.getD n dC)) (loc (L.getD n dC) z) := by
    intro z hz n _ t ht
    unfold regB loc; rw [gV_rng 7 _ ht]
    split_ifs with hg
    · obtain ⟨a, b⟩ := hzS z hz (gli (L.getD n dC) t) (by omega)
      have hmv : m (gli (L.getD n dC) t) * S = gZ MG (gli (L.getD n dC) t) := by
        rw [hm]; unfold mvec; rw [if_pos hg]; field_simp
      obtain ⟨c1, c2⟩ := hreg _ hg
      have c1' : ((gV RG (gli (L.getD n dC) t)).lo : ℝ) ≤ gZ MG (gli (L.getD n dC) t) - rz := by exact_mod_cast c1
      have c2' : (gZ MG (gli (L.getD n dC) t) : ℝ) + rz ≤ (gV RG (gli (L.getD n dC) t)).hi := by exact_mod_cast c2
      constructor <;> linarith
    · exact mem_zI
  have hinP : ∀ n < L.length, inBox 7 (ptB MG (L.getD n dC)) (loc (L.getD n dC) m) := by
    intro n _ t ht
    unfold ptB loc; rw [gV_rng 7 _ ht]
    split_ifs with hg
    · rw [hm]; unfold mvec; rw [if_pos hg]; exact mem_point _
    · exact mem_zI
  have hmu : ∀ z, boxR N m r z → ∀ n < L.length, mem (z (55 + n)) (muI Mμ rz n) := by
    intro z hz n hn
    obtain ⟨a, b⟩ := hzS z hz (55 + n) (by omega)
    have hmv : m (55 + n) * S = gZ Mμ n := by
      rw [hm]; unfold mvec; rw [if_neg (by omega), show 55 + n - 55 = n by omega]; field_simp
    unfold muI; constructor <;> push_cast <;> linarith
  -- columns of SCD · C · Jk
  have hcol : ∀ z z', boxR N m r z → boxR N m r z' → ∀ i c, c < N →
      mem ((SCD : ℝ) * ∑ k ∈ range N, Cr Cc i k * Jk L z z' k c) (gV (colK Cc L JL (muI Mμ rz) c) i) := by
    intro z z' hz hz' i c hc
    unfold colK
    split_ifs with hc55
    · rw [colV_eq Cc L z z' i c hc55]
      unfold colV
      refine mem_vsum i _ _ _ fun n hn => mem_vsum i _ _ 7 fun t' ht' => mem_ite_ind fun _ => ?_
      rw [gV_vadd, gV_vsc]
      obtain ⟨_, j2, j3⟩ := hJL n hn
      refine mem_add (mem_gath Cc _ _ _ i fun t ht => ?_) (mem_scI _ (j2 _ _ (hinR z hz n hn) (hinR z' hz' n hn) t' ht'))
      exact mem_mul (hmu z hz n hn) (mem_add
        (j3 _ _ _ (hinR z hz n hn) (hinR z' hz' n hn) (hinR z hz n hn) t ht t' ht')
        (j3 _ _ _ (hinR z hz n hn) (hinR z' hz' n hn) (hinR z' hz' n hn) t ht t' ht'))
    · have hn : c - 55 < L.length := by omega
      have hc' : c = 55 + (c - 55) := by omega
      rw [hc', colM_eq Cc L z z' i (c - 55), show 55 + (c - 55) - 55 = c - 55 by omega]
      unfold colM
      obtain ⟨_, j2, _⟩ := hJL _ hn
      exact mem_gath Cc _ _ _ i fun t ht => j2 _ _ (hinR z' hz' _ hn) (hinR z' hz' _ hn) t ht
  have hK : ∀ z z', boxR N m r z → boxR N m r z' → ∀ i < N,
      ∑ c ∈ range N, |(if i = c then 1 else 0) - ∑ k ∈ range N, Cr Cc i k * Jk L z z' k c| ≤ κ := by
    intro z z' hz hz' i _
    have hc : ∀ c ∈ range N, |(if i = c then (1 : ℝ) else 0) - ∑ k ∈ range N, Cr Cc i k * Jk L z z' k c| *
        (SCD * S) ≤ (gZ ((vadd (unitV c) ((colK Cc L JL (muI Mμ rz) c).map neg)).map mabs) i : ℝ) := by
      intro c hcN
      rw [gZ_map_mabs]
      have hmem : mem ((SCD : ℝ) * ((if i = c then (1 : ℝ) else 0) - ∑ k ∈ range N, Cr Cc i k * Jk L z z' k c))
          (gV (vadd (unitV c) ((colK Cc L JL (muI Mμ rz) c).map neg)) i) := by
        rw [gV_vadd, gV_map_neg, gV_unitV, mul_sub, sub_eq_add_neg]
        refine mem_add ?_ (mem_neg (hcol z z' hz hz' i c (mem_range.1 hcN)))
        split_ifs
        · rw [mul_one]; exact mem_constZ SCD
        · rw [mul_zero]; exact mem_zI
      have := abs_le_mabs hmem
      rw [abs_mul, abs_of_pos hSCD] at this
      linarith
    have hsum := sum_le_sum hc
    rw [← sum_mul, ← Int.cast_sum (R := ℝ), ← gZ_zsum] at hsum
    have hrow : (gZ (rowS Cc L JL (muI Mμ rz)) i : ℝ) ≤ κz := by exact_mod_cast all_gZ_le hκz h5 i
    unfold rowS at hrow
    rw [hκ, le_div_iff₀ (by positivity)]
    linarith
  have hmF : ∀ i < N, |∑ k ∈ range N, Cr Cc i k * Fk L m k| + κ * r ≤ r := by
    intro i _
    have hmem : mem ((SCD : ℝ) * ∑ k ∈ range N, Cr Cc i k * Fk L m k) (gV (Fv Cc L JP Mμ) i) := by
      rw [Fv_eq]; unfold Fv; rw [gV_vadd, gV_vsc]
      have h90 : mem ((10 : ℝ) ^ 90) ⟨10 ^ 90 * S, 10 ^ 90 * S⟩ := by
        have := mem_constZ (10 ^ 90)
        rw [show ((10 ^ 90 : ℤ) : ℝ) = (10 : ℝ) ^ 90 by norm_num] at this; exact this
      refine mem_add (mem_scI _ h90) (mem_vsum i _ _ _ fun n hn => ?_)
      rw [gV_vadd, gV_vsc]
      obtain ⟨j1, j2, _⟩ := hJP n hn
      have hmn : m (55 + n) = (gZ Mμ n : ℝ) / S := by
        rw [hm]; unfold mvec; rw [if_neg (by omega), show 55 + n - 55 = n by omega]
      refine mem_add (mem_gath Cc _ _ _ i fun t ht => ?_) (mem_scI _ (j1 _ (hinP n hn)))
      rw [hmn]; exact mem_mul (mem_point _) (j2 _ _ (hinP n hn) (hinP n hn) t ht)
    have hA := abs_le_mabs hmem
    rw [abs_mul, abs_of_pos hSCD] at hA
    have hz : (fun a => decide (mabs a * S + κz * rz ≤ rz * SCD * S)) zI = true := by
      simp only [mabs, zI, abs_zero, max_self, zero_mul, zero_add, decide_eq_true_eq]
      have : κz * rz ≤ (SCD * S) * rz := mul_le_mul_of_nonneg_right hκ1z.le hrz
      linarith
    have hI := of_decide_eq_true (all_gV hz h6 i)
    have hI' : (mabs (gV (Fv Cc L JP Mμ) i) : ℝ) * S + κz * rz ≤ rz * SCD * S := by exact_mod_cast hI
    set A := |∑ k ∈ range N, Cr Cc i k * Fk L m k|
    have e1 : A + κ * r = (A * SCD * S * S + κz * rz) / (SCD * S * S) := by
      rw [hκ, hr]; field_simp
    have e2 : r = (rz * SCD * S) / (SCD * S * S) := by rw [hr]; field_simp
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : A * SCD * S * S ≤ (mabs (gV (Fv Cc L JP Mμ) i) : ℝ) * S := by
      have := mul_le_mul_of_nonneg_right hA hS.le; linarith
    linarith
  exact krawczyk' N (Fk L) (Jk L) m r κ (Cr Cc) hr0 hκ0 hκ1
    (fun z z' _ _ i hi => kkt_slope L hwf z z' i hi) hK hmF

end

end Kz
end N19Opt
end SphereTriangles
