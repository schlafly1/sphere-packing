/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  The branch certificate.  For one branch (54 constraints `F_k ≤ 0` with Taylor models `T_k`),
  multipliers `λ_k ≥ 0` and penalties `h_k ≥ 0` give the augmented sum
    `∑ (λ_k + 2 h_k ℓ_k) F_k ≥ ∑ Loc_k - E s`,  `s = ∑ x_j²`,
  whose degree-2 part is assembled into an integer matrix `M` (index 54 = constant), and an
  integer `L D Lᵀ` certificate shows `zᵀ M z > 0` on the ball, a contradiction.
-/
module

public import N19Opt.Cons
public meta import N19Opt.Cons

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Pl

structure Ent where
  T : TM
  lam : ℤ
  h : ℤ

def part (d : ℕ) (p : Poly) : Poly := p.filter (fun t => t.1.length == d)
def csum (p : Poly) : ℤ := (p.map (·.2)).sum
def asum (p : Poly) : ℕ := (p.map (·.2.natAbs)).sum
def okM (m : Mono) : Bool := decide (m.length ≤ 2) && m.all (fun j => decide (j < 54))
def okP (p : Poly) : Bool := p.all fun t => okM t.1

def rowAdd : List ℤ → ℕ → ℤ → List ℤ
  | [], 0, c => [c]
  | [], n + 1, c => 0 :: rowAdd [] n c
  | a :: r, 0, c => (a + c) :: r
  | a :: r, n + 1, c => a :: rowAdd r n c

def matAdd : List (List ℤ) → ℕ → ℕ → ℤ → List (List ℤ)
  | [], 0, j, c => [rowAdd [] j c]
  | [], i + 1, j, c => [] :: matAdd [] i j c
  | r :: M, 0, j, c => rowAdd r j c :: M
  | r :: M, i + 1, j, c => r :: matAdd M i j c

def zi : Mono → ℕ × ℕ
  | [] => (54, 54)
  | [j] => (j, 54)
  | [i, j] => (min i j, max i j)
  | _ => (54, 54)

def addMono (M : List (List ℤ)) (m : Mono) (c : ℤ) : List (List ℤ) := matAdd M (zi m).1 (zi m).2 c

def NN : ℤ := (RD : ℤ) ^ 2
def Cc (e : Ent) : ℤ := asum (part 2 e.T.1) + cdv e.T.2 1
def NE (e : Ent) : ℤ := RD * e.lam * e.T.2 + e.h * Cc e ^ 2
def entOk (e : Ent) : Bool := okP e.T.1 && decide (0 ≤ e.lam) && decide (0 ≤ e.h) &&
  decide (2 * e.h * asum (part 1 e.T.1) ≤ RD * e.lam)

def addL (M : List (List ℤ)) (e : Ent) : List (List ℤ) :=
  e.T.1.foldl (fun M t => addMono M t.1 (NN * e.lam * t.2)) M
def addH (M : List (List ℤ)) (e : Ent) : List (List ℤ) :=
  (part 1 e.T.1).foldl (fun M t => addMono M t.1 (NN * 2 * e.h * csum (part 0 e.T.1) * t.2)) M
def addQ (M : List (List ℤ)) (e : Ent) : List (List ℤ) :=
  (part 1 e.T.1).foldl (fun M t => (part 1 e.T.1).foldl
    (fun M s => addMono M (mmul t.1 s.1) (NN * e.h * t.2 * s.2)) M) M
def entAdd (M : List (List ℤ)) (e : Ent) : List (List ℤ) := addQ (addH (addL M e) e) e

def diagSub (M : List (List ℤ)) (c : ℤ) : List (List ℤ) :=
  (List.range 54).foldl (fun M j => matAdd M j j (-c)) M
def assemble (es : List Ent) : List (List ℤ) := diagSub (es.foldl entAdd []) ((es.map NE).sum)

def getE (M : List (List ℤ)) (i j : ℕ) : ℤ := (M.getD i []).getD j 0

def dot3 : List ℤ → List ℤ → List ℤ → ℤ
  | a :: as, b :: bs, d :: ds => a * b * d + dot3 as bs ds
  | _, _, _ => 0

def dlt (M Lr : List (List ℤ)) (D : List ℤ) (i j : ℕ) : ℤ :=
  getE M i j - (if i = j then 1 else 2) * dot3 (Lr.getD i []) (Lr.getD j []) D

def offSum (M Lr : List (List ℤ)) (D : List ℤ) : ℤ := ((List.range 55).map fun i =>
  ((List.range 55).map fun j =>
    if i ≤ j ∧ ¬(i = 54 ∧ j = 54) then |dlt M Lr D i j| else 0).sum).sum

def sosOk (M Lr : List (List ℤ)) (D : List ℤ) : Bool :=
  D.all (fun d => decide (0 ≤ d)) && Lr.all (fun r => decide (r.length ≤ 55)) &&
    decide (offSum M Lr D < dlt M Lr D 54 54)

def bchk (es : List Ent) (Lr : List (List ℤ)) (D : List ℤ) : Bool :=
  es.all entOk && sosOk (assemble es) Lr D


/-! ### Matrix semantics -/

section Sem

variable (x : ℕ → ℝ)

noncomputable def zv (i : ℕ) : ℝ := if i = 54 then 1 else x i

/-- The quadratic form of the upper triangle of `M` at `z = (x₀, …, x₅₃, 1)`. -/
noncomputable def matU (M : List (List ℤ)) : ℝ :=
  ∑ i ∈ Finset.range 55, ∑ j ∈ Finset.range 55,
    if i ≤ j then (getE M i j : ℝ) * zv x i * zv x j else 0

lemma getD_rowAdd (r : List ℤ) (n : ℕ) (c : ℤ) (j : ℕ) :
    (rowAdd r n c).getD j 0 = r.getD j 0 + if j = n then c else 0 := by
  induction r generalizing n j with
  | nil =>
    induction n generalizing j with
    | zero => cases j <;> simp [rowAdd]
    | succ n ih =>
      cases j <;> simp only [rowAdd, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, ih] <;> simp
  | cons a r ih =>
    cases n <;> cases j <;>
      simp only [rowAdd, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, ih] <;> simp

lemma getD_matAdd (M : List (List ℤ)) (i j : ℕ) (c : ℤ) (a : ℕ) :
    (matAdd M i j c).getD a [] = if a = i then rowAdd (M.getD a []) j c else M.getD a [] := by
  induction M generalizing i a with
  | nil =>
    induction i generalizing a with
    | zero => cases a <;> simp [matAdd]
    | succ i ih =>
      cases a <;> simp only [matAdd, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, ih] <;> simp
  | cons r M ih =>
    cases i <;> cases a <;>
      simp only [matAdd, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, ih] <;> simp

lemma getE_matAdd (M : List (List ℤ)) (i j : ℕ) (c : ℤ) (a b : ℕ) :
    getE (matAdd M i j c) a b = getE M a b + if a = i ∧ b = j then c else 0 := by
  unfold getE
  rw [getD_matAdd]
  split_ifs with h1 h2 h2
  · rw [getD_rowAdd, if_pos h2.2]
  · rw [getD_rowAdd, if_neg (fun hb => h2 ⟨h1, hb⟩)]
  · exact absurd h2.1 h1
  · simp

lemma dsum_single (f : ℕ → ℕ → ℝ) (n i j : ℕ) (hi : i < n) (hj : j < n) :
    (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, if a = i then (if b = j then f a b else 0) else 0) =
      f i j := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_range.2 hj) h
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_range.2 hi) h

lemma matU_matAdd (M : List (List ℤ)) (i j : ℕ) (c : ℤ) (hij : i ≤ j) (hj : j < 55) :
    matU x (matAdd M i j c) = matU x M + c * zv x i * zv x j := by
  unfold matU
  have hi : i < 55 := lt_of_le_of_lt hij hj
  have e : ∀ a b, (if a ≤ b then (getE (matAdd M i j c) a b : ℝ) * zv x a * zv x b else 0) =
      (if a ≤ b then (getE M a b : ℝ) * zv x a * zv x b else 0) +
        (if a = i then (if b = j then (c : ℝ) * zv x i * zv x j else 0) else 0) := by
    intro a b
    rw [getE_matAdd]
    by_cases hab : a ≤ b
    · rw [if_pos hab, if_pos hab]
      by_cases ha : a = i
      · by_cases hb : b = j
        · subst ha hb; rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, if_pos rfl]; push_cast; ring
        · simp [ha, hb]
      · simp [ha]
    · rw [if_neg hab, if_neg hab]
      by_cases ha : a = i
      · by_cases hb : b = j
        · subst ha hb; exact absurd hij hab
        · simp [ha, hb]
      · simp [ha]
  simp only [e, Finset.sum_add_distrib]
  congr 1
  exact dsum_single (fun _ _ => (c : ℝ) * zv x i * zv x j) 55 i j hi hj

lemma matU_addMono (M : List (List ℤ)) (m : Mono) (c : ℤ) (hm : okM m = true) :
    matU x (addMono M m c) = matU x M + c * evalM m x := by
  simp only [okM, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hm
  obtain ⟨hl, ha⟩ := hm
  unfold addMono
  match m, hl, ha with
  | [], _, _ =>
    simp only [zi]
    rw [matU_matAdd x M 54 54 c le_rfl (by norm_num)]
    simp [zv, evalM]
  | [j], _, ha =>
    have hj : j < 54 := ha j (by simp)
    simp only [zi]
    rw [matU_matAdd x M j 54 c (by omega) (by norm_num)]
    simp [zv, evalM, show j ≠ 54 by omega]
  | [i, j], _, ha =>
    have hi : i < 54 := ha i (by simp)
    have hj : j < 54 := ha j (by simp)
    simp only [zi]
    rw [matU_matAdd x M (min i j) (max i j) c (min_le_max) (by omega)]
    have h1 : min i j ≠ 54 := by omega
    have h2 : max i j ≠ 54 := by omega
    simp only [zv, if_neg h1, if_neg h2, evalM, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]; ring
    · rw [min_eq_right h, max_eq_left h]; ring
  | _ :: _ :: _ :: _, hl, _ => simp at hl

lemma matU_foldl {α : Type*} (l : List α) (f : List (List ℤ) → α → List (List ℤ)) (v : α → ℝ)
    (hf : ∀ M, ∀ a ∈ l, matU x (f M a) = matU x M + v a) (M : List (List ℤ)) :
    matU x (l.foldl f M) = matU x M + (l.map v).sum := by
  induction l generalizing M with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih (fun M b hb => hf M b (by simp [hb])), hf M a (by simp)]
    simp; ring

end Sem

/-! ### Parts of a degree-2 polynomial -/

lemma okM_of_okP {p : Poly} (hp : okP p = true) {t : Mono × ℤ} (ht : t ∈ p) : okM t.1 = true := by
  simp only [okP, List.all_eq_true] at hp; exact hp t ht

lemma mem_part {d : ℕ} {p : Poly} {t : Mono × ℤ} (ht : t ∈ part d p) : t ∈ p ∧ t.1.length = d := by
  simp only [part, List.mem_filter, beq_iff_eq] at ht; exact ht

lemma eval_parts (x : ℕ → ℝ) (p : Poly) (hp : okP p = true) :
    eval p x = csum (part 0 p) + eval (part 1 p) x + eval (part 2 p) x := by
  induction p with
  | nil => simp [part, csum]
  | cons t p ih =>
    have ht : okM t.1 = true := okM_of_okP hp (by simp)
    have hp' : okP p = true := by simp only [okP, List.all_cons, Bool.and_eq_true] at hp ⊢; exact hp.2
    simp only [okM, Bool.and_eq_true, decide_eq_true_eq] at ht
    rw [eval_cons, ih hp']
    obtain ⟨m, c⟩ := t
    simp only at ht ⊢
    have : m.length = 0 ∨ m.length = 1 ∨ m.length = 2 := by omega
    rcases this with h | h | h
    · have hm : m = [] := List.eq_nil_of_length_eq_zero h
      subst hm
      simp [part, csum, eval_cons, evalM]; ring
    · simp [part, h, eval_cons]; ring
    · simp [part, h, eval_cons]; ring

lemma abs_eval_part (x : ℕ → ℝ) (r : ℝ) (hc : Ctx x r) (d : ℕ) (p : Poly) :
    |eval (part d p) x| ≤ asum (part d p) * r ^ d := by
  have key : ∀ q : Poly, (∀ t ∈ q, t.1.length = d) → |eval q x| ≤ asum q * r ^ d := by
    intro q hq
    induction q with
    | nil => simp [asum]
    | cons t q ih =>
      rw [eval_cons]
      have h1 := ih (fun s hs => hq s (by simp [hs]))
      have h2 : |(t.2 : ℝ) * evalM t.1 x| ≤ t.2.natAbs * r ^ d := by
        rw [abs_mul, Nat.cast_natAbs, Int.cast_abs, ← hq t (by simp)]
        exact mul_le_mul_of_nonneg_left (abs_evalM_le hc _) (abs_nonneg _)
      have : (asum (t :: q) : ℝ) = t.2.natAbs + asum q := by simp [asum]
      rw [this]
      calc |↑t.2 * evalM t.1 x + eval q x| ≤ |↑t.2 * evalM t.1 x| + |eval q x| := abs_add_le _ _
        _ ≤ _ := by nlinarith
  exact key _ fun t ht => (mem_part ht).2

lemma length_ins (a : ℕ) (m : Mono) : (ins a m).length = m.length + 1 := by
  induction m with
  | nil => simp [ins]
  | cons b l ih => unfold ins; split_ifs <;> simp [ih]

lemma mem_ins (a : ℕ) (m : Mono) (j : ℕ) : j ∈ ins a m ↔ j = a ∨ j ∈ m := by
  induction m with
  | nil => simp [ins]
  | cons b l ih => unfold ins; split_ifs <;> simp [ih] <;> tauto

lemma length_mmul (m n : Mono) : (mmul m n).length = m.length + n.length := by
  induction m with
  | nil => simp [mmul]
  | cons a l ih => simp [mmul, length_ins, ih]; ring

lemma mem_mmul (m n : Mono) (j : ℕ) : j ∈ mmul m n ↔ j ∈ m ∨ j ∈ n := by
  induction m with
  | nil => simp [mmul]
  | cons a l ih => simp [mmul, mem_ins, ih]; tauto

lemma okM_mmul {m n : Mono} (hm : okM m = true) (hn : okM n = true) (hl : m.length + n.length ≤ 2) :
    okM (mmul m n) = true := by
  simp only [okM, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hm hn ⊢
  refine ⟨by rw [length_mmul]; exact hl, fun j hj => ?_⟩
  rcases (mem_mmul m n j).1 hj with h | h
  · exact hm.2 j h
  · exact hn.2 j h

/-! ### One entry -/

noncomputable def Loc (x : ℕ → ℝ) (e : Ent) : ℝ :=
  (e.lam : ℝ) * eval e.T.1 x + 2 * (e.h : ℝ) * (csum (part 0 e.T.1) : ℝ) * eval (part 1 e.T.1) x +
    (e.h : ℝ) * eval (part 1 e.T.1) x ^ 2

lemma matU_entAdd (x : ℕ → ℝ) (M : List (List ℤ)) (e : Ent) (he : entOk e = true) :
    matU x (entAdd M e) = matU x M + NN * Loc x e := by
  simp only [entOk, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨hp, -⟩, -⟩, -⟩ := he
  have h1 : ∀ t ∈ part 1 e.T.1, okM t.1 = true := fun t ht => okM_of_okP hp (mem_part ht).1
  have hL : ∀ M, matU x (addL M e) = matU x M + NN * e.lam * eval e.T.1 x := by
    intro M
    unfold addL
    rw [matU_foldl x _ _ (fun t => (NN * e.lam * t.2 : ℤ) * evalM t.1 x)
      (fun M t ht => matU_addMono x M _ _ (okM_of_okP hp ht))]
    rw [eval_eq_sum, mul_lsum]; push_cast; congr 1; congr 1
    apply List.map_congr_left; intro t _; ring
  have hH : ∀ M, matU x (addH M e) = matU x M +
      NN * 2 * e.h * csum (part 0 e.T.1) * eval (part 1 e.T.1) x := by
    intro M
    unfold addH
    rw [matU_foldl x _ _ (fun t => (NN * 2 * e.h * csum (part 0 e.T.1) * t.2 : ℤ) * evalM t.1 x)
      (fun M t ht => matU_addMono x M _ _ (h1 t ht))]
    rw [eval_eq_sum (part 1 e.T.1), mul_lsum]; push_cast; congr 1; congr 1
    apply List.map_congr_left; intro t _; ring
  have hQ : ∀ M, matU x (addQ M e) = matU x M + NN * e.h * eval (part 1 e.T.1) x ^ 2 := by
    intro M
    unfold addQ
    have inner : ∀ t ∈ part 1 e.T.1, ∀ M, matU x ((part 1 e.T.1).foldl
        (fun M s => addMono M (mmul t.1 s.1) (NN * e.h * t.2 * s.2)) M) =
        matU x M + ((part 1 e.T.1).map fun s =>
          ((NN * e.h * t.2 * s.2 : ℤ) : ℝ) * evalM (mmul t.1 s.1) x).sum := by
      intro t ht M
      exact matU_foldl x (part 1 e.T.1) (fun M s => addMono M (mmul t.1 s.1) (NN * e.h * t.2 * s.2))
        (fun s => ((NN * e.h * t.2 * s.2 : ℤ) : ℝ) * evalM (mmul t.1 s.1) x)
        (fun M s hs => matU_addMono x M (mmul t.1 s.1) _
        (okM_mmul (m := t.1) (n := s.1) (h1 t ht) (h1 s hs)
          (by rw [(mem_part ht).2, (mem_part hs).2]))) M
    rw [matU_foldl x (part 1 e.T.1) (fun M t => (part 1 e.T.1).foldl
        (fun M s => addMono M (mmul t.1 s.1) (NN * e.h * t.2 * s.2)) M)
      (fun t => ((part 1 e.T.1).map fun s =>
          ((NN * e.h * t.2 * s.2 : ℤ) : ℝ) * evalM (mmul t.1 s.1) x).sum)
      (fun M t ht => inner t ht M)]
    congr 1
    rw [sq, eval_eq_sum, lsum_mul, mul_lsum]
    congr 1; apply List.map_congr_left; intro t _
    rw [mul_lsum, mul_lsum]
    congr 1; apply List.map_congr_left; intro s _
    rw [evalM_mmul]; push_cast; ring
  unfold entAdd Loc
  rw [hQ, hH, hL]; push_cast; ring

/-- The local inequality `NN · Loc - NE · s ≤ 0` for one constraint of the branch. -/
lemma entry_le (x : ℕ → ℝ) (r F : ℝ) (hc : Ctx x r) (e : Ent) (he : entOk e = true)
    (hF : F ≤ 0) (hR : Rep x r F e.T) : (NN : ℝ) * Loc x e - NE e * r ^ 2 ≤ 0 := by
  simp only [entOk, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨hp, hlam⟩, hh⟩, hsig⟩ := he
  obtain ⟨hr0, hr1, -⟩ := id hc
  have hRD := RD_pos
  set ℓ := eval (part 1 e.T.1) x
  set q := eval (part 2 e.T.1) x
  set h0 : ℝ := ((csum (part 0 e.T.1) : ℤ) : ℝ)
  set E := F - eval e.T.1 x with hE
  have hev := eval_parts x e.T.1 hp
  have hl := abs_eval_part x r hc 1 e.T.1
  have hq := abs_eval_part x r hc 2 e.T.1
  have he' : |E| ≤ e.T.2 * r ^ 3 := hR
  set n1 : ℝ := ((asum (part 1 e.T.1) : ℕ) : ℝ)
  set n2 : ℝ := ((asum (part 2 e.T.1) : ℕ) : ℝ)
  set b : ℝ := ((e.T.2 : ℕ) : ℝ)
  set lam : ℝ := ((e.lam : ℤ) : ℝ)
  set h : ℝ := ((e.h : ℤ) : ℝ)
  have hlam' : 0 ≤ lam := by simp only [lam]; exact_mod_cast hlam
  have hh' : 0 ≤ h := by simp only [h]; exact_mod_cast hh
  have hb : 0 ≤ b := by simp only [b]; positivity
  have hsig' : 2 * h * n1 ≤ RD * lam := by
    simp only [h, n1, lam]; exact_mod_cast hsig
  -- σ ≥ 0
  have hrD : r ≤ 1 / RD := by rw [le_div_iff₀ hRD]; linarith
  have hlr : |ℓ| ≤ n1 / RD := by
    have : n1 * r ^ 1 ≤ n1 / RD := by
      rw [pow_one]; exact (mul_le_mul_of_nonneg_left hrD (by positivity)).trans (by rw [mul_one_div])
    linarith
  have hσ : 0 ≤ lam + 2 * h * ℓ := by
    have h1 : -(n1 / RD) ≤ ℓ := (abs_le.1 hlr).1
    have h2 : 2 * h * (n1 / RD) ≤ lam := by
      rw [mul_div_assoc', div_le_iff₀ hRD]; linarith
    nlinarith
  have hσF : (lam + 2 * h * ℓ) * F ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hσ hF
  -- bounds on the remainders
  have hr2 : 0 ≤ r ^ 2 := by positivity
  have hr3 : r ^ 3 ≤ r ^ 2 / RD := by
    rw [le_div_iff₀ hRD, pow_succ]; nlinarith
  have hlamE : -(lam * b * r ^ 2 / RD) ≤ lam * E := by
    have : |lam * E| ≤ lam * (b * r ^ 3) := by
      rw [abs_mul, abs_of_nonneg hlam']; exact mul_le_mul_of_nonneg_left he' hlam'
    have h2 : lam * (b * r ^ 3) ≤ lam * b * r ^ 2 / RD := by
      rw [mul_div_assoc]; nlinarith [mul_le_mul_of_nonneg_left hr3 (mul_nonneg hlam' hb)]
    linarith [(abs_le.1 this).1]
  set C : ℝ := (Cc e : ℝ)
  have hC : n2 + b / RD ≤ C := by
    have := cdv_ge e.T.2 1
    simp only [C, Cc, n2, b]; push_cast
    have : (e.T.2 : ℝ) / RD ≤ cdv e.T.2 1 := by rw [div_le_iff₀ hRD]; simpa using this
    linarith
  have hqE : |q + E| ≤ C * r ^ 2 := by
    have h1 : |q + E| ≤ n2 * r ^ 2 + b * r ^ 3 := (abs_add_le _ _).trans (add_le_add hq he')
    have h2 : b * r ^ 3 ≤ b / RD * r ^ 2 := by
      calc b * r ^ 3 ≤ b * (r ^ 2 / RD) := mul_le_mul_of_nonneg_left hr3 hb
        _ = b / RD * r ^ 2 := by ring
    have h3 : (n2 + b / RD) * r ^ 2 ≤ C * r ^ 2 := mul_le_mul_of_nonneg_right hC hr2
    nlinarith
  have hC0 : 0 ≤ C := le_trans (by positivity) hC
  have hqE2 : (q + E) ^ 2 ≤ C ^ 2 * r ^ 2 / RD ^ 2 := by
    have h1 : (q + E) ^ 2 ≤ (C * r ^ 2) ^ 2 := by
      have := abs_nonneg (q + E)
      rw [← sq_abs]; exact pow_le_pow_left₀ this hqE 2
    have h2 : r ^ 2 ≤ 1 / RD ^ 2 := by
      rw [show (1 : ℝ) / RD ^ 2 = (1 / RD) ^ 2 by ring]; exact pow_le_pow_left₀ hr0 hrD 2
    have h3 : (C * r ^ 2) ^ 2 ≤ C ^ 2 * r ^ 2 / RD ^ 2 := by
      rw [mul_pow, ← pow_mul, div_eq_mul_one_div, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show r ^ (2 * 2) = r ^ 2 * r ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left h2 hr2
    linarith
  -- the expansion
  have hF' : F = h0 + ℓ + q + E := by rw [hE, hev]; ring
  have key : (lam + 2 * h * ℓ) * F - (lam * (h0 + ℓ + q) + 2 * h * h0 * ℓ + h * ℓ ^ 2) =
      lam * E + h * (ℓ + (q + E)) ^ 2 - h * (q + E) ^ 2 := by rw [hF']; ring
  have hsq : 0 ≤ h * (ℓ + (q + E)) ^ 2 := mul_nonneg hh' (sq_nonneg _)
  have hNE : (NE e : ℝ) = RD * lam * b + h * C ^ 2 := by
    simp only [NE, lam, b, h, C]; push_cast; ring
  have hNN : (NN : ℝ) = RD ^ 2 := by simp [NN]
  have hLoc : Loc x e = lam * (h0 + ℓ + q) + 2 * h * h0 * ℓ + h * ℓ ^ 2 := by
    simp only [Loc, lam, h, h0, ℓ]; rw [hev]
  rw [hNE, hNN, hLoc]
  have hmain : lam * (h0 + ℓ + q) + 2 * h * h0 * ℓ + h * ℓ ^ 2 -
      (lam * b * r ^ 2 / RD + h * (C ^ 2 * r ^ 2 / RD ^ 2)) ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hqE2 hh']
  have hRD2 : (0 : ℝ) < RD ^ 2 := by positivity
  have e2 : (RD : ℝ) ^ 2 * (lam * (h0 + ℓ + q) + 2 * h * h0 * ℓ + h * ℓ ^ 2) -
      (RD * lam * b + h * C ^ 2) * r ^ 2 = RD ^ 2 * (lam * (h0 + ℓ + q) + 2 * h * h0 * ℓ + h * ℓ ^ 2 -
      (lam * b * r ^ 2 / RD + h * (C ^ 2 * r ^ 2 / RD ^ 2))) := by
    field_simp
  rw [e2]
  exact mul_nonpos_of_nonneg_of_nonpos hRD2.le hmain

/-! ### The whole branch -/

lemma list_range_sum {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma matU_assemble (x : ℕ → ℝ) (es : List Ent) (he : ∀ e ∈ es, entOk e = true) :
    matU x (assemble es) = NN * (es.map (Loc x)).sum -
      ((es.map NE).sum : ℝ) * ((List.range 54).map fun j => x j ^ 2).sum := by
  unfold assemble diagSub
  rw [matU_foldl x _ _ (fun j => (((-(es.map NE).sum : ℤ)) : ℝ) * (zv x j * zv x j))
    (fun M j hj => by
      have : j < 54 := List.mem_range.1 hj
      rw [matU_matAdd x M j j _ le_rfl (by omega)]; ring)]
  rw [matU_foldl x _ _ (fun e => (NN : ℝ) * Loc x e) (fun M e he' => matU_entAdd x M e (he e he'))]
  have h0 : matU x [] = 0 := by simp [matU, getE]
  have A : (es.map fun e => (NN : ℝ) * Loc x e).sum = NN * (es.map (Loc x)).sum :=
    (mul_lsum _ _ _).symm
  have B : ((List.range 54).map fun j => (((-(es.map NE).sum : ℤ)) : ℝ) * (zv x j * zv x j)).sum =
      -((es.map NE).sum : ℝ) * ((List.range 54).map fun j => x j ^ 2).sum := by
    rw [mul_lsum]; congr 1; apply List.map_congr_left; intro j hj
    have : j ≠ 54 := by have := List.mem_range.1 hj; omega
    simp only [zv, if_neg this]; push_cast; ring
  rw [h0, zero_add, A, B]; ring

lemma dot3_eq (a b d : List ℤ) (n : ℕ) (ha : a.length ≤ n) :
    (dot3 a b d : ℝ) = ∑ k ∈ Finset.range n, (a.getD k 0 : ℝ) * b.getD k 0 * d.getD k 0 := by
  induction a generalizing b d n with
  | nil =>
    cases b <;> cases d <;> simp [dot3]
  | cons x as ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at ha; omega⟩
    rw [Finset.sum_range_succ']
    cases b with
    | nil => simp [dot3]
    | cons y bs =>
      cases d with
      | nil => simp [dot3]
      | cons z ds =>
        simp only [dot3, List.getD_cons_succ, List.getD_cons_zero]
        push_cast
        rw [ih bs ds n (by simp at ha; omega)]
        ring

lemma getD_mem_or {α : Type*} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => right; rfl
  | some a => left; exact List.mem_of_getElem? h

lemma sos_pos (x : ℕ → ℝ) (M Lr : List (List ℤ)) (D : List ℤ) (h : sosOk M Lr D = true)
    (hz : ∀ i, |zv x i| ≤ 1) : 0 < matU x M := by
  simp only [sosOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hD, hL⟩, hlt⟩ := h
  -- S_ij and its symmetric sum of squares
  set S : ℕ → ℕ → ℝ := fun i j => (dot3 (Lr.getD i []) (Lr.getD j []) D : ℝ)
  have hlen : ∀ i, (Lr.getD i []).length ≤ 55 := by
    intro i
    rcases getD_mem_or Lr i [] with h | h
    · exact hL _ h
    · rw [h]; simp
  have hS : ∀ i j, S i j = ∑ k ∈ Finset.range 55,
      ((Lr.getD i []).getD k 0 : ℝ) * (Lr.getD j []).getD k 0 * D.getD k 0 :=
    fun i j => dot3_eq _ _ _ 55 (hlen i)
  have hDk : ∀ k, (0 : ℝ) ≤ D.getD k 0 := by
    intro k
    rcases getD_mem_or D k 0 with h | h
    · exact_mod_cast hD _ h
    · rw [h]; simp
  have hsym : ∀ i j, S i j = S j i := by intro i j; rw [hS, hS]; congr 1; funext k; ring
  have hSOS : 0 ≤ ∑ i ∈ Finset.range 55, ∑ j ∈ Finset.range 55, S i j * zv x i * zv x j := by
    have : ∑ i ∈ Finset.range 55, ∑ j ∈ Finset.range 55, S i j * zv x i * zv x j =
        ∑ k ∈ Finset.range 55, (D.getD k 0 : ℝ) *
          (∑ i ∈ Finset.range 55, ((Lr.getD i []).getD k 0 : ℝ) * zv x i) ^ 2 := by
      simp only [hS, sq, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]; arg 2; ext i; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [this]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hDk k) (sq_nonneg _)
  -- upper-triangle form of the symmetric part
  have hup : ∑ i ∈ Finset.range 55, ∑ j ∈ Finset.range 55,
      (if i ≤ j then ((if i = j then 1 else 2) * S i j) * zv x i * zv x j else 0) =
      ∑ i ∈ Finset.range 55, ∑ j ∈ Finset.range 55, S i j * zv x i * zv x j := by
    have hlow : ∑ i ∈ Finset.range 55, ∑ j ∈ Finset.range 55,
        (if j < i then S i j * zv x i * zv x j else 0) =
        ∑ i ∈ Finset.range 55, ∑ j ∈ Finset.range 55,
        (if i < j then S i j * zv x i * zv x j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym]; split_ifs <;> ring
    have e1 : ∀ i j, (if i ≤ j then ((if i = j then (1 : ℝ) else 2) * S i j) * zv x i * zv x j else 0) =
        (if i ≤ j then S i j * zv x i * zv x j else 0) + (if i < j then S i j * zv x i * zv x j else 0) := by
      intro i j; split_ifs <;> (try omega) <;> ring
    have e2 : ∀ i j, S i j * zv x i * zv x j =
        (if i ≤ j then S i j * zv x i * zv x j else 0) + (if j < i then S i j * zv x i * zv x j else 0) := by
      intro i j; split_ifs <;> (try omega) <;> ring
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e1 i j]
    conv_rhs => rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e2 i j]
    simp only [Finset.sum_add_distrib, hlow]
  -- the residual
  set dl : ℕ → ℕ → ℝ := fun i j => (dlt M Lr D i j : ℝ)
  have hM : ∀ i j, (getE M i j : ℝ) = dl i j + (if i = j then 1 else 2) * S i j := by
    intro i j; simp only [dl, S, dlt]; push_cast; split_ifs <;> ring
  have hres : (dlt M Lr D 54 54 : ℝ) - offSum M Lr D ≤ ∑ i ∈ Finset.range 55, ∑ j ∈ Finset.range 55,
      (if i ≤ j then dl i j * zv x i * zv x j else 0) := by
    have hoffZ : offSum M Lr D = ∑ i ∈ Finset.range 55, ∑ j ∈ Finset.range 55,
        (if i ≤ j ∧ ¬(i = 54 ∧ j = 54) then |dlt M Lr D i j| else 0) := by
      unfold offSum
      rw [list_range_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [list_range_sum]
    have hoff : (offSum M Lr D : ℝ) = ∑ i ∈ Finset.range 55, ∑ j ∈ Finset.range 55,
        (if i ≤ j ∧ ¬(i = 54 ∧ j = 54) then |dl i j| else 0) := by
      rw [hoffZ]; push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [dl]
    have hsplit : ∀ i j, (if i ≤ j then dl i j * zv x i * zv x j else 0) =
        (if i = 54 then (if j = 54 then dl i j * zv x i * zv x j else 0) else 0) +
        (if i ≤ j ∧ ¬(i = 54 ∧ j = 54) then dl i j * zv x i * zv x j else 0) := by
      intro i j
      by_cases h1 : i = 54 <;> by_cases h2 : j = 54 <;> simp [h1, h2] <;> omega
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j]
    simp only [Finset.sum_add_distrib]
    rw [dsum_single (fun i j => dl i j * zv x i * zv x j) 55 54 54 (by norm_num) (by norm_num)]
    have hz54 : zv x 54 = 1 := by simp [zv]
    rw [hz54, hoff]
    have : -(∑ i ∈ Finset.range 55, ∑ j ∈ Finset.range 55,
        (if i ≤ j ∧ ¬(i = 54 ∧ j = 54) then |dl i j| else 0)) ≤
        ∑ i ∈ Finset.range 55, ∑ j ∈ Finset.range 55,
        (if i ≤ j ∧ ¬(i = 54 ∧ j = 54) then dl i j * zv x i * zv x j else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · have h1 : |dl i j * zv x i * zv x j| ≤ |dl i j| := by
          rw [abs_mul, abs_mul]
          have := hz i; have := hz j
          have : |zv x i| * |zv x j| ≤ 1 := by nlinarith [abs_nonneg (zv x i), abs_nonneg (zv x j)]
          nlinarith [abs_nonneg (dl i j)]
        linarith [(abs_le.1 h1).1]
      · simp
    simp only [dl] at this ⊢
    linarith
  have hsum : matU x M = (∑ i ∈ Finset.range 55, ∑ j ∈ Finset.range 55,
      (if i ≤ j then dl i j * zv x i * zv x j else 0)) +
      ∑ i ∈ Finset.range 55, ∑ j ∈ Finset.range 55,
      (if i ≤ j then ((if i = j then 1 else 2) * S i j) * zv x i * zv x j else 0) := by
    unfold matU
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : i ≤ j
    · simp only [if_pos h1]; rw [hM]; ring
    · simp only [if_neg h1]; ring
  rw [hsum, hup]
  have : (0 : ℝ) < dlt M Lr D 54 54 - offSum M Lr D := by
    have := hlt; rw [← sub_pos] at this; exact_mod_cast this
  linarith

/-- **Branch certificate soundness.** -/
theorem bchk_false (es : List Ent) (Lr : List (List ℤ)) (D : List ℤ) (h : bchk es Lr D = true)
    (x : ℕ → ℝ) (r : ℝ) (hc : Ctx x r) (hs : r ^ 2 = ((List.range 54).map fun j => x j ^ 2).sum)
    (hF : ∀ e ∈ es, ∃ F : ℝ, F ≤ 0 ∧ Rep x r F e.T) : False := by
  simp only [bchk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hent, hsos⟩ := h
  have hz : ∀ i, |zv x i| ≤ 1 := by
    intro i
    unfold zv
    split_ifs
    · simp
    · obtain ⟨hr0, hr1, hx⟩ := hc
      have : r ≤ 1 := by
        have : (1 : ℝ) ≤ RD := by unfold RD; norm_num
        nlinarith
      exact (hx i).trans this
  have hpos := sos_pos x _ Lr D hsos hz
  rw [matU_assemble x es hent, ← hs] at hpos
  have hle : NN * (es.map (Loc x)).sum - ((es.map NE).sum : ℝ) * r ^ 2 ≤ 0 := by
    have : ∀ l : List Ent, l ⊆ es → (NN : ℝ) * (l.map (Loc x)).sum - ((l.map NE).sum : ℝ) * r ^ 2 ≤ 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons e l ih =>
        have h1 := ih (fun a ha => hl (by simp [ha]))
        obtain ⟨F, hF0, hFR⟩ := hF e (hl (by simp))
        have h2 := entry_le x r F hc e (hent e (hl (by simp))) hF0 hFR
        simp only [List.map_cons, List.sum_cons]; push_cast
        have e2 : (NN : ℝ) * (Loc x e + (l.map (Loc x)).sum) - (((NE e : ℤ) : ℝ) +
            (((l.map NE).sum : ℤ) : ℝ)) * r ^ 2 =
            ((NN : ℝ) * Loc x e - NE e * r ^ 2) + ((NN : ℝ) * (l.map (Loc x)).sum -
            (((l.map NE).sum : ℤ) : ℝ) * r ^ 2) := by ring
        push_cast at e2 h1
        rw [e2]; exact add_nonpos h2 h1
    exact this es (List.Subset.refl _)
  linarith

/-! ### Compact integer lists -/

def decN (W : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => n % W :: decN W k (n / W)

def zig (n : ℕ) : ℤ := if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n + 1) / 2 : ℕ) : ℤ)

def decZ (W cnt n : ℕ) : List ℤ := (decN W cnt n).map zig

end Pl
end N19Opt
end SphereTriangles
