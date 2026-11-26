/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Slope arithmetic for polynomial expressions.

  For an expression `e` in local variables `x 0, …, x (n-1)` we define (by the product rule, in a
  symmetric form) a slope vector `sl e p q` with
    `ev e p - ev e q = Σᵢ sl e p q i · (p i - q i)`            (`ev_sub`)
  and a second slope `U e p p' q` with
    `sl e p q i - sl e p' q i = Σⱼ U e p p' q i j · (p j - p' j)`   (`sl_sub`).
  The slope is symmetric (`sl_symm`), so `sl e c c` is the gradient at `c`.
  `jet` computes interval enclosures of `ev`, `sl` and `U` over a box (`jet_sound`).
-/
module

public import N19Opt.Interval
public meta import N19Opt.Interval

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Kz

open Iv Finset

inductive Ex where
  | var : ℕ → Ex
  | cst : ℤ → Ex
  | add : Ex → Ex → Ex
  | sub : Ex → Ex → Ex
  | mul : Ex → Ex → Ex

/-- All variables of `e` are `< n`. -/
def wf (n : ℕ) : Ex → Prop
  | .var j => j < n
  | .cst _ => True
  | .add a b => wf n a ∧ wf n b
  | .sub a b => wf n a ∧ wf n b
  | .mul a b => wf n a ∧ wf n b

def wfB (n : ℕ) : Ex → Bool
  | .var j => decide (j < n)
  | .cst _ => true
  | .add a b => wfB n a && wfB n b
  | .sub a b => wfB n a && wfB n b
  | .mul a b => wfB n a && wfB n b

lemma wf_of_wfB {n : ℕ} : ∀ {e : Ex}, wfB n e = true → wf n e
  | .var j, h => by simpa [wfB, wf] using h
  | .cst _, _ => trivial
  | .add a b, h => by
      simp only [wfB, Bool.and_eq_true] at h; exact ⟨wf_of_wfB h.1, wf_of_wfB h.2⟩
  | .sub a b, h => by
      simp only [wfB, Bool.and_eq_true] at h; exact ⟨wf_of_wfB h.1, wf_of_wfB h.2⟩
  | .mul a b, h => by
      simp only [wfB, Bool.and_eq_true] at h; exact ⟨wf_of_wfB h.1, wf_of_wfB h.2⟩

noncomputable section

def ev : Ex → (ℕ → ℝ) → ℝ
  | .var j, x => x j
  | .cst c, _ => c
  | .add a b, x => ev a x + ev b x
  | .sub a b, x => ev a x - ev b x
  | .mul a b, x => ev a x * ev b x

def sl : Ex → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ
  | .var j, _, _, i => if i = j then 1 else 0
  | .cst _, _, _, _ => 0
  | .add a b, p, q, i => sl a p q i + sl b p q i
  | .sub a b, p, q, i => sl a p q i - sl b p q i
  | .mul a b, p, q, i => (ev a p + ev a q) / 2 * sl b p q i + (ev b p + ev b q) / 2 * sl a p q i

def U : Ex → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℕ → ℝ
  | .var _, _, _, _, _, _ => 0
  | .cst _, _, _, _, _, _ => 0
  | .add a b, p, p', q, i, j => U a p p' q i j + U b p p' q i j
  | .sub a b, p, p', q, i, j => U a p p' q i j - U b p p' q i j
  | .mul a b, p, p', q, i, j =>
      (ev a p + ev a q) / 2 * U b p p' q i j + sl b p' q i * (sl a p p' j / 2) +
      ((ev b p + ev b q) / 2 * U a p p' q i j + sl a p' q i * (sl b p p' j / 2))

lemma sl_symm (p q : ℕ → ℝ) (i : ℕ) : ∀ e : Ex, sl e p q i = sl e q p i
  | .var _ => rfl
  | .cst _ => rfl
  | .add a b => by simp only [sl, sl_symm p q i a, sl_symm p q i b]
  | .sub a b => by simp only [sl, sl_symm p q i a, sl_symm p q i b]
  | .mul a b => by simp only [sl, sl_symm p q i a, sl_symm p q i b]; ring

lemma ev_sub (n : ℕ) (p q : ℕ → ℝ) : ∀ e : Ex, wf n e →
    ev e p - ev e q = ∑ i ∈ range n, sl e p q i * (p i - q i)
  | .var j, h => by
      simp only [ev, sl, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' (range n) j (fun i => p i - q i)]
      simp [show j < n from h]
  | .cst _, _ => by simp [ev, sl]
  | .add a b, h => by
      simp only [ev, sl, add_mul, Finset.sum_add_distrib]
      rw [← ev_sub n p q a h.1, ← ev_sub n p q b h.2]; ring
  | .sub a b, h => by
      simp only [ev, sl, sub_mul, Finset.sum_sub_distrib]
      rw [← ev_sub n p q a h.1, ← ev_sub n p q b h.2]; ring
  | .mul a b, h => by
      have ha := ev_sub n p q a h.1
      have hb := ev_sub n p q b h.2
      simp only [ev, sl, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [← ha, ← hb]; ring

lemma sl_sub (n : ℕ) (p p' q : ℕ → ℝ) (i : ℕ) : ∀ e : Ex, wf n e →
    sl e p q i - sl e p' q i = ∑ j ∈ range n, U e p p' q i j * (p j - p' j)
  | .var _, _ => by simp [sl, U]
  | .cst _, _ => by simp [sl, U]
  | .add a b, h => by
      simp only [sl, U, add_mul, Finset.sum_add_distrib]
      rw [← sl_sub n p p' q i a h.1, ← sl_sub n p p' q i b h.2]; ring
  | .sub a b, h => by
      simp only [sl, U, sub_mul, Finset.sum_sub_distrib]
      rw [← sl_sub n p p' q i a h.1, ← sl_sub n p p' q i b h.2]; ring
  | .mul a b, h => by
      have ha := sl_sub n p p' q i a h.1
      have hb := sl_sub n p p' q i b h.2
      have ea := ev_sub n p p' a h.1
      have eb := ev_sub n p p' b h.2
      have k1 : ∑ j ∈ range n, (sl b p' q i * (sl a p p' j / 2)) * (p j - p' j) =
          sl b p' q i / 2 * (ev a p - ev a p') := by
        rw [ea, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
      have k2 : ∑ j ∈ range n, (sl a p' q i * (sl b p p' j / 2)) * (p j - p' j) =
          sl a p' q i / 2 * (ev b p - ev b p') := by
        rw [eb, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
      have k3 : ∑ j ∈ range n, ((ev a p + ev a q) / 2 * U b p p' q i j) * (p j - p' j) =
          (ev a p + ev a q) / 2 * (sl b p q i - sl b p' q i) := by
        rw [hb, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
      have k4 : ∑ j ∈ range n, ((ev b p + ev b q) / 2 * U a p p' q i j) * (p j - p' j) =
          (ev b p + ev b q) / 2 * (sl a p q i - sl a p' q i) := by
        rw [ha, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
      simp only [sl, U, add_mul, Finset.sum_add_distrib]
      rw [k1, k2, k3, k4]; ring

/-- The gradient at `c` is the slope from `c` to `c`. -/
def gr (e : Ex) (c : ℕ → ℝ) (i : ℕ) : ℝ := sl e c c i

/-- First-order expansion with an exact second-order remainder around a center `c`. -/
lemma expand (n : ℕ) (e : Ex) (h : wf n e) (c y : ℕ → ℝ) :
    ev e (fun j => c j + y j) = ev e c + ∑ i ∈ range n, gr e c i * y i +
      ∑ i ∈ range n, ∑ j ∈ range n, U e (fun j => c j + y j) c c i j * y j * y i := by
  have h1 := ev_sub n (fun j => c j + y j) c e h
  have h2 : ∀ i, sl e (fun j => c j + y j) c i = gr e c i +
      ∑ j ∈ range n, U e (fun j => c j + y j) c c i j * y j := by
    intro i
    have := sl_sub n (fun j => c j + y j) c c i e h
    simp only [add_sub_cancel_left] at this
    unfold gr; linarith
  simp only [add_sub_cancel_left] at h1
  rw [eq_add_of_sub_eq h1, Finset.sum_congr rfl (fun i _ => by rw [h2 i])]
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  ring

/-- Slope of the gradient (used for Krawczyk). -/
lemma gr_sub (n : ℕ) (e : Ex) (h : wf n e) (c c' : ℕ → ℝ) (i : ℕ) :
    gr e c i - gr e c' i = ∑ j ∈ range n, (U e c c' c i j + U e c c' c' i j) * (c j - c' j) := by
  have h1 := sl_sub n c c' c i e h
  have h2 := sl_sub n c c' c' i e h
  have hs : sl e c' c i = sl e c c' i := sl_symm c' c i e
  unfold gr
  simp only [add_mul, Finset.sum_add_distrib]
  rw [← h1, ← h2, hs]; ring

end

/-! ### Interval jets -/

def zI : I := ⟨0, 0⟩

def half (a : I) : I := ⟨a.lo / 2, -((-a.hi) / 2)⟩

lemma mem_zI : mem 0 zI := by simp [mem, zI]

lemma mem_half {x : ℝ} {a : I} (h : mem x a) : mem (x / 2) (half a) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · have : ((a.lo / 2 : ℤ) : ℝ) * 2 ≤ a.lo := by exact_mod_cast Int.ediv_mul_le a.lo two_ne_zero
    show ((a.lo / 2 : ℤ) : ℝ) ≤ x / 2 * S
    linarith
  · have : (((-a.hi) / 2 : ℤ) : ℝ) * 2 ≤ -a.hi := by exact_mod_cast Int.ediv_mul_le (-a.hi) two_ne_zero
    show x / 2 * S ≤ ((-((-a.hi) / 2) : ℤ) : ℝ)
    push_cast; linarith

structure Jt where
  v : I
  s : List I
  u : List (List I)

def gV (l : List I) (i : ℕ) : I := l.getD i zI
def gM (l : List (List I)) (i j : ℕ) : I := (l.getD i []).getD j zI

def rng (n : ℕ) {α : Type} (f : ℕ → α) : List α := (List.range n).map f

lemma getD_rng {α : Type} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    (rng n f).getD i d = f i := by
  simp [rng, List.getD_eq_getElem?_getD, hi]

lemma gV_rng (n : ℕ) (f : ℕ → I) {i : ℕ} (hi : i < n) : gV (rng n f) i = f i := getD_rng n f zI hi

lemma gM_rng (n : ℕ) (f : ℕ → ℕ → I) {i j : ℕ} (hi : i < n) (hj : j < n) :
    gM (rng n fun i => rng n (f i)) i j = f i j := by
  unfold gM; rw [getD_rng n _ [] hi, getD_rng n _ zI hj]

def jmul (n : ℕ) (A B : Jt) : Jt :=
  let ha := half (add A.v A.v)
  let hb := half (add B.v B.v)
  ⟨mul A.v B.v,
   rng n fun i => add (mul ha (gV B.s i)) (mul hb (gV A.s i)),
   rng n fun i => rng n fun j => add (add (mul ha (gM B.u i j)) (mul (gV B.s i) (half (gV A.s j))))
     (add (mul hb (gM A.u i j)) (mul (gV A.s i) (half (gV B.s j))))⟩

def jadd (n : ℕ) (A B : Jt) : Jt :=
  ⟨add A.v B.v, rng n fun i => add (gV A.s i) (gV B.s i),
   rng n fun i => rng n fun j => add (gM A.u i j) (gM B.u i j)⟩

def jsub (n : ℕ) (A B : Jt) : Jt :=
  ⟨sub A.v B.v, rng n fun i => sub (gV A.s i) (gV B.s i),
   rng n fun i => rng n fun j => sub (gM A.u i j) (gM B.u i j)⟩

def jet (n : ℕ) (B : List I) : Ex → Jt
  | .var j => ⟨gV B j, rng n fun i => if i = j then constZ 1 else zI, rng n fun _ => rng n fun _ => zI⟩
  | .cst c => ⟨constZ c, rng n fun _ => zI, rng n fun _ => rng n fun _ => zI⟩
  | .add a b => jadd n (jet n B a) (jet n B b)
  | .sub a b => jsub n (jet n B a) (jet n B b)
  | .mul a b => jmul n (jet n B a) (jet n B b)

/-- `p` lies in the box `B` (coordinates `< n`). -/
def inBox (n : ℕ) (B : List I) (p : ℕ → ℝ) : Prop := ∀ i < n, mem (p i) (gV B i)

/-- Soundness of a jet over a box. -/
def JtOk (n : ℕ) (B : List I) (e : Ex) (J : Jt) : Prop :=
  (∀ p, inBox n B p → mem (ev e p) J.v) ∧
  (∀ p q, inBox n B p → inBox n B q → ∀ i < n, mem (sl e p q i) (gV J.s i)) ∧
  (∀ p p' q, inBox n B p → inBox n B p' → inBox n B q → ∀ i < n, ∀ j < n,
    mem (U e p p' q i j) (gM J.u i j))

lemma mem_avg {x y : ℝ} {a : I} (hx : mem x a) (hy : mem y a) : mem ((x + y) / 2) (half (add a a)) :=
  mem_half (mem_add hx hy)

theorem jet_sound (n : ℕ) (B : List I) : ∀ e : Ex, wf n e → JtOk n B e (jet n B e)
  | .var j, h => by
      refine ⟨fun p hp => hp j h, fun p q _ _ i hi => ?_, fun p p' q _ _ _ i hi k hk => ?_⟩
      · simp only [jet, sl, gV_rng n _ hi]
        split_ifs
        · simpa using mem_constZ 1
        · exact mem_zI
      · simp only [jet, U, gM_rng n (fun _ _ => zI) hi hk]; exact mem_zI
  | .cst c, _ => by
      refine ⟨fun p _ => mem_constZ c, fun p q _ _ i hi => ?_, fun p p' q _ _ _ i hi k hk => ?_⟩
      · simp only [jet, sl, gV_rng n _ hi]; exact mem_zI
      · simp only [jet, U, gM_rng n (fun _ _ => zI) hi hk]; exact mem_zI
  | .add a b, h => by
      obtain ⟨a1, a2, a3⟩ := jet_sound n B a h.1
      obtain ⟨b1, b2, b3⟩ := jet_sound n B b h.2
      refine ⟨fun p hp => mem_add (a1 p hp) (b1 p hp), fun p q hp hq i hi => ?_,
        fun p p' q hp hp' hq i hi k hk => ?_⟩
      · simp only [jet, jadd, sl, gV_rng n _ hi]; exact mem_add (a2 p q hp hq i hi) (b2 p q hp hq i hi)
      · simp only [jet, jadd, U, gM_rng n (fun i j => add (gM (jet n B a).u i j) (gM (jet n B b).u i j)) hi hk]
        exact mem_add (a3 p p' q hp hp' hq i hi k hk) (b3 p p' q hp hp' hq i hi k hk)
  | .sub a b, h => by
      obtain ⟨a1, a2, a3⟩ := jet_sound n B a h.1
      obtain ⟨b1, b2, b3⟩ := jet_sound n B b h.2
      refine ⟨fun p hp => mem_sub (a1 p hp) (b1 p hp), fun p q hp hq i hi => ?_,
        fun p p' q hp hp' hq i hi k hk => ?_⟩
      · simp only [jet, jsub, sl, gV_rng n _ hi]; exact mem_sub (a2 p q hp hq i hi) (b2 p q hp hq i hi)
      · simp only [jet, jsub, U, gM_rng n (fun i j => sub (gM (jet n B a).u i j) (gM (jet n B b).u i j)) hi hk]
        exact mem_sub (a3 p p' q hp hp' hq i hi k hk) (b3 p p' q hp hp' hq i hi k hk)
  | .mul a b, h => by
      obtain ⟨a1, a2, a3⟩ := jet_sound n B a h.1
      obtain ⟨b1, b2, b3⟩ := jet_sound n B b h.2
      refine ⟨fun p hp => mem_mul (a1 p hp) (b1 p hp), fun p q hp hq i hi => ?_,
        fun p p' q hp hp' hq i hi k hk => ?_⟩
      · simp only [jet, jmul, sl]
        rw [gV_rng n _ hi]
        exact mem_add (mem_mul (mem_avg (a1 p hp) (a1 q hq)) (b2 p q hp hq i hi))
          (mem_mul (mem_avg (b1 p hp) (b1 q hq)) (a2 p q hp hq i hi))
      · simp only [jet, jmul, U]
        rw [gM_rng n _ hi hk]
        exact mem_add (mem_add (mem_mul (mem_avg (a1 p hp) (a1 q hq)) (b3 p p' q hp hp' hq i hi k hk))
            (mem_mul (b2 p' q hp' hq i hi) (mem_half (a2 p p' hp hp' k hk))))
          (mem_add (mem_mul (mem_avg (b1 p hp) (b1 q hq)) (a3 p p' q hp hp' hq i hi k hk))
            (mem_mul (a2 p' q hp' hq i hi) (mem_half (b2 p p' hp hp' k hk))))

end Kz
end N19Opt
end SphereTriangles
