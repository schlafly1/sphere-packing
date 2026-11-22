/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.Order.BigOperators.Group.List
import N5Pilot.Core
/-!
# Soundness of the certificate checker (generic, reused by every slab)

Semantics: a pair `(a, b)` of integers denotes `a + b * √3 ∈ ℝ`; a monomial code `c` (base-8 digits)
denotes `∏ y_i ^ digit_i(c)`; a `Poly` denotes the sum of its terms.  Main results:
* `upd_sound`, `allZero_sound`: the trie accumulates exactly the sum of the inserted terms;
* `addRows_sound`: a block adds `p(y) * N`, where `N = ‖Σ_i m_i L_i‖² ≥ 0` (Gram matrix `L Lᵀ`);
* `dd_nonneg`: a diagonally dominant correction matrix (exact Q(√3) sign test) gives a form `≥ 0`;
* `part_sound`: `checkPart … inH outH = true`, `degOK … = true` and `p_B(y) ≥ 0` for all blocks imply
  `evp inH y ≤ evp outH y`.
-/
namespace N5Pilot

noncomputable section

/-! ### Q(√3) values -/

def s3 : ℝ := Real.sqrt 3
lemma s3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma s3_nonneg : 0 ≤ s3 := Real.sqrt_nonneg _

def val (a b : ℤ) : ℝ := (a : ℝ) + (b : ℝ) * s3

lemma val_add (a b c e : ℤ) : val (a + c) (b + e) = val a b + val c e := by
  simp [val]; ring
lemma val_smul (c a b : ℤ) : val (c * a) (c * b) = (c : ℝ) * val a b := by
  simp [val]; ring
lemma val_neg (a b : ℤ) : val (-a) (-b) = - val a b := by simp [val]; ring
lemma val_sub (a b c e : ℤ) : val (a - c) (b - e) = val a b - val c e := by simp [val]; ring
lemma val_zero : val 0 0 = 0 := by simp [val]

lemma sqrt3_le (a b : ℝ) (h : 3 * b * b ≤ a * a) : s3 * |b| ≤ |a| := by
  have e : s3 * |b| = Real.sqrt (3 * b ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]; rfl
  rw [e, ← Real.sqrt_sq_eq_abs a]; exact Real.sqrt_le_sqrt (by nlinarith)

lemma le_sqrt3 (a b : ℝ) (h : a * a ≤ 3 * b * b) : |a| ≤ s3 * |b| := by
  have e : s3 * |b| = Real.sqrt (3 * b ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]; rfl
  rw [e, ← Real.sqrt_sq_eq_abs a]; exact Real.sqrt_le_sqrt (by nlinarith)

lemma sqrt3_lt (a b : ℝ) (h : a * a < 3 * b * b) : |a| < s3 * |b| := by
  have e : s3 * |b| = Real.sqrt (3 * b ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]; rfl
  rw [e, ← Real.sqrt_sq_eq_abs a]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)

lemma lt_sqrt3 (a b : ℝ) (h : 3 * b * b < a * a) : s3 * |b| < |a| := by
  have e : s3 * |b| = Real.sqrt (3 * b ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]; rfl
  rw [e, ← Real.sqrt_sq_eq_abs a]; exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

lemma nonneg3_sound {a b : ℤ} (h : nonneg3 a b = true) : 0 ≤ val a b := by
  have h0 := s3_nonneg
  unfold val
  by_cases ha : 0 ≤ a
  · have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
    by_cases hb : 0 ≤ b
    · have : (0:ℝ) ≤ b := by exact_mod_cast hb
      positivity
    · have h' : 3 * b * b ≤ a * a := by simpa [nonneg3, ha, hb] using h
      have hb' : (b:ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hb)
      have := sqrt3_le (a:ℝ) b (by exact_mod_cast h')
      rw [abs_of_neg hb', abs_of_nonneg ha'] at this; linarith
  · have ha' : (a:ℝ) < 0 := by exact_mod_cast (lt_of_not_ge ha)
    by_cases hb : 0 ≤ b
    · have h' : a * a ≤ 3 * b * b := by simpa [nonneg3, ha, hb] using h
      have hb' : (0:ℝ) ≤ b := by exact_mod_cast hb
      have := le_sqrt3 (a:ℝ) b (by exact_mod_cast h')
      rw [abs_of_nonneg hb', abs_of_neg ha'] at this; linarith
    · simp [nonneg3, ha, hb] at h

lemma nonneg3_false {a b : ℤ} (h : nonneg3 a b = false) : val a b < 0 := by
  have h0 := s3_nonneg
  unfold val
  by_cases ha : 0 ≤ a
  · have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
    by_cases hb : 0 ≤ b
    · simp [nonneg3, ha, hb] at h
    · have h' : ¬ (3 * b * b ≤ a * a) := by simpa [nonneg3, ha, hb] using h
      have hb' : (b:ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hb)
      have := sqrt3_lt (a:ℝ) b (by exact_mod_cast (lt_of_not_ge h'))
      rw [abs_of_neg hb', abs_of_nonneg ha'] at this; linarith
  · have ha' : (a:ℝ) < 0 := by exact_mod_cast (lt_of_not_ge ha)
    by_cases hb : 0 ≤ b
    · have h' : ¬ (a * a ≤ 3 * b * b) := by simpa [nonneg3, ha, hb] using h
      have hb' : (0:ℝ) ≤ b := by exact_mod_cast hb
      have := lt_sqrt3 (a:ℝ) b (by exact_mod_cast (lt_of_not_ge h'))
      rw [abs_of_nonneg hb', abs_of_neg ha'] at this; linarith
    · have hb' : (b:ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hb)
      nlinarith [mul_nonneg (le_of_lt (neg_pos.mpr hb')) h0]

/-- value of `abs3 x` dominates `|val x|` -/
lemma abs3_ge (x : ℤ × ℤ) : |val x.1 x.2| ≤ val (abs3 x).1 (abs3 x).2 := by
  unfold abs3
  cases h : nonneg3 x.1 x.2
  · simp only [Bool.false_eq_true, ite_false]
    have := nonneg3_false h
    rw [abs_of_neg this, val_neg]
  · simp only [ite_true]
    rw [abs_of_nonneg (nonneg3_sound h)]

lemma abs3_nonneg (x : ℤ × ℤ) : 0 ≤ val (abs3 x).1 (abs3 x).2 :=
  le_trans (abs_nonneg _) (abs3_ge x)

/-! ### Monomials -/

def sh (y : ℕ → ℝ) : ℕ → ℝ := fun i => y (i + 1)

def monD : ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0, _, _ => 1
  | n + 1, c, y => y 0 ^ (c % 8) * monD n (c / 8) (sh y)

def mon (c : ℕ) (y : ℕ → ℝ) : ℝ := monD 12 c y

lemma monD_add : ∀ (n a b : ℕ) (y : ℕ → ℝ), ds n a + ds n b ≤ 7 →
    monD n (a + b) y = monD n a y * monD n b y ∧ ds n (a + b) = ds n a + ds n b := by
  intro n
  induction n with
  | zero => intro a b y _; simp [monD, ds]
  | succ n ih =>
    intro a b y h
    simp only [ds] at h ⊢
    have h1 : (a + b) % 8 = a % 8 + b % 8 := by omega
    have h2 : (a + b) / 8 = a / 8 + b / 8 := by omega
    obtain ⟨ih1, ih2⟩ := ih (a / 8) (b / 8) (sh y) (by omega)
    refine ⟨?_, ?_⟩
    · simp only [monD, h1, h2, ih1, pow_add]; ring
    · rw [h1, h2, ih2]; ring

lemma mon_add {a b : ℕ} (y : ℕ → ℝ) (h : ds 12 a + ds 12 b ≤ 7) :
    mon (a + b) y = mon a y * mon b y := (monD_add 12 a b y h).1

lemma ds_add {a b : ℕ} (h : ds 12 a + ds 12 b ≤ 7) : ds 12 (a + b) = ds 12 a + ds 12 b :=
  (monD_add 12 a b (fun _ => 0) h).2

lemma monD_zero : ∀ (n : ℕ) (y : ℕ → ℝ), monD n 0 y = 1 := by
  intro n; induction n with
  | zero => intro y; rfl
  | succ n ih => intro y; simp [monD, ih]

lemma monD_unit : ∀ (n i e : ℕ) (y : ℕ → ℝ), i < n → e < 8 → monD n (e * 8 ^ i) y = y i ^ e := by
  intro n; induction n with
  | zero => intro i e y hi; omega
  | succ n ih =>
    intro i e y hi he
    cases i with
    | zero =>
      simp only [pow_zero, mul_one, monD]
      rw [Nat.mod_eq_of_lt he, Nat.div_eq_of_lt he, monD_zero, mul_one]
    | succ i =>
      simp only [monD]
      have h1 : e * 8 ^ (i + 1) % 8 = 0 := by rw [pow_succ]; simp [← mul_assoc]
      have h2 : e * 8 ^ (i + 1) / 8 = e * 8 ^ i := by
        rw [pow_succ, ← mul_assoc]; simp
      rw [h1, h2, ih i e (sh y) (by omega) he]; simp [sh]

lemma mon_zero (y : ℕ → ℝ) : mon 0 y = 1 := monD_zero 12 y

/-! ### Polynomials -/

def evp : Poly → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | x :: xs, y => val x.2.1 x.2.2 * mon x.1 y + evp xs y

@[simp] lemma evp_nil (y : ℕ → ℝ) : evp [] y = 0 := rfl
@[simp] lemma evp_cons (x : ℕ × ℤ × ℤ) (xs : Poly) (y : ℕ → ℝ) :
    evp (x :: xs) y = val x.2.1 x.2.2 * mon x.1 y + evp xs y := rfl
@[simp] lemma evp_append (p q : Poly) (y : ℕ → ℝ) : evp (p ++ q) y = evp p y + evp q y := by
  induction p with
  | nil => simp
  | cons x xs ih => simp [ih]; ring
@[simp] lemma evp_negP (p : Poly) (y : ℕ → ℝ) : evp (negP p) y = - evp p y := by
  induction p with
  | nil => simp [negP]
  | cons x xs ih =>
    simp only [negP, List.map_cons, evp_cons] at ih ⊢
    rw [ih, val_neg]; ring

@[simp] lemma evp_scaleP (c : ℤ) (p : Poly) (y : ℕ → ℝ) : evp (scaleP c p) y = c * evp p y := by
  induction p with
  | nil => simp [scaleP]
  | cons x xs ih =>
    simp only [scaleP, List.map_cons, evp_cons] at ih ⊢
    rw [ih, val_smul]; ring

lemma evp_pBoxG (d i : ℕ) (y : ℕ → ℝ) (hi : i < 12) :
    evp (pBoxG d i) y = (d : ℝ) * (1 - y i ^ 2) := by
  simp only [pBoxG, evp_cons, evp_nil, mon_zero]
  rw [mon, monD_unit 12 i 2 y hi (by norm_num)]
  simp [val]; ring

lemma evp_pSlabG (d k : ℕ) (s An : ℤ) (y : ℕ → ℝ) (hk : k < 12) :
    evp (pSlabG d k s An) y = - (An : ℝ) + (s : ℝ) * d * y k := by
  simp only [pSlabG, evp_cons, evp_nil, mon_zero]
  have := monD_unit 12 k 1 y hk (by norm_num)
  rw [one_mul] at this
  rw [mon, this]; simp [val]

lemma evp_pOneG (d : ℕ) (y : ℕ → ℝ) : evp (pOneG d) y = d := by
  simp [pOneG, mon_zero, val]

/-! ### The trie -/

def noBad : Tr → Prop
  | .nil => True
  | .bad => False
  | .lf _ _ => True
  | .nd c0 c1 c2 c3 c4 c5 c6 => noBad c0 ∧ noBad c1 ∧ noBad c2 ∧ noBad c3 ∧ noBad c4 ∧ noBad c5 ∧ noBad c6

def evNode (f : Tr → (ℕ → ℝ) → ℝ) (t : Tr) (y : ℕ → ℝ) : ℝ :=
  match t with
  | .nd c0 c1 c2 c3 c4 c5 c6 => f c0 (sh y) + y 0 * f c1 (sh y) + y 0 ^ 2 * f c2 (sh y)
      + y 0 ^ 3 * f c3 (sh y) + y 0 ^ 4 * f c4 (sh y) + y 0 ^ 5 * f c5 (sh y) + y 0 ^ 6 * f c6 (sh y)
  | _ => 0

def evLeaf (t : Tr) : ℝ :=
  match t with
  | .lf a b => val a b
  | _ => 0

def ev : ℕ → Tr → (ℕ → ℝ) → ℝ
  | 0, t, _ => evLeaf t
  | n + 1, t, y => evNode (ev n) t y

lemma ev_nil (n : ℕ) (y : ℕ → ℝ) : ev n .nil y = 0 := by cases n <;> rfl

lemma ev_nd (n : ℕ) (c0 c1 c2 c3 c4 c5 c6 : Tr) (y : ℕ → ℝ) :
    ev (n + 1) (.nd c0 c1 c2 c3 c4 c5 c6) y = ev n c0 (sh y) + y 0 * ev n c1 (sh y) + y 0 ^ 2 * ev n c2 (sh y)
      + y 0 ^ 3 * ev n c3 (sh y) + y 0 ^ 4 * ev n c4 (sh y) + y 0 ^ 5 * ev n c5 (sh y)
      + y 0 ^ 6 * ev n c6 (sh y) := rfl

lemma setChild_sound (n d : ℕ) (f : Tr → Tr) (c0 c1 c2 c3 c4 c5 c6 : Tr) (y : ℕ → ℝ) (u : ℝ)
    (hf : ∀ c, noBad (f c) → noBad c ∧ ev n (f c) (sh y) = ev n c (sh y) + u)
    (h : noBad (setChild d f c0 c1 c2 c3 c4 c5 c6)) :
    d < 7 ∧ noBad (.nd c0 c1 c2 c3 c4 c5 c6) ∧
      ev (n + 1) (setChild d f c0 c1 c2 c3 c4 c5 c6) y = ev (n + 1) (.nd c0 c1 c2 c3 c4 c5 c6) y + y 0 ^ d * u := by
  unfold setChild at h ⊢
  split_ifs at h ⊢ with h0 h1 h2 h3 h4 h5 h6
  · subst h0; simp only [noBad] at h ⊢; obtain ⟨hc, r⟩ := hf c0 h.1
    refine ⟨by omega, ⟨hc, h.2⟩, ?_⟩; rw [ev_nd, ev_nd, r]; ring
  · subst h1; simp only [noBad] at h ⊢; obtain ⟨hc, r⟩ := hf c1 h.2.1
    refine ⟨by omega, ⟨h.1, hc, h.2.2⟩, ?_⟩; rw [ev_nd, ev_nd, r]; ring
  · subst h2; simp only [noBad] at h ⊢; obtain ⟨hc, r⟩ := hf c2 h.2.2.1
    refine ⟨by omega, ⟨h.1, h.2.1, hc, h.2.2.2⟩, ?_⟩; rw [ev_nd, ev_nd, r]; ring
  · subst h3; simp only [noBad] at h ⊢; obtain ⟨hc, r⟩ := hf c3 h.2.2.2.1
    refine ⟨by omega, ⟨h.1, h.2.1, h.2.2.1, hc, h.2.2.2.2⟩, ?_⟩; rw [ev_nd, ev_nd, r]; ring
  · subst h4; simp only [noBad] at h ⊢; obtain ⟨hc, r⟩ := hf c4 h.2.2.2.2.1
    refine ⟨by omega, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hc, h.2.2.2.2.2⟩, ?_⟩; rw [ev_nd, ev_nd, r]; ring
  · subst h5; simp only [noBad] at h ⊢; obtain ⟨hc, r⟩ := hf c5 h.2.2.2.2.2.1
    refine ⟨by omega, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hc, h.2.2.2.2.2.2⟩, ?_⟩
    rw [ev_nd, ev_nd, r]; ring
  · subst h6; simp only [noBad] at h ⊢; obtain ⟨hc, r⟩ := hf c6 h.2.2.2.2.2.2
    refine ⟨by omega, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, hc⟩, ?_⟩
    rw [ev_nd, ev_nd, r]; ring
  · exact absurd h (by simp [noBad])

lemma updN_sound : ∀ (n : ℕ) (t : Tr) (c : ℕ) (a b : ℤ) (y : ℕ → ℝ), noBad (updN n t c a b) →
    noBad t ∧ ev n (updN n t c a b) y = ev n t y + val a b * monD n c y := by
  intro n
  induction n with
  | zero =>
    intro t c a b y h
    have e : updN 0 t c a b = if c = 0 then leafUpd t a b else .bad := rfl
    rw [e] at h ⊢
    split_ifs at h ⊢ with hc
    · cases t with
      | nil => exact ⟨trivial, by simp [leafUpd, ev, evLeaf, monD]⟩
      | bad => exact absurd h (by simp [leafUpd, noBad])
      | lf x z => exact ⟨trivial, by simp [leafUpd, ev, evLeaf, monD, val_add]⟩
      | nd c0 c1 c2 c3 c4 c5 c6 => exact absurd h (by simp [leafUpd, noBad])
    · exact absurd h (by simp [noBad])
  | succ n ih =>
    intro t c a b y h
    have hf : ∀ x, noBad (updN n x (c / 8) a b) →
        noBad x ∧ ev n (updN n x (c / 8) a b) (sh y) = ev n x (sh y) + val a b * monD n (c / 8) (sh y) :=
      fun x hx => ih x (c / 8) a b (sh y) hx
    have hm : monD (n + 1) c y = y 0 ^ (c % 8) * monD n (c / 8) (sh y) := rfl
    cases t with
    | nil =>
      have e : updN (n + 1) .nil c a b =
          setChild (c % 8) (fun x => updN n x (c / 8) a b) .nil .nil .nil .nil .nil .nil .nil := rfl
      rw [e] at h ⊢
      obtain ⟨_, _, r⟩ := setChild_sound n (c % 8) _ _ _ _ _ _ _ _ y _ hf h
      refine ⟨trivial, ?_⟩
      rw [r, hm, ev_nd]; simp only [ev_nil]; ring
    | bad => exact absurd h (by simp [updN, noBad])
    | lf x z => exact absurd h (by simp [updN, noBad])
    | nd c0 c1 c2 c3 c4 c5 c6 =>
      have e : updN (n + 1) (.nd c0 c1 c2 c3 c4 c5 c6) c a b =
          setChild (c % 8) (fun x => updN n x (c / 8) a b) c0 c1 c2 c3 c4 c5 c6 := rfl
      rw [e] at h ⊢
      obtain ⟨_, hb, r⟩ := setChild_sound n (c % 8) _ _ _ _ _ _ _ _ y _ hf h
      exact ⟨hb, by rw [r, hm]; ring⟩

lemma upd_sound (t : Tr) (c : ℕ) (a b : ℤ) (y : ℕ → ℝ) (h : noBad (upd t c a b)) :
    noBad t ∧ ev 12 (upd t c a b) y = ev 12 t y + val a b * mon c y := updN_sound 12 t c a b y h

lemma allZero_sound (t : Tr) (h : allZero t = true) : noBad t ∧ ∀ n y, ev n t y = 0 := by
  induction t with
  | nil => exact ⟨trivial, fun n y => ev_nil n y⟩
  | bad => exact absurd h (by simp [allZero])
  | lf a b =>
    have h' : (a == 0 && b == 0) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    refine ⟨trivial, fun n y => ?_⟩
    cases n <;> simp [ev, evLeaf, evNode, val]
  | nd c0 c1 c2 c3 c4 c5 c6 i0 i1 i2 i3 i4 i5 i6 =>
    have h' : (allZero c0 && allZero c1 && allZero c2 && allZero c3 && allZero c4 && allZero c5 &&
        allZero c6) = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h'
    obtain ⟨b0, z0⟩ := i0 a0; obtain ⟨b1, z1⟩ := i1 a1; obtain ⟨b2, z2⟩ := i2 a2
    obtain ⟨b3, z3⟩ := i3 a3; obtain ⟨b4, z4⟩ := i4 a4; obtain ⟨b5, z5⟩ := i5 a5
    obtain ⟨b6, z6⟩ := i6 a6
    refine ⟨⟨b0, b1, b2, b3, b4, b5, b6⟩, fun n y => ?_⟩
    cases n with
    | zero => rfl
    | succ n => rw [ev_nd]; simp [z0, z1, z2, z3, z4, z5, z6]

/-! ### Accumulating polynomials -/

lemma addP_sound (m : ℕ) (c : ℤ) (y : ℕ → ℝ) : ∀ (p : Poly), (∀ x ∈ p, ds 12 m + ds 12 x.1 ≤ 7) →
    ∀ t, noBad (addP m c p t) → noBad t ∧ ev 12 (addP m c p t) y = ev 12 t y + c * mon m y * evp p y := by
  intro p
  induction p with
  | nil => intro _ t h; exact ⟨h, by simp [addP]⟩
  | cons x xs ih =>
    intro hd t h
    have e : addP m c (x :: xs) t = addP m c xs (upd t (m + x.1) (c * x.2.1) (c * x.2.2)) := rfl
    rw [e] at h ⊢
    obtain ⟨h1, r1⟩ := ih (fun z hz => hd z (List.mem_cons_of_mem _ hz)) _ h
    obtain ⟨h2, r2⟩ := upd_sound t _ _ _ y h1
    refine ⟨h2, ?_⟩
    rw [r1, r2, val_smul, mon_add y (hd x (List.mem_cons_self ..)), evp_cons]; ring

lemma addPoly_sound (y : ℕ → ℝ) : ∀ (p : Poly) (t : Tr), noBad (addPoly p 1 t) →
    noBad t ∧ ev 12 (addPoly p 1 t) y = ev 12 t y + evp p y := by
  intro p
  induction p with
  | nil => intro t h; exact ⟨h, by simp [addPoly]⟩
  | cons x xs ih =>
    intro t h
    have e : addPoly (x :: xs) 1 t = addPoly xs 1 (upd t x.1 (1 * x.2.1) (1 * x.2.2)) := rfl
    rw [e] at h ⊢
    obtain ⟨h1, r1⟩ := ih _ h
    obtain ⟨h2, r2⟩ := upd_sound t _ _ _ y h1
    refine ⟨h2, ?_⟩
    rw [r1, r2, evp_cons]; simp only [one_mul]; ring

/-! ### Real vectors, Gram forms -/

def vadd : List ℝ → List ℝ → List ℝ
  | [], l => l
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: vadd as bs

def rdot : List ℝ → List ℝ → ℝ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => a * b + rdot as bs

def vsm (c : ℝ) (l : List ℝ) : List ℝ := l.map (c * ·)

lemma rdot_nil_right (u : List ℝ) : rdot u [] = 0 := by cases u <;> rfl

lemma rdot_comm : ∀ u v : List ℝ, rdot u v = rdot v u := by
  intro u; induction u with
  | nil => intro v; cases v <;> rfl
  | cons a as ih => intro v; cases v with
    | nil => rfl
    | cons b bs => simp only [rdot, ih]; ring

lemma rdot_vadd_left : ∀ u v w : List ℝ, rdot (vadd u v) w = rdot u w + rdot v w := by
  intro u; induction u with
  | nil => intro v w; simp [vadd, rdot]
  | cons a as ih =>
    intro v w; cases v with
    | nil => cases w <;> simp [vadd, rdot]
    | cons b bs => cases w with
      | nil => simp [vadd, rdot]
      | cons c cs => simp only [vadd, rdot, ih]; ring

lemma rdot_vsm_left (c : ℝ) : ∀ u w : List ℝ, rdot (vsm c u) w = c * rdot u w := by
  intro u; induction u with
  | nil => intro w; simp [vsm, rdot]
  | cons a as ih => intro w; cases w with
    | nil => simp [vsm, rdot]
    | cons b bs =>
      have := ih bs; simp only [vsm, List.map_cons, rdot] at this ⊢; rw [this]; ring

lemma rdot_self_nonneg : ∀ u : List ℝ, 0 ≤ rdot u u := by
  intro u; induction u with
  | nil => simp [rdot]
  | cons a as ih => simp only [rdot]; nlinarith [mul_self_nonneg a]

def cv (l : List ℤ) : List ℝ := l.map (fun x : ℤ => (x : ℝ))

lemma dot_cast : ∀ l1 l2 : List ℤ, ((dot l1 l2 : ℤ) : ℝ) = rdot (cv l1) (cv l2) := by
  intro l1; induction l1 with
  | nil => intro l2; have e : dot [] l2 = 0 := rfl; rw [e]; simp [cv, rdot]
  | cons a as ih => intro l2; cases l2 with
    | nil => have e : dot (a :: as) [] = 0 := rfl; rw [e]; simp [cv, rdot]
    | cons b bs =>
      have e : dot (a :: as) (b :: bs) = a * b + dot as bs := rfl
      rw [e]; push_cast; rw [ih]; rfl

def V (y : ℕ → ℝ) : List (ℕ × List ℤ) → List ℝ
  | [] => []
  | x :: S => vadd (vsm (mon x.1 y) (cv x.2)) (V y S)

def NN (y : ℕ → ℝ) (S : List (ℕ × List ℤ)) : ℝ := rdot (V y S) (V y S)

lemma NN_nonneg (y : ℕ → ℝ) (S : List (ℕ × List ℤ)) : 0 ≤ NN y S := rdot_self_nonneg _

lemma rdot_left_V (y : ℕ → ℝ) (A : List ℝ) (z : ℕ × List ℤ) (P : List (ℕ × List ℤ)) :
    rdot A (V y (z :: P)) = mon z.1 y * rdot A (cv z.2) + rdot A (V y P) := by
  simp only [V]; rw [rdot_comm, rdot_vadd_left, rdot_vsm_left, rdot_comm (cv z.2), rdot_comm (V y P)]

lemma prevLoop_sound (p : Poly) (bi : ℕ) (Li : List ℤ) (y : ℕ → ℝ) (M : ℕ) (hM2 : 2 * M ≤ 7)
    (hp : ∀ x ∈ p, ds 12 x.1 + 2 * M ≤ 7) (hbi : ds 12 bi ≤ M) :
    ∀ (P : List (ℕ × List ℤ)), (∀ z ∈ P, ds 12 z.1 ≤ M) → ∀ t, noBad (prevLoop p bi Li P t) →
      noBad t ∧ ev 12 (prevLoop p bi Li P t) y =
        ev 12 t y + 2 * evp p y * rdot (vsm (mon bi y) (cv Li)) (V y P) := by
  intro P
  induction P with
  | nil => intro _ t h; exact ⟨h, by simp [prevLoop, V, rdot_nil_right]⟩
  | cons z P ih =>
    intro hP t h
    have e : prevLoop p bi Li (z :: P) t = prevLoop p bi Li P (addP (bi + z.1) (2 * dot Li z.2) p t) := rfl
    rw [e] at h ⊢
    have hz := hP z (List.mem_cons_self ..)
    obtain ⟨h1, r1⟩ := ih (fun w hw => hP w (List.mem_cons_of_mem _ hw)) _ h
    have hsum : ds 12 bi + ds 12 z.1 ≤ 7 := by omega
    obtain ⟨h2, r2⟩ := addP_sound (bi + z.1) (2 * dot Li z.2) y p
      (fun x hx => by rw [ds_add hsum]; have := hp x hx; omega) t h1
    refine ⟨h2, ?_⟩
    rw [r1, r2, rdot_left_V, mon_add y hsum]
    simp only [rdot_vsm_left]
    push_cast; rw [dot_cast]; ring

lemma addRows_sound (p : Poly) (y : ℕ → ℝ) (M : ℕ) (hM2 : 2 * M ≤ 7)
    (hp : ∀ x ∈ p, ds 12 x.1 + 2 * M ≤ 7) :
    ∀ (R P : List (ℕ × List ℤ)), (∀ z ∈ R, ds 12 z.1 ≤ M) → (∀ z ∈ P, ds 12 z.1 ≤ M) →
      ∀ t, noBad (addRows p R P t) →
        noBad t ∧ ev 12 (addRows p R P t) y = ev 12 t y + evp p y * (NN y (R.reverseAux P) - NN y P) := by
  intro R
  induction R with
  | nil => intro P _ _ t h; exact ⟨h, by simp [addRows]⟩
  | cons x R ih =>
    intro P hR hP t h
    have e : addRows p (x :: R) P t =
        addRows p R (x :: P) (prevLoop p x.1 x.2 P (addP (x.1 + x.1) (dot x.2 x.2) p t)) := rfl
    rw [e] at h ⊢
    have hx := hR x (List.mem_cons_self ..)
    obtain ⟨h1, r1⟩ := ih (x :: P) (fun w hw => hR w (List.mem_cons_of_mem _ hw))
      (fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hx; exact hP w hw) _ h
    obtain ⟨h2, r2⟩ := prevLoop_sound p x.1 x.2 y M hM2 hp hx P hP _ h1
    have hsum : ds 12 x.1 + ds 12 x.1 ≤ 7 := by omega
    obtain ⟨h3, r3⟩ := addP_sound (x.1 + x.1) (dot x.2 x.2) y p
      (fun z hz => by rw [ds_add hsum]; have := hp z hz; omega) t h2
    refine ⟨h3, ?_⟩
    rw [r1, r2, r3]
    have hrev : (x :: R).reverseAux P = R.reverseAux (x :: P) := rfl
    rw [hrev]
    have hN : NN y (x :: P) = (mon x.1 y) ^ 2 * rdot (cv x.2) (cv x.2)
        + 2 * rdot (vsm (mon x.1 y) (cv x.2)) (V y P) + NN y P := by
      simp only [NN, V]
      rw [rdot_vadd_left, rdot_comm _ (vadd _ _), rdot_vadd_left, rdot_comm (V y P) (vadd _ _),
        rdot_vadd_left, rdot_vsm_left, rdot_comm _ (vsm _ _), rdot_vsm_left, rdot_comm (V y P) (vsm _ _),
        rdot_vsm_left]
      ring
    rw [hN, mon_add y hsum, dot_cast]; ring

lemma mem_zip2 : ∀ (bs : List ℕ) (Ls : List (List ℤ)) (x : ℕ × List ℤ), x ∈ zip2 bs Ls → x.1 ∈ bs := by
  intro bs; induction bs with
  | nil => intro Ls x h; simp [zip2] at h
  | cons b bs ih =>
    intro Ls x h
    cases Ls with
    | nil => simp [zip2] at h
    | cons L Lr =>
      have e : zip2 (b :: bs) (L :: Lr) = (b, L) :: zip2 bs Lr := rfl
      rw [e] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih Lr x h)

lemma ds_le_maxds : ∀ (l : List ℕ) (b : ℕ), b ∈ l → ds 12 b ≤ maxds l := by
  intro l; induction l with
  | nil => intro b h; simp at h
  | cons a l ih =>
    intro b h
    simp only [maxds, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih b h) (le_max_right _ _)

lemma blockDeg_spec {B : Block} (h : blockDeg B = true) :
    2 * maxds B.basis ≤ 7 ∧ ∀ x ∈ B.p, ds 12 x.1 + 2 * maxds B.basis ≤ 7 := by
  simp only [blockDeg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, h.2⟩

lemma addBlock_sound (B : Block) (y : ℕ → ℝ) (hB : blockDeg B = true) (hp : 0 ≤ evp B.p y) (t : Tr)
    (h : noBad (addBlock B t)) : noBad t ∧ ev 12 t y ≤ ev 12 (addBlock B t) y := by
  obtain ⟨hM2, hpd⟩ := blockDeg_spec hB
  obtain ⟨h1, r1⟩ := addRows_sound B.p y (maxds B.basis) hM2 hpd (zip2 B.basis B.L) []
    (fun z hz => ds_le_maxds _ _ (mem_zip2 _ _ _ hz)) (by simp) t h
  refine ⟨h1, ?_⟩
  have e : addBlock B t = addRows B.p (zip2 B.basis B.L) [] t := rfl
  rw [e, r1]
  have : NN y [] = 0 := by simp [NN, V, rdot]
  rw [this, sub_zero]
  nlinarith [mul_nonneg hp (NN_nonneg y ((zip2 B.basis B.L).reverseAux []))]

lemma addBlocks_sound (y : ℕ → ℝ) : ∀ (bl : List Block), (∀ B ∈ bl, blockDeg B = true) →
    (∀ B ∈ bl, 0 ≤ evp B.p y) → ∀ t, noBad (addBlocks bl t) → noBad t ∧ ev 12 t y ≤ ev 12 (addBlocks bl t) y := by
  intro bl
  induction bl with
  | nil => intro _ _ t h; exact ⟨h, le_refl _⟩
  | cons B bl ih =>
    intro hd hp t h
    have e : addBlocks (B :: bl) t = addBlocks bl (addBlock B t) := rfl
    rw [e] at h ⊢
    obtain ⟨h1, r1⟩ := ih (fun b hb => hd b (List.mem_cons_of_mem _ hb))
      (fun b hb => hp b (List.mem_cons_of_mem _ hb)) _ h
    obtain ⟨h2, r2⟩ := addBlock_sound B y (hd B (List.mem_cons_self ..)) (hp B (List.mem_cons_self ..)) t h1
    exact ⟨h2, le_trans r2 r1⟩

end

end N5Pilot
