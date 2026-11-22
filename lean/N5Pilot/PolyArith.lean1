/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Sound
import Mathlib.Tactic.LinearCombination
/-!
# Verified polynomial arithmetic over Z[√3] (for the geometry link)

`Ex` is a syntax tree of ring expressions with Z[√3] constants; `toP` expands it into a `Poly`
(base-8 monomial codes). `toP_sound`: if all variable indices are < 12 and the syntactic degree is ≤ 7
(so monomial codes add without carries), then `evp (toP e) y = evE e y`.
`polyEq_sound`: a passing trie zero test of `p - q` gives `evp p y = evp q y` for all `y`.
-/
namespace N5Pilot

/-- product in Z[√3] -/
def qmul (x z : ℤ × ℤ) : ℤ × ℤ := (x.1 * z.1 + 3 * x.2 * z.2, x.1 * z.2 + x.2 * z.1)

def mulT (x : ℕ × ℤ × ℤ) (q : Poly) : Poly := q.map (fun z => (x.1 + z.1, qmul x.2 z.2))

def mulP : Poly → Poly → Poly
  | [], _ => []
  | x :: xs, q => mulT x q ++ mulP xs q

inductive Ex where
  | var (i : ℕ)
  | cst (a b : ℤ)
  | add (e f : Ex)
  | mul (e f : Ex)
  | neg (e : Ex)

def Ex.deg : Ex → ℕ
  | .var _ => 1
  | .cst _ _ => 0
  | .add e f => max e.deg f.deg
  | .mul e f => e.deg + f.deg
  | .neg e => e.deg

def Ex.ok : Ex → Bool
  | .var i => decide (i < 12)
  | .cst _ _ => true
  | .add e f => e.ok && f.ok
  | .mul e f => e.ok && f.ok
  | .neg e => e.ok

def Ex.toP : Ex → Poly
  | .var i => [(8 ^ i, 1, 0)]
  | .cst a b => [(0, a, b)]
  | .add e f => e.toP ++ f.toP
  | .mul e f => mulP e.toP f.toP
  | .neg e => negP e.toP

/-- `p = q` as polynomials, by the trie zero test of `p - q` -/
noncomputable def polyEq (p q : Poly) : Bool := allZero (addPoly (negP q) 1 (addPoly p 1 Tr.nil))

noncomputable section

def Ex.ev : Ex → (ℕ → ℝ) → ℝ
  | .var i, y => y i
  | .cst a b, _ => val a b
  | .add e f, y => e.ev y + f.ev y
  | .mul e f, y => e.ev y * f.ev y
  | .neg e, y => - e.ev y

lemma val_qmul (x z : ℤ × ℤ) : val (qmul x z).1 (qmul x z).2 = val x.1 x.2 * val z.1 z.2 := by
  have h := s3_sq
  simp only [qmul, val]; push_cast; linear_combination (-((x.2:ℝ) * z.2)) * h

def dsle (p : Poly) (n : ℕ) : Prop := ∀ x ∈ p, ds 12 x.1 ≤ n

lemma evp_mulT (x : ℕ × ℤ × ℤ) (y : ℕ → ℝ) : ∀ q : Poly, (∀ z ∈ q, ds 12 x.1 + ds 12 z.1 ≤ 7) →
    evp (mulT x q) y = val x.2.1 x.2.2 * mon x.1 y * evp q y := by
  intro q; induction q with
  | nil => intro _; simp [mulT]
  | cons z zs ih =>
    intro h
    have h1 := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [mulT, List.map_cons, evp_cons] at h1 ⊢
    rw [h1, val_qmul, mon_add y (h z (List.mem_cons_self ..))]; ring

lemma evp_mulP (y : ℕ → ℝ) (q : Poly) : ∀ p : Poly, (∀ x ∈ p, ∀ z ∈ q, ds 12 x.1 + ds 12 z.1 ≤ 7) →
    evp (mulP p q) y = evp p y * evp q y := by
  intro p; induction p with
  | nil => intro _; simp [mulP]
  | cons x xs ih =>
    intro h
    simp only [mulP, evp_append, evp_cons]
    rw [evp_mulT x y q (h x (List.mem_cons_self ..)), ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]; ring

lemma dsle_mulP (p q : Poly) (a b : ℕ) (hp : dsle p a) (hq : dsle q b) (hab : a + b ≤ 7) :
    dsle (mulP p q) (a + b) := by
  induction p with
  | nil => intro x hx; simp [mulP] at hx
  | cons x xs ih =>
    intro w hw
    simp only [mulP, List.mem_append] at hw
    rcases hw with hw | hw
    · simp only [mulT, List.mem_map] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      have h1 := hp x (List.mem_cons_self ..); have h2 := hq z hz
      show ds 12 (x.1 + z.1) ≤ a + b
      rw [ds_add (by omega)]; omega
    · exact ih (fun z hz => hp z (List.mem_cons_of_mem _ hz)) w hw

lemma ds_zero (m : ℕ) : ds m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ds, ih]

lemma ds_unit : ∀ (n i : ℕ), i < n → ds n (8 ^ i) = 1 := by
  intro n; induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i h
    cases i with
    | zero => simp [ds, ds_zero]
    | succ i =>
      simp only [ds]
      have h1 : 8 ^ (i + 1) % 8 = 0 := by rw [pow_succ]; simp
      have h2 : 8 ^ (i + 1) / 8 = 8 ^ i := by rw [pow_succ]; simp
      rw [h1, h2, ih i (by omega)]

lemma mon_unit (i : ℕ) (hi : i < 12) (y : ℕ → ℝ) : mon (8 ^ i) y = y i := by
  have := monD_unit 12 i 1 y hi (by norm_num)
  rw [one_mul, pow_one] at this; exact this

theorem toP_sound (y : ℕ → ℝ) : ∀ e : Ex, e.ok = true → e.deg ≤ 7 → dsle e.toP e.deg ∧ evp e.toP y = e.ev y := by
  intro e
  induction e with
  | var i =>
    intro h _
    simp only [Ex.ok, decide_eq_true_eq] at h
    refine ⟨?_, ?_⟩
    · intro x hx; simp only [Ex.toP, List.mem_singleton] at hx; subst hx; simp [Ex.deg, ds_unit 12 i h]
    · simp [Ex.toP, Ex.ev, mon_unit i h, val]
  | cst a b =>
    intro _ _
    refine ⟨?_, ?_⟩
    · intro x hx; simp only [Ex.toP, List.mem_singleton] at hx; subst hx; simp [Ex.deg, ds_zero]
    · simp [Ex.toP, Ex.ev, mon_zero]
  | add e f ihe ihf =>
    intro h hd
    simp only [Ex.ok, Bool.and_eq_true] at h
    simp only [Ex.deg] at hd
    obtain ⟨d1, v1⟩ := ihe h.1 (by omega)
    obtain ⟨d2, v2⟩ := ihf h.2 (by omega)
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Ex.toP, List.mem_append] at hx
      simp only [Ex.deg]
      rcases hx with hx | hx
      · exact le_trans (d1 x hx) (le_max_left _ _)
      · exact le_trans (d2 x hx) (le_max_right _ _)
    · simp [Ex.toP, Ex.ev, v1, v2]
  | mul e f ihe ihf =>
    intro h hd
    simp only [Ex.ok, Bool.and_eq_true] at h
    simp only [Ex.deg] at hd
    obtain ⟨d1, v1⟩ := ihe h.1 (by omega)
    obtain ⟨d2, v2⟩ := ihf h.2 (by omega)
    refine ⟨dsle_mulP _ _ _ _ d1 d2 hd, ?_⟩
    simp only [Ex.toP, Ex.ev]
    rw [evp_mulP y _ _ (fun x hx z hz => le_trans (Nat.add_le_add (d1 x hx) (d2 z hz)) hd), v1, v2]
  | neg e ihe =>
    intro h hd
    simp only [Ex.ok] at h
    simp only [Ex.deg] at hd
    obtain ⟨d1, v1⟩ := ihe h hd
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Ex.toP, negP, List.mem_map] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact d1 z hz
    · simp [Ex.toP, Ex.ev, v1]

theorem polyEq_sound (p q : Poly) (h : polyEq p q = true) (y : ℕ → ℝ) : evp p y = evp q y := by
  obtain ⟨n1, z1⟩ := allZero_sound _ h
  obtain ⟨n2, r2⟩ := addPoly_sound y _ _ n1
  obtain ⟨_, r3⟩ := addPoly_sound y _ _ n2
  have := z1 12 y
  rw [r2, r3, ev_nil, evp_negP] at this
  linarith

end

end N5Pilot
