/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Geom.EulerLink
import N5Pilot.PolyArith
/-!
# Incidence reduction, quantitative part: the 24 non-touching edge functions

At each of the 12 incidences k (vertex p of triangle i on the great circle of edge a of triangle j), the two other
edges e = a+1, a+2 (mod 3) of triangle j give edge functions `(R_j n_e) · (R_i v_p)` with the same outward-normal
convention `n_e = σ (V_{j,e} × V_{j,e+1})`. Edge entry m = 2k + 0 (e = a+1) or 2k + 1 (e = a+2).
If all three edge functions of triangle j at the vertex are < 0, the vertex lies in the open cone of triangle j.
-/
namespace N5Pilot.Geom
open N5Pilot

def edgeTab : List (ℕ × ℕ × ℕ × ℕ × ℤ) := [(0, 0, 2, 1, -1), (0, 0, 2, 2, -1), (0, 1, 3, 1, -1), (0, 1, 3, 2, -1), (0, 2, 4, 1, -1), (0, 2, 4, 2, -1), (1, 0, 2, 0, -1), (1, 0, 2, 1, -1), (1, 2, 3, 0, -1), (1, 2, 3, 1, -1), (1, 1, 4, 0, -1), (1, 1, 4, 1, -1), (2, 1, 0, 0, -1), (2, 1, 0, 1, -1), (2, 2, 1, 1, -1), (2, 2, 1, 2, -1), (3, 1, 0, 1, -1), (3, 1, 0, 2, -1), (3, 2, 1, 0, -1), (3, 2, 1, 1, -1), (4, 1, 0, 2, -1), (4, 1, 0, 0, -1), (4, 2, 1, 2, -1), (4, 2, 1, 0, -1)]

/-! numeral-indexed `getD` reductions (12..23) -/
lemma getD_12 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 12 d = xs.getD 11 d := rfl
lemma getD_13 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 13 d = xs.getD 12 d := rfl
lemma getD_14 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 14 d = xs.getD 13 d := rfl
lemma getD_15 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 15 d = xs.getD 14 d := rfl
lemma getD_16 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 16 d = xs.getD 15 d := rfl
lemma getD_17 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 17 d = xs.getD 16 d := rfl
lemma getD_18 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 18 d = xs.getD 17 d := rfl
lemma getD_19 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 19 d = xs.getD 18 d := rfl
lemma getD_20 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 20 d = xs.getD 19 d := rfl
lemma getD_21 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 21 d = xs.getD 20 d := rfl
lemma getD_22 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 22 d = xs.getD 21 d := rfl
lemma getD_23 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 23 d = xs.getD 22 d := rfl

section generic
variable {α : Type} (o : Ops α)
/-- generic scaled numerator for an entry `(i, p, j, e, σ)` -/
def Ht (w : α) (Z : ℕ → α) (t : ℕ × ℕ × ℕ × ℕ × ℤ) : α :=
  match t with
  | (i, p, j, e, σ) =>
    gdot o (gcnum o w (grv o Z j) (gsmul o (o.K σ 0) (gcross o (gvert o j e) (gvert o j ((e + 1) % 3)))))
      (gcnum o w (grv o Z i) (gvert o i p))
end generic

def ExE (m : ℕ) : Ex :=
  Ht opsS (.cst 20000 0) (fun i => emul (.cst (rhoNum.getD i 10000) 0) (.var i)) (edgeTab.getD m (0, 0, 0, 0, 0))

noncomputable section
lemma Ht_ev (y : ℕ → ℝ) (w : Ex) (Z : ℕ → Ex) (t : ℕ × ℕ × ℕ × ℕ × ℤ) :
    (Ht opsS w Z t).ev y = Ht opsR (w.ev y) (fun i => (Z i).ev y) t := by
  unfold Ht
  rcases t with ⟨i, p, j, a, σ⟩
  simp only []
  rw [gdot_ev, gcnum_ev, gcnum_ev, gsmul_ev, gcross_ev, grv_ev, grv_ev, gvert_ev, gvert_ev, gvert_ev, evS_K]
lemma ExE_ev (y : ℕ → ℝ) (m : ℕ) :
    (ExE m).ev y = Ht opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) (edgeTab.getD m (0, 0, 0, 0, 0)) := by
  unfold ExE; rw [Ht_ev]; simp only [ev_emul, Ex.ev]

def edg (m : ℕ) : ℕ × ℕ × ℕ × ℕ × ℤ := edgeTab.getD m (0, 0, 0, 0, 0)
def nrmT (m : ℕ) : V3 ℝ := match edg m with
  | (_, _, j, e, σ) => smul σ (cross (vtx j e) (vtx j ((e + 1) % 3)))
/-- edge function m in Cayley coordinates -/
def edgeF (m : ℕ) (z : ℕ → ℝ) : ℝ := match edg m with
  | (i, p, j, _, _) => dot (rotC (rvec j z) (nrmT m)) (rotC (rvec i z) (vtx i p))
def edgeNum (m : ℕ) (z : ℕ → ℝ) : ℝ := match edg m with
  | (i, p, j, _, _) => dot (cayleyNum (rvec j z) (nrmT m)) (cayleyNum (rvec i z) (vtx i p))
/-- edge function m in the n5_local Euler coordinates -/
def edgeEuler (m : ℕ) (x : ℕ → ℝ) : ℝ := match edg m with
  | (i, p, j, _, _) => dot (poseR j x (nrmT m)) (poseR i x (vtx i p))

lemma edgeF_neg_iff (m : ℕ) (z : ℕ → ℝ) : edgeF m z < 0 ↔ edgeNum m z < 0 := by
  unfold edgeF edgeNum
  rcases edg m with ⟨i, p, j, a, σ⟩
  have h1 : 0 < 1 + dot (rvec i z) (rvec i z) := by linarith [dot_self_nonneg (rvec i z)]
  have h2 : 0 < 1 + dot (rvec j z) (rvec j z) := by linarith [dot_self_nonneg (rvec j z)]
  simp only [rotC, dot_smul_smul]
  have hp : 0 < (1 + dot (rvec j z) (rvec j z))⁻¹ * (1 + dot (rvec i z) (rvec i z))⁻¹ := by positivity
  constructor
  · intro h; by_contra h'; have h'' := not_lt.mp h'; nlinarith
  · intro h; nlinarith

lemma edge_euler (m : ℕ) (hm : m < 24) (x : ℕ → ℝ) (hx : AngOK x) : edgeF m (zE x) = edgeEuler m x := by
  have hi : ∀ m < 24, (edg m).1 ≤ 4 ∧ (edg m).2.2.1 ≤ 4 := by
    intro m hm; interval_cases m <;> simp [edg, edgeTab]
  unfold edgeF edgeEuler
  obtain ⟨h1, h2⟩ := hi m hm
  rcases e : edg m with ⟨i, p, j, a, σ⟩
  rw [e] at h1 h2
  simp only at h1 h2 ⊢
  rw [rotC_pose j h2 x hx, rotC_pose i h1 x hx]

/-! ### negativity test on [-1,1]^12: constant term + Σ over other terms of an upper bound, where a monomial with all
exponents even lies in [0,1] (so it contributes at most max(coefficient, 0)) and any other monomial lies in [-1,1]
(contributing at most |coefficient|). √3 is bounded by 1.73205080 ≤ √3 ≤ 1.73205081. All values scaled by 10^8. -/
def allEven : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, c => decide ((c % 8) % 2 = 0) && allEven n (c / 8)
def valUB (a b : ℤ) : ℤ := 100000000 * a + (if 0 ≤ b then 173205081 * b else 173205080 * b)
def termUB (x : ℕ × ℤ × ℤ) : ℤ :=
  if x.1 = 0 then valUB x.2.1 x.2.2
  else if allEven 12 x.1 = true then max (valUB x.2.1 x.2.2) 0
  else 100000000 * |x.2.1| + 173205081 * |x.2.2|
def negChk (p : Poly) : Bool := decide ((p.map termUB).sum < 0)

lemma s3_le : s3 ≤ 173205081 / 100000000 := by nlinarith [s3_sq, s3_nonneg]
lemma s3_ge : 173205080 / 100000000 ≤ s3 := by nlinarith [s3_sq, s3_nonneg]

lemma monD_abs_le : ∀ (n c : ℕ) (y : ℕ → ℝ), (∀ i < n, |y i| ≤ 1) → |monD n c y| ≤ 1 := by
  intro n; induction n with
  | zero => intro c y _; simp [monD]
  | succ n ih =>
    intro c y hy
    simp only [monD, abs_mul, abs_pow]
    have h0 : |y 0| ≤ 1 := hy 0 (by omega)
    have h1 := ih (c / 8) (sh y) (fun i hi => by simpa [sh] using hy (i + 1) (by omega))
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) h0) (abs_nonneg _) h1

lemma monD_nonneg_even : ∀ (n c : ℕ) (y : ℕ → ℝ), allEven n c = true → 0 ≤ monD n c y := by
  intro n; induction n with
  | zero => intro c y _; simp [monD]
  | succ n ih =>
    intro c y h
    simp only [allEven, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [monD]
    have he : Even (c % 8) := Nat.even_iff.mpr h.1
    exact mul_nonneg (he.pow_nonneg _) (ih _ _ h.2)

lemma val_le (a b : ℤ) : val a b ≤ (valUB a b : ℝ) / 100000000 := by
  have hs1 := s3_le; have hs2 := s3_ge
  unfold valUB val; split_ifs with hb
  · push_cast
    have : (b : ℝ) * s3 ≤ b * (173205081 / 100000000) := mul_le_mul_of_nonneg_left hs1 (by exact_mod_cast hb)
    linarith
  · push_cast
    have hb' : (b : ℝ) < 0 := by exact_mod_cast (not_le.mp hb)
    have : (b : ℝ) * s3 ≤ b * (173205080 / 100000000) := mul_le_mul_of_nonpos_left hs2 hb'.le
    linarith

lemma term_le (x : ℕ × ℤ × ℤ) (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) :
    val x.2.1 x.2.2 * mon x.1 y ≤ (termUB x : ℝ) / 100000000 := by
  have hs1 := s3_le
  have hv := val_le x.2.1 x.2.2
  unfold termUB
  split_ifs with h0 he
  · rw [h0, mon_zero, mul_one]; exact hv
  · have hm0 := monD_nonneg_even 12 x.1 y he
    have hm1 := (abs_le.mp (monD_abs_le 12 x.1 y hy)).2
    have hmx : ((valUB x.2.1 x.2.2 : ℤ) : ℝ) ≤ ((max (valUB x.2.1 x.2.2) 0 : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
    have hmx0 : (0 : ℝ) ≤ ((max (valUB x.2.1 x.2.2) 0 : ℤ) : ℝ) := by exact_mod_cast le_max_right _ _
    unfold mon
    rcases le_total 0 (val x.2.1 x.2.2) with hp | hn
    · have : val x.2.1 x.2.2 * monD 12 x.1 y ≤ val x.2.1 x.2.2 := by nlinarith
      linarith
    · have : val x.2.1 x.2.2 * monD 12 x.1 y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn hm0
      linarith
  · have hm := monD_abs_le 12 x.1 y hy
    have hv : |val x.2.1 x.2.2| ≤ |(x.2.1 : ℝ)| + |(x.2.2 : ℝ)| * (173205081 / 100000000) := by
      unfold val
      calc |(x.2.1 : ℝ) + x.2.2 * s3| ≤ |(x.2.1 : ℝ)| + |(x.2.2 : ℝ) * s3| := abs_add_le _ _
        _ = |(x.2.1 : ℝ)| + |(x.2.2 : ℝ)| * s3 := by rw [abs_mul, abs_of_nonneg s3_nonneg]
        _ ≤ _ := by have := mul_le_mul_of_nonneg_left hs1 (abs_nonneg (x.2.2 : ℝ)); linarith
    calc val x.2.1 x.2.2 * mon x.1 y ≤ |val x.2.1 x.2.2 * mon x.1 y| := le_abs_self _
      _ = |val x.2.1 x.2.2| * |mon x.1 y| := abs_mul _ _
      _ ≤ |val x.2.1 x.2.2| * 1 := mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      _ ≤ _ := by push_cast; linarith

lemma evp_le (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : ∀ p : Poly, evp p y ≤ (((p.map termUB).sum : ℤ) : ℝ) / 100000000 := by
  intro p; induction p with
  | nil => simp
  | cons x xs ih =>
    simp only [evp_cons, List.map_cons, List.sum_cons, Int.cast_add, add_div]
    have := term_le x y hy; linarith

theorem negChk_sound (p : Poly) (h : negChk p = true) (y : ℕ → ℝ) (hy : ∀ i < 12, |y i| ≤ 1) : evp p y < 0 := by
  have h' : (p.map termUB).sum < 0 := of_decide_eq_true h
  have h'' : (((p.map termUB).sum : ℤ) : ℝ) < 0 := by exact_mod_cast h'
  have := evp_le y hy p; linarith
end

end N5Pilot.Geom
