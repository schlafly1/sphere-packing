/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
b5: the Taylor coefficients of g_m at 0 in the 15 body coordinates: J1 (= -J), Hm (Hessian) and
Cm (third-derivative tensor), each built from the word coefficients kc; and λ · J1 = 0 (from b4).
-/
import N6.Psatz.Taylor
import N6.Lambda.Lambda

namespace N6.Psatz

open Real SphereTriangles Matrix N6.Exist N6.Flex

/-- Word coefficient: -⟨R_j Lx^a Ly^b Lz^c N, R_i Lx^a' Ly^b' Lz^c' V⟩ (frames.py's term). -/
noncomputable def kc (m : Fin 18) (cj ci : Fin 3 → ℕ) : ℝ :=
  -dot (RD3 (incs m).2.2.1 *ᵥ (Lq 0 ^ cj 0 *ᵥ (Lq 1 ^ cj 1 *ᵥ (Lq 2 ^ cj 2 *ᵥ N0 (incs m).2.2.2))))
    (RD3 (incs m).1 *ᵥ (Lq 0 ^ ci 0 *ᵥ (Lq 1 ^ ci 1 *ᵥ (Lq 2 ^ ci 2 *ᵥ V0 (incs m).2.1))))

/-- Body coordinates from the 15-vector (x_{3b+q} is coordinate q of T_{b+1}). -/
def Xof (x : Fin 15 → ℝ) : Fin 5 → Fin 3 → ℝ := fun b q => x ⟨3 * b.val + q.val, by omega⟩

/-- Local coordinate u = (side, q) of incidence m, as a selection from the 15-vector. -/
def Asel (m : Fin 18) (u : Fin 2 × Fin 3) (r : Fin 15) : ℝ :=
  let k : Fin 6 := if u.1 = 0 then (incs m).2.2.1 else (incs m).1
  if k ≠ 0 ∧ r.val = 3 * (k.val - 1) + u.2.val then 1 else 0

theorem bc_sel (x : Fin 15 → ℝ) (k : Fin 6) (q : Fin 3) :
    bc (Xof x) k q = ∑ r : Fin 15, (if k ≠ 0 ∧ r.val = 3 * (k.val - 1) + q.val then 1 else 0) * x r := by
  by_cases hk : k = 0
  · subst hk; simp [bc]
  · obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 hk
    have hr : 3 * ((b.succ : Fin 6).val - 1) + q.val < 15 := by simp; omega
    rw [Finset.sum_eq_single ⟨_, hr⟩]
    · simp [bc, Xof, Fin.succ_ne_zero]
    · intro r _ hne
      simp only [ite_mul, one_mul, zero_mul]
      rw [if_neg]
      rintro ⟨_, h⟩; exact hne (Fin.ext h)
    · simp

theorem tau6_eq (m : Fin 18) (x : Fin 15 → ℝ) (u : Fin 2 × Fin 3) :
    tau6 (bc (Xof x) (incs m).2.2.1) (bc (Xof x) (incs m).1) u = ∑ r, Asel m u r * x r := by
  obtain ⟨s, q⟩ := u
  simp only [tau6, Asel]
  split_ifs with hs <;> exact bc_sel x _ q


theorem quad_expand {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ) (x : κ → ℝ)
    (K : ι → ι → ℝ) :
    ∑ u, ∑ u', (∑ r, A u r * x r) * (∑ r', A u' r' * x r') * K u u' =
      ∑ r, ∑ r', (∑ u, ∑ u', A u r * A u' r' * K u u') * x r * x r' := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun p => (p.2.2.2, p.2.2.1, p.1, p.2.1),
    fun p => (p.2.2.1, p.2.2.2, p.2.1, p.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun p => by simp; ring

theorem cubic_expand {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ) (x : κ → ℝ)
    (K : ι → ι → ι → ℝ) :
    ∑ u, ∑ u', ∑ u'', (∑ r, A u r * x r) * (∑ r', A u' r' * x r') * (∑ r'', A u'' r'' * x r'') *
        K u u' u'' =
      ∑ r, ∑ r', ∑ r'', (∑ u, ∑ u', ∑ u'', A u r * A u' r' * A u'' r'' * K u u' u'') * x r * x r' * x r'' := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun p => (p.2.2.2.2.2, p.2.2.2.2.1, p.2.2.2.1, p.1, p.2.1, p.2.2.1),
    fun q => (q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.1, q.2.1, q.1), fun _ => rfl, fun _ => rfl⟩
    _ _ fun p => by simp; ring

theorem lin_expand {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ) (x : κ → ℝ)
    (K : ι → ℝ) :
    ∑ u, (∑ r, A u r * x r) * K u = ∑ r, (∑ u, A u r * K u) * x r := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

theorem gN_at_zero (m : Fin 18) (X : Fin 5 → Fin 3 → ℝ) (n : ℕ) :
    gN m X n 0 = ∑ t : Fin n → Fin 2 × Fin 3,
      (∏ k, tau6 (bc X (incs m).2.2.1) (bc X (incs m).1) (t k)) * kc m (cnt t 0) (cnt t 1) := by
  simp only [gN, phiN, wterm, Wv_at_zero, kc, ← Finset.sum_neg_distrib, mul_neg]


abbrev U6 := Fin 2 × Fin 3

theorem sum_w1 (f : (Fin 1 → U6) → ℝ) : ∑ t, f t = ∑ u, f ![u] := by
  rw [sum_cons]; refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_unique]; congr 1

theorem sum_w2 (f : (Fin 2 → U6) → ℝ) : ∑ t, f t = ∑ u, ∑ u', f ![u, u'] := by
  rw [sum_cons]; refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_w1 (fun t => f (Fin.cons u t))]; rfl

theorem sum_w3 (f : (Fin 3 → U6) → ℝ) : ∑ t, f t = ∑ u, ∑ u', ∑ u'', f ![u, u', u''] := by
  rw [sum_cons]; refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_w2 (fun t => f (Fin.cons u t))]; rfl

noncomputable def kc1 (m : Fin 18) (u : U6) : ℝ := kc m (cnt ![u] 0) (cnt ![u] 1)
noncomputable def kc2 (m : Fin 18) (u u' : U6) : ℝ := kc m (cnt ![u, u'] 0) (cnt ![u, u'] 1)
noncomputable def kc3 (m : Fin 18) (u u' u'' : U6) : ℝ :=
  kc m (cnt ![u, u', u''] 0) (cnt ![u, u', u''] 1)

/-- Linear coefficients (g ≈ J1 x; J1 = -J). -/
noncomputable def J1 (m : Fin 18) (r : Fin 15) : ℝ := ∑ u, Asel m u r * kc1 m u
/-- Hessian of g_m (frames.py H). -/
noncomputable def Hm (m : Fin 18) (r r' : Fin 15) : ℝ :=
  ∑ u, ∑ u', Asel m u r * Asel m u' r' * kc2 m u u'
/-- Third-derivative tensor of g_m (frames.py C). -/
noncomputable def Cm (m : Fin 18) (r r' r'' : Fin 15) : ℝ :=
  ∑ u, ∑ u', ∑ u'', Asel m u r * Asel m u' r' * Asel m u'' r'' * kc3 m u u' u''

theorem gN1 (m : Fin 18) (x : Fin 15 → ℝ) : gN m (Xof x) 1 0 = ∑ r, J1 m r * x r := by
  rw [gN_at_zero, sum_w1]
  simp only [Fin.prod_univ_one, Matrix.cons_val_fin_one, tau6_eq]
  exact lin_expand (Asel m) x (kc1 m)

theorem gN2 (m : Fin 18) (x : Fin 15 → ℝ) :
    gN m (Xof x) 2 0 = ∑ r, ∑ r', Hm m r r' * x r * x r' := by
  rw [gN_at_zero, sum_w2]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    tau6_eq]
  exact quad_expand (Asel m) x (kc2 m)

theorem gN3 (m : Fin 18) (x : Fin 15 → ℝ) :
    gN m (Xof x) 3 0 = ∑ r, ∑ r', ∑ r'', Cm m r r' r'' * x r * x r' * x r'' := by
  rw [gN_at_zero, sum_w3]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, tau6_eq]
  exact cubic_expand (Asel m) x (kc3 m)

theorem cnt_one (u : U6) (b : Fin 2) : cnt ![u] b = if u.1 = b then Pi.single u.2 1 else 0 := by
  funext q; obtain ⟨s, q'⟩ := u
  by_cases h1 : s = b <;> by_cases h2 : q' = q <;> simp [cnt, h1, h2, Pi.single_apply, Prod.ext_iff] <;>
    first | (subst_vars; simp_all) | skip

theorem Lq_words_single (q : Fin 3) (v : Vec3) :
    Lq 0 ^ (Pi.single q 1 : Fin 3 → ℕ) 0 *ᵥ (Lq 1 ^ (Pi.single q 1 : Fin 3 → ℕ) 1 *ᵥ
      (Lq 2 ^ (Pi.single q 1 : Fin 3 → ℕ) 2 *ᵥ v)) = Lq q *ᵥ v := by
  fin_cases q <;> simp [Pi.single_apply]

theorem kc1_j (m : Fin 18) (q : Fin 3) :
    kc1 m (0, q) = -dot (RD3 (incs m).2.2.1 *ᵥ (Lq q *ᵥ N0 (incs m).2.2.2))
      (RD3 (incs m).1 *ᵥ V0 (incs m).2.1) := by
  simp only [kc1, kc, cnt_one, Fin.isValue, ↓reduceIte, Pi.zero_apply, pow_zero, one_mulVec,
    Lq_words_single, zero_ne_one, one_ne_zero, if_false, if_true]

theorem kc1_i (m : Fin 18) (q : Fin 3) :
    kc1 m (1, q) = -dot (RD3 (incs m).2.2.1 *ᵥ N0 (incs m).2.2.2)
      (RD3 (incs m).1 *ᵥ (Lq q *ᵥ V0 (incs m).2.1)) := by
  simp only [kc1, kc, cnt_one, Fin.isValue, ↓reduceIte, Pi.zero_apply, pow_zero, one_mulVec,
    Lq_words_single, zero_ne_one, one_ne_zero, if_false, if_true]

theorem asel_iff (k : Fin 6) (b : Fin 5) (q q' : Fin 3) :
    (k ≠ 0 ∧ 3 * b.val + q.val = 3 * (k.val - 1) + q'.val) ↔ (k = b.succ ∧ q' = q) := by
  constructor
  · rintro ⟨hk, h⟩
    have hk' : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
    have := q.isLt; have := q'.isLt
    constructor
    · ext; simp; omega
    · ext; omega
  · rintro ⟨rfl, rfl⟩; exact ⟨Fin.succ_ne_zero _, by simp⟩

theorem J1_eq (m : Fin 18) (b : Fin 5) (q : Fin 3) :
    J1 m ⟨3 * b.val + q.val, by omega⟩ = -Jb m b q := by
  simp only [J1, Fintype.sum_prod_type, Fin.sum_univ_two, Asel]
  simp only [Fin.isValue, ite_true, one_ne_zero, ite_false]
  have hs : ∀ (k : Fin 6) (f : Fin 3 → ℝ),
      ∑ q', (if k ≠ 0 ∧ 3 * b.val + q.val = 3 * (k.val - 1) + q'.val then (1 : ℝ) else 0) * f q' =
        if k = b.succ then f q else 0 := by
    intro k f
    simp only [asel_iff]
    by_cases hk : k = b.succ
    · simp [hk]
    · simp [hk]
  rw [hs, hs]
  simp only [kc1_j, kc1_i, Jb, Jf]
  by_cases hj : (incs m).2.2.1 = b.succ <;> by_cases hi : (incs m).1 = b.succ
  · exact absurd (hi.trans hj.symm) (incs_ne m)
  all_goals simp only [hj, hi, eq_comm (a := b.succ), if_true, if_false]
  all_goals ring1

/-- The linear term vanishes against λ (b4). -/
theorem lam_lin (x : Fin 15 → ℝ) : ∑ m, lam m * ∑ r, J1 m r * x r = 0 := by
  have key : ∀ r : Fin 15, ∑ m, lam m * J1 m r = 0 := by
    intro r
    obtain ⟨b, q, hbq⟩ : ∃ (b : Fin 5) (q : Fin 3), r = ⟨3 * b.val + q.val, by omega⟩ :=
      ⟨⟨r.val / 3, by omega⟩, ⟨r.val % 3, by omega⟩, by ext; simp; omega⟩
    subst hbq
    have h1 : ∑ m, lam m * J1 m ⟨3 * b.val + q.val, by omega⟩ = -∑ m, Jb m b q * lam m := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [J1_eq]; ring
    rw [h1, lam_ker b q, neg_zero]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  have := key r
  calc ∑ m, lam m * (J1 m r * x r) = (∑ m, lam m * J1 m r) * x r := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => by ring
    _ = 0 := by rw [this, zero_mul]

end N6.Psatz
