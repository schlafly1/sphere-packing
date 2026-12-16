/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
b5, the psatz centre lemma: on the box H = [-w, w]^15 (w ≈ 2.5°), if every contact function
g_m is ≥ 0 at the body rotations x then x = 0. Certificate: with Λ = λ + K0 x > 0,
0 ≤ Σ Λ_m g_m ≤ -qf(M) x, and M is positive definite (N6.Psatz.CertChk).
-/
import N6.Psatz.CertChk
import N6.Psatz.KC3B

namespace N6.Psatz

open Real SphereTriangles Matrix N6.Exist N6.Center N6.Flex

set_option linter.concreteInstances false

/-! ### Unpacking the checks -/

theorem scal_facts : (∀ m, kwQ m < (lamQI m).1 ∧ 0 < tQ m) ∧ 0 < ndQ := by
  have h := scal_ok
  simp only [scalOK, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  exact ⟨fun m => h.1 m, h.2⟩

theorem C_dom (j : Fin 15) (x : Fin 15 → ℝ) :
    |qf (Craw j) x| ≤ gCQ j * nsq x + kCQ j * dx x ^ 2 := by
  have h := objC_ok
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  have h2 := h j
  simp only [objCOK, Bool.and_eq_true] at h2
  exact qf_dom (CrawI_mem kc3_mem j) h2.1 h2.2 x

theorem S_dom (m : Fin 18) (j : Fin 15) (x : Fin 15 → ℝ) :
    |qf (fun r s => Cm m r s j) x| ≤ gSQ m j * nsq x + kSQ m j * dx x ^ 2 := by
  have h := objS_ok
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  have h2 := h m j
  simp only [objSOK, Bool.and_eq_true] at h2
  exact qf_dom (F := SrawI m j) (fun r s => CmI_mem kc3_mem m r s j) h2.1 h2.2 x

/-- The final matrix M = Qs - Γ I - K d dᵀ. -/
noncomputable def AMg (G K : ℚ) : Matrix (Fin 15) (Fin 15) ℝ :=
  fun r s => symM Qraw r s + ((Bq G K r s : ℚ) : ℝ)

theorem symBq_symm (A : Fin 15 → Fin 15 → ℝ) (G K : ℚ) :
    (Matrix.of fun r s => symM A r s + ((Bq G K r s : ℚ) : ℝ))ᵀ =
      Matrix.of fun r s => symM A r s + ((Bq G K r s : ℚ) : ℝ) := by
  ext r s
  simp only [transpose_apply, of_apply, symM]; rw [Bq_symm]; ring

theorem AMg_symm (G K : ℚ) : (AMg G K)ᵀ = AMg G K := symBq_symm Qraw G K

theorem Bq_neg (G K : ℚ) (r s : Fin 15) :
    (-(G * (if r = s then 1 else 0)) - K * dQ r * dQ s) = Bq (-G) (-K) r s := by
  simp only [Bq]; ring

noncomputable def AM : Matrix (Fin 15) (Fin 15) ℝ := AMg (-GamQ) (-KQ)

theorem AM_symm : AMᵀ = AM := AMg_symm _ _

theorem AM_mem (r s : Fin 15) : (MI r s).Mem (AM r s) := by
  rw [MI, Bq_neg]
  exact mem_add (symI_mem QrawI_mem r s) (mem_of _)

theorem AM_pd : AM.PosDef := pd_of_check final_ok AM_symm AM_mem

theorem qf_AM (x : Fin 15 → ℝ) : qf AM x = qf Qraw x - GamQ * nsq x - KQ * dx x ^ 2 := by
  have := qf_add (symM Qraw) (fun r s => ((Bq (-GamQ) (-KQ) r s : ℚ) : ℝ)) x
  rw [qf_sym, qf_Bq] at this
  show qf (fun r s => symM Qraw r s + ((Bq (-GamQ) (-KQ) r s : ℚ) : ℝ)) x = _
  rw [this]
  push_cast; ring

/-! ### Sum manipulations -/

theorem qf_sumM (A : Fin 18 → Fin 15 → Fin 15 → ℝ) (x : Fin 15 → ℝ) :
    qf (fun r s => ∑ m, A m r s) x = ∑ m, qf (A m) x := by
  simp only [qf, Finset.sum_mul]
  have h1 : ∀ r, ∑ s, ∑ m, A m r s * x r * x s = ∑ m, ∑ s, A m r s * x r * x s :=
    fun r => Finset.sum_comm
  rw [Finset.sum_congr rfl fun r _ => h1 r]
  exact Finset.sum_comm

theorem qf_smul (c : ℝ) (A : Fin 15 → Fin 15 → ℝ) (x : Fin 15 → ℝ) :
    qf (fun r s => c * A r s) x = c * qf A x := by
  simp only [qf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

theorem qf_outer (u v : Fin 15 → ℝ) (x : Fin 15 → ℝ) :
    qf (fun r s => u r * v s) x = (∑ r, u r * x r) * ∑ s, v s * x s := by
  simp only [qf, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

theorem cubic_slices (C : Fin 15 → Fin 15 → Fin 15 → ℝ) (x : Fin 15 → ℝ) :
    ∑ r, ∑ s, ∑ t, C r s t * x r * x s * x t = ∑ t, x t * qf (fun r s => C r s t) x := by
  have h1 : ∀ r, ∑ s, ∑ t, C r s t * x r * x s * x t = ∑ t, ∑ s, C r s t * x r * x s * x t :=
    fun r => Finset.sum_comm
  rw [Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_comm]
  simp only [qf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun s _ => by ring

theorem sum_lin {ι : Type*} [Fintype ι] (a b : ι → ℝ) (N D : ℝ) :
    ∑ i, (a i * N + b i * D) = (∑ i, a i) * N + (∑ i, b i) * D := by
  rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]

/-! ### The remainder -/

noncomputable def ell (m : Fin 18) (x : Fin 15 → ℝ) : ℝ := ∑ r, (selQ m r : ℝ) * |x r|

theorem sel01 (m : Fin 18) (r : Fin 15) : (selQ m r : ℝ) = 0 ∨ (selQ m r : ℝ) = 1 := by
  unfold selQ; split_ifs <;> simp

theorem sel_nonneg (m : Fin 18) (r : Fin 15) : 0 ≤ (selQ m r : ℝ) := by
  rcases sel01 m r with h | h <;> rw [h] <;> norm_num

theorem Asel_nonneg (m : Fin 18) (u : U6) (r : Fin 15) : 0 ≤ Asel m u r := by
  rw [asel_pre]; split_ifs <;> norm_num

theorem sumA (m : Fin 18) (r : Fin 15) : ∑ u, Asel m u r = (selQ m r : ℝ) := by
  simp only [asel_pre, selQ, preF_eq]
  cases pre m r with
  | none => simp
  | some u0 => simp [Option.some.injEq]

theorem L1_le_ell (m : Fin 18) (x : Fin 15 → ℝ) :
    ∑ u, |tau6 (bc (Xof x) (incs m).2.2.1) (bc (Xof x) (incs m).1) u| ≤ ell m x := by
  calc ∑ u, |tau6 (bc (Xof x) (incs m).2.2.1) (bc (Xof x) (incs m).1) u|
      = ∑ u, |∑ r, Asel m u r * x r| := by simp only [tau6_eq]
    _ ≤ ∑ u, ∑ r, Asel m u r * |x r| := Finset.sum_le_sum fun u _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun r _ => by
          rw [abs_mul, abs_of_nonneg (Asel_nonneg m u r)]))
    _ = ∑ r, (∑ u, Asel m u r) * |x r| := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ell m x := by simp only [sumA, ell]

theorem ell_nonneg (m : Fin 18) (x : Fin 15 → ℝ) : 0 ≤ ell m x :=
  Finset.sum_nonneg fun r _ => mul_nonneg (sel_nonneg m r) (abs_nonneg _)

theorem ell_le (m : Fin 18) (x : Fin 15 → ℝ) (hx : ∀ r, |x r| ≤ (wQ : ℝ)) :
    ell m x ≤ wQ * nsQ m := by
  unfold ell nsQ; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rcases sel01 m r with h | h <;> rw [h] <;> linarith [hx r, abs_nonneg (x r)]

theorem ell_sq (m : Fin 18) (x : Fin 15 → ℝ) (ht : 0 < tQ m) (hnd : 0 < ndQ) :
    ell m x ^ 2 ≤ alQ m * nsq x + beQ m * dx x ^ 2 := by
  have ht' : (0 : ℝ) < tQ m := by exact_mod_cast ht
  have hnd' : (0 : ℝ) < ndQ := by exact_mod_cast hnd
  have hndE : (ndQ : ℝ) = ∑ r, (dQ r : ℝ) ^ 2 := by simp [ndQ]
  have hLE : (L1dQ m : ℝ) = ∑ r, (selQ m r : ℝ) * |(dQ r : ℝ)| := by simp [L1dQ]
  have hnsE : (nsQ m : ℝ) = ∑ r, (selQ m r : ℝ) := by simp [nsQ]
  obtain ⟨sc, hsc⟩ : ∃ sc : ℝ, sc = dx x / ndQ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin 15 → ℝ, e = fun r => x r - sc * dQ r := ⟨_, rfl⟩
  have h1 : ell m x ≤ |sc| * L1dQ m + ell m e := by
    rw [hLE, Finset.mul_sum, ell, ell, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have hs := sel_nonneg m r
    have : |x r| ≤ |sc| * |(dQ r : ℝ)| + |e r| := by
      calc |x r| = |sc * dQ r + e r| := by rw [he]; ring_nf
        _ ≤ |sc * dQ r| + |e r| := abs_add_le _ _
        _ = _ := by rw [abs_mul]
    calc (selQ m r : ℝ) * |x r| ≤ (selQ m r : ℝ) * (|sc| * |(dQ r : ℝ)| + |e r|) :=
          mul_le_mul_of_nonneg_left this hs
      _ = |sc| * ((selQ m r : ℝ) * |(dQ r : ℝ)|) + (selQ m r : ℝ) * |e r| := by ring
  have h2 : ell m e ^ 2 ≤ nsQ m * nsq e := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => (selQ m r : ℝ)) (fun r => |e r|)
    have hs2 : ∀ r, (selQ m r : ℝ) ^ 2 = selQ m r := fun r => by
      rcases sel01 m r with h | h <;> rw [h] <;> norm_num
    simp only [hs2, sq_abs] at this
    rw [ell, hnsE, nsq]; exact this
  have h3 : nsq e = nsq x - dx x ^ 2 / ndQ := by
    have : nsq e = nsq x - 2 * sc * dx x + sc ^ 2 * ndQ := by
      rw [hndE, he]
      simp only [nsq, dx, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [this, hsc]; field_simp; ring
  have h4 : ∀ a b : ℝ, (a + b) ^ 2 ≤ (1 + tQ m) * a ^ 2 + (1 + 1 / tQ m) * b ^ 2 := by
    intro a b
    have h0 : 0 ≤ ((tQ m : ℝ) * a - b) ^ 2 / tQ m := div_nonneg (sq_nonneg _) ht'.le
    have e : (1 + (tQ m : ℝ)) * a ^ 2 + (1 + 1 / tQ m) * b ^ 2 - (a + b) ^ 2 =
        ((tQ m : ℝ) * a - b) ^ 2 / tQ m := by field_simp; ring
    linarith
  have h5 : ell m x ^ 2 ≤ (|sc| * L1dQ m + ell m e) ^ 2 := pow_le_pow_left₀ (ell_nonneg m x) h1 2
  have h6 : (1 + 1 / (tQ m : ℝ)) * ell m e ^ 2 ≤ (1 + 1 / tQ m) * (nsQ m * nsq e) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have key := h4 (|sc| * L1dQ m) (ell m e)
  have target : (alQ m : ℝ) * nsq x + beQ m * dx x ^ 2 =
      (1 + tQ m) * (|sc| * L1dQ m) ^ 2 + (1 + 1 / (tQ m : ℝ)) * (nsQ m * nsq e) := by
    rw [h3, hsc]; simp only [alQ, beQ]; push_cast
    rw [mul_pow, sq_abs, div_pow]; field_simp; ring
  linarith

theorem c4Q_eq : (c4Q : ℝ) = 99552 / 10 ^ 5 / 24 := by simp only [c4Q]; push_cast; ring

theorem rem_le (m : Fin 18) (x : Fin 15 → ℝ) (hx : ∀ r, |x r| ≤ (wQ : ℝ)) (ht : 0 < tQ m)
    (hnd : 0 < ndQ) :
    |gm m (Xof x) - (∑ r, J1 m r * x r + qf (Hm m) x / 2 +
        (∑ j, x j * qf (fun r s => Cm m r s j) x) / 6)| ≤
      c4Q * ((wQ * nsQ m) ^ 2 * (alQ m * nsq x + beQ m * dx x ^ 2)) := by
  have h := gm_taylor m (Xof x)
  rw [gN1, gN2, gN3, cubic_slices] at h
  have hL := L1_le_ell m x
  have hL0 : 0 ≤ ∑ u, |tau6 (bc (Xof x) (incs m).2.2.1) (bc (Xof x) (incs m).1) u| :=
    Finset.sum_nonneg fun u _ => abs_nonneg _
  have hN := nNV_le (incs m).2.2.2 (incs m).2.1
  have hN0 : 0 ≤ Real.sqrt (dot (N0 (incs m).2.2.2) (N0 (incs m).2.2.2)) *
      Real.sqrt (dot (V0 (incs m).2.1) (V0 (incs m).2.1)) := by positivity
  have a1 := pow_le_pow_left₀ hL0 hL 4
  have hle := ell_le m x hx
  have hsq := ell_sq m x ht hnd
  have h0 := ell_nonneg m x
  have a2 : ell m x ^ 4 ≤ ((wQ : ℝ) * nsQ m) ^ 2 * (alQ m * nsq x + beQ m * dx x ^ 2) := by
    calc ell m x ^ 4 = ell m x ^ 2 * ell m x ^ 2 := by ring
      _ ≤ ((wQ : ℝ) * nsQ m) ^ 2 * (alQ m * nsq x + beQ m * dx x ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ h0 hle 2) hsq (sq_nonneg _) (sq_nonneg _)
  have hE : 0 ≤ ell m x ^ 4 := by positivity
  rw [c4Q_eq]
  calc _ ≤ _ := h
    _ ≤ ell m x ^ 4 * (99552 / 10 ^ 5) / 24 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul a1 hN hN0 hE
    _ ≤ _ := by
        rw [show ell m x ^ 4 * (99552 / 10 ^ 5) / 24 = 99552 / 10 ^ 5 / 24 * ell m x ^ 4 by ring]
        exact mul_le_mul_of_nonneg_left a2 (by norm_num)

/-! ### The centre lemma -/

noncomputable def kxf (x : Fin 15 → ℝ) (m : Fin 18) : ℝ := ∑ j, (K0Q m j : ℝ) * x j
noncomputable def P1f (x : Fin 15 → ℝ) (m : Fin 18) : ℝ := ∑ r, J1 m r * x r
noncomputable def P2f (x : Fin 15 → ℝ) (m : Fin 18) : ℝ := qf (Hm m) x
noncomputable def P3f (x : Fin 15 → ℝ) (m : Fin 18) : ℝ :=
  ∑ j, x j * qf (fun r s => Cm m r s j) x
noncomputable def Tf (x : Fin 15 → ℝ) (m : Fin 18) : ℝ := P1f x m + P2f x m / 2 + P3f x m / 6

theorem wQ_nonneg : (0 : ℝ) ≤ wQ := by simp only [wQ]; norm_num

theorem kx_le (x : Fin 15 → ℝ) (hx : ∀ r, |x r| ≤ (wQ : ℝ)) (m : Fin 18) : |kxf x m| ≤ kwQ m := by
  calc |kxf x m| ≤ ∑ j, |(K0Q m j : ℝ) * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(K0Q m j : ℝ)| * wQ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    _ = kwQ m := by
        simp only [kwQ, Rat.cast_mul, Rat.cast_sum, Rat.cast_abs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem Lam_pos (x : Fin 15 → ℝ) (hx : ∀ r, |x r| ≤ (wQ : ℝ)) (m : Fin 18) :
    0 < lam m + kxf x m := by
  have h1 := (lam_mem m).1
  have h2 : (kwQ m : ℝ) < (lamQI m).1 := by exact_mod_cast (scal_facts.1 m).1
  have h3 := neg_abs_le (kxf x m)
  linarith [kx_le x hx m]

theorem Lam_le (x : Fin 15 → ℝ) (hx : ∀ r, |x r| ≤ (wQ : ℝ)) (m : Fin 18) :
    lam m + kxf x m ≤ (lamF m).2 + kwQ m := by
  have h1 := (lamF_mem m).2
  linarith [le_abs_self (kxf x m), kx_le x hx m]

theorem f1_eq (x : Fin 15 → ℝ) :
    qf Qraw x = -(∑ m, kxf x m * P1f x m) - (∑ m, lam m * P2f x m) / 2 := by
  have e1 : qf Qraw x = -qf (fun r s => ∑ m, (K0Q m r : ℝ) * J1 m s) x -
      qf (fun r s => ∑ m, lam m * Hm m r s) x / 2 := by
    have : Qraw = fun r s => (-1 : ℝ) * (∑ m, (K0Q m r : ℝ) * J1 m s) +
        (-1 / 2 : ℝ) * ∑ m, lam m * Hm m r s := by
      funext r s; simp only [Qraw]; ring
    rw [this]; simp only [qf_add, qf_smul]; ring
  rw [e1, qf_sumM, qf_sumM]
  simp only [qf_outer, qf_smul, kxf, P1f, P2f]

theorem f2_eq (x : Fin 15 → ℝ) :
    ∑ j, x j * qf (Craw j) x = (∑ m, kxf x m * P2f x m) / 2 + (∑ m, lam m * P3f x m) / 6 := by
  have e2 : ∀ j, qf (Craw j) x = (∑ m, (K0Q m j : ℝ) * P2f x m) / 2 +
      (∑ m, lam m * qf (fun r s => Cm m r s j) x) / 6 := by
    intro j
    have : qf (Craw j) x = qf (fun r s => ∑ m, (K0Q m j : ℝ) * Hm m r s) x / 2 +
        qf (fun r s => ∑ m, lam m * Cm m r s j) x / 6 := by
      have h : Craw j = fun r s => (1 / 2 : ℝ) * (∑ m, (K0Q m j : ℝ) * Hm m r s) +
          (1 / 6 : ℝ) * ∑ m, lam m * Cm m r s j := by
        funext r s; simp only [Craw]; ring
      rw [h]; simp only [qf_add, qf_smul]; ring
    rw [this, qf_sumM, qf_sumM]
    simp only [qf_smul, P2f]
  simp only [e2, mul_add, Finset.sum_add_distrib]
  have g1 : ∑ j, x j * ((∑ m, (K0Q m j : ℝ) * P2f x m) / 2) = (∑ m, kxf x m * P2f x m) / 2 := by
    simp only [kxf, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
  have g2 : ∑ j, x j * ((∑ m, lam m * qf (fun r s => Cm m r s j) x) / 6) =
      (∑ m, lam m * P3f x m) / 6 := by
    simp only [P3f, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
  rw [g1, g2]

theorem expand_eq (x : Fin 15 → ℝ) :
    ∑ m, (lam m + kxf x m) * Tf x m =
      ∑ m, lam m * P1f x m + ∑ m, kxf x m * P1f x m + (∑ m, lam m * P2f x m) / 2 +
        (∑ m, kxf x m * P2f x m) / 2 + (∑ m, lam m * P3f x m) / 6 + (∑ m, kxf x m * P3f x m) / 6 := by
  simp only [Tf, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

theorem cubic_le (x : Fin 15 → ℝ) (hx : ∀ r, |x r| ≤ (wQ : ℝ)) :
    ∑ j, x j * qf (Craw j) x ≤
      (∑ j, (wQ : ℝ) * gCQ j) * nsq x + (∑ j, (wQ : ℝ) * kCQ j) * dx x ^ 2 := by
  rw [← sum_lin]
  refine Finset.sum_le_sum fun j _ => ?_
  have hq := C_dom j x
  calc x j * qf (Craw j) x ≤ |x j| * |qf (Craw j) x| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ wQ * (gCQ j * nsq x + kCQ j * dx x ^ 2) := mul_le_mul (hx j) hq (abs_nonneg _) wQ_nonneg
    _ = _ := by ring

theorem quartic_le (x : Fin 15 → ℝ) (hx : ∀ r, |x r| ≤ (wQ : ℝ)) :
    (∑ m, kxf x m * P3f x m) / 6 ≤
      (∑ m, ∑ j, (kwQ m : ℝ) * wQ / 6 * gSQ m j) * nsq x +
        (∑ m, ∑ j, (kwQ m : ℝ) * wQ / 6 * kSQ m j) * dx x ^ 2 := by
  rw [Finset.sum_div, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [← sum_lin]
  have hP : |P3f x m| ≤ ∑ j, (wQ : ℝ) * (gSQ m j * nsq x + kSQ m j * dx x ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]; exact mul_le_mul (hx j) (S_dom m j x) (abs_nonneg _) wQ_nonneg
  have hk := kx_le x hx m
  calc kxf x m * P3f x m / 6 ≤ |kxf x m| * |P3f x m| / 6 := by
        rw [← abs_mul]; exact div_le_div_of_nonneg_right (le_abs_self _) (by norm_num)
    _ ≤ kwQ m * (∑ j, (wQ : ℝ) * (gSQ m j * nsq x + kSQ m j * dx x ^ 2)) / 6 :=
        div_le_div_of_nonneg_right (mul_le_mul hk hP (abs_nonneg _) ((abs_nonneg _).trans hk))
          (by norm_num)
    _ = _ := by rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring

theorem rems_le (x : Fin 15 → ℝ) (hx : ∀ r, |x r| ≤ (wQ : ℝ)) :
    ∑ m, (lam m + kxf x m) * (gm m (Xof x) - Tf x m) ≤
      (∑ m, (omQ m : ℝ) * alQ m) * nsq x + (∑ m, (omQ m : ℝ) * beQ m) * dx x ^ 2 := by
  rw [← sum_lin]
  refine Finset.sum_le_sum fun m _ => ?_
  have hp := Lam_pos x hx m
  have hl := Lam_le x hx m
  have hr : |gm m (Xof x) - Tf x m| ≤
      c4Q * ((wQ * nsQ m) ^ 2 * (alQ m * nsq x + beQ m * dx x ^ 2)) :=
    rem_le m x hx (scal_facts.1 m).2 scal_facts.2
  calc (lam m + kxf x m) * (gm m (Xof x) - Tf x m)
      ≤ (lam m + kxf x m) * |gm m (Xof x) - Tf x m| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hp.le
    _ ≤ ((lamF m).2 + kwQ m) * (c4Q * ((wQ * nsQ m) ^ 2 * (alQ m * nsq x + beQ m * dx x ^ 2))) :=
        mul_le_mul hl hr (abs_nonneg _) (hp.le.trans hl)
    _ = _ := by simp only [omQ, Rat.cast_mul, Rat.cast_add, Rat.cast_pow]; ring

theorem GamQ_eq : (GamQ : ℝ) = (∑ j, (wQ : ℝ) * gCQ j) +
    (∑ m, ∑ j, (kwQ m : ℝ) * wQ / 6 * gSQ m j) + ∑ m, (omQ m : ℝ) * alQ m := by
  simp only [GamQ, Rat.cast_add, Rat.cast_mul, Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat,
    Finset.mul_sum]

theorem KQ_eq : (KQ : ℝ) = (∑ j, (wQ : ℝ) * kCQ j) +
    (∑ m, ∑ j, (kwQ m : ℝ) * wQ / 6 * kSQ m j) + ∑ m, (omQ m : ℝ) * beQ m := by
  simp only [KQ, Rat.cast_add, Rat.cast_mul, Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat,
    Finset.mul_sum]


theorem eq_zero_of_qf_nonpos {A : Matrix (Fin 15) (Fin 15) ℝ} (hA : A.PosDef) {x : Fin 15 → ℝ}
    (h : qf A x ≤ 0) : x = 0 := by
  by_contra h0
  exact absurd h (not_le.2 (qf_pos hA h0))

/-- The certificate inequality: 0 ≤ Σ Λ_m g_m ≤ -qf(M) x. -/
theorem qfAM_nonpos (x : Fin 15 → ℝ) (hxw : ∀ r, |x r| ≤ (wQ : ℝ)) (hg : ∀ m, 0 ≤ gm m (Xof x)) :
    qf AM x ≤ 0 := by
  have hF : 0 ≤ ∑ m, (lam m + kxf x m) * gm m (Xof x) :=
    Finset.sum_nonneg fun m _ => mul_nonneg (Lam_pos x hxw m).le (hg m)
  have hsplit : ∑ m, (lam m + kxf x m) * gm m (Xof x) =
      ∑ m, (lam m + kxf x m) * Tf x m + ∑ m, (lam m + kxf x m) * (gm m (Xof x) - Tf x m) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ => by ring
  have f0 : ∑ m, lam m * P1f x m = 0 := by unfold P1f; exact lam_lin x
  rw [qf_AM, GamQ_eq, KQ_eq]
  linarith [hF, hsplit, expand_eq x, f0, f1_eq x, f2_eq x, cubic_le x hxw, quartic_le x hxw,
    rems_le x hxw]

/-- **b5, psatz centre lemma.** On the box |x_r| ≤ 0.04363324 (about 2.5°), the only body
rotation vector with every contact function g_m ≥ 0 is x = 0. -/
theorem psatz_centre (x : Fin 15 → ℝ) (hx : ∀ r, |x r| ≤ 4363324 / 10 ^ 8)
    (hg : ∀ m, 0 ≤ gm m (Xof x)) : x = 0 := by
  have hxw : ∀ r, |x r| ≤ (wQ : ℝ) := by
    intro r; have := hx r; simp only [wQ]; push_cast; linarith
  exact eq_zero_of_qf_nonpos AM_pd (qfAM_nonpos x hxw hg)

end N6.Psatz
