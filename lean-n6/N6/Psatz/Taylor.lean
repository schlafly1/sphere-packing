/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
b5 (analytic core): third-order Taylor expansion of the incidence functions g_m in body coordinates,
with the fourth-order Lagrange remainder ≤ |N||V| L1⁴/24.

Along the ray s ↦ g_m(s x), the n-th derivative is a sum over words t ∈ {T_j, T_i} × {x, y, z}ⁿ of
∏ x_t · ⟨R_j W_j N, R_i W_i V⟩, where W inserts the generators next to their rotations (each derivative
of Rx(sa)Ry(sb)Rz(sc) inserts one generator of norm ≤ 1). Hence |g⁽ⁿ⁾(s)| ≤ L1ⁿ |N||V|.
-/
import N6.Flex.Dsym
import Mathlib.Analysis.Calculus.Taylor

namespace N6.Psatz

open Real SphereTriangles Matrix N6.Exist N6.Flex

/-- Rotation about coordinate axis q. -/
noncomputable def Rq (q : Fin 3) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := ![rotX t, rotY t, rotZ t] q

theorem hasDerivAt_mulVec_const (M : Matrix (Fin 3) (Fin 3) ℝ) {u : ℝ → Vec3} {u' : Vec3} {s : ℝ}
    (hu : HasDerivAt u u' s) : HasDerivAt (fun s => M *ᵥ u s) (M *ᵥ u') s := by
  rw [hasDerivAt_pi] at hu ⊢
  intro i
  simp only [mulVec, dotProduct, Fin.sum_univ_three]
  exact (((hu 0).const_mul (M i 0)).add ((hu 1).const_mul (M i 1))).add ((hu 2).const_mul (M i 2))

theorem hasDerivAt_Rq_entry (q i j : Fin 3) (τ s : ℝ) :
    HasDerivAt (fun s => Rq q (s * τ) i j) (τ * (Lq q * Rq q (s * τ)) i j) s := by
  have hc : HasDerivAt (fun s => Real.cos (s * τ)) (-Real.sin (s * τ) * τ) s := by
    simpa using ((hasDerivAt_id s).mul_const τ).cos
  have hs : HasDerivAt (fun s => Real.sin (s * τ)) (Real.cos (s * τ) * τ) s := by
    simpa using ((hasDerivAt_id s).mul_const τ).sin
  fin_cases q <;> fin_cases i <;> fin_cases j <;>
    simp [Rq, rotX, rotY, rotZ, Lq, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first
    | (convert hc using 1 <;> ring1)
    | (convert hs using 1 <;> ring1)
    | (convert hc.neg using 1 <;> ring1)
    | (convert hs.neg using 1 <;> ring1)
    | (convert hasDerivAt_const s (0 : ℝ) using 1 <;> ring1)
    | (convert hasDerivAt_const s (1 : ℝ) using 1 <;> ring1)
    | skip

theorem hasDerivAt_Rq (q : Fin 3) (τ : ℝ) {u : ℝ → Vec3} {u' : Vec3} {s : ℝ}
    (hu : HasDerivAt u u' s) :
    HasDerivAt (fun s => Rq q (s * τ) *ᵥ u s)
      (τ • (Lq q *ᵥ (Rq q (s * τ) *ᵥ u s)) + Rq q (s * τ) *ᵥ u') s := by
  rw [hasDerivAt_pi] at hu ⊢
  intro i
  have h := fun j => (hasDerivAt_Rq_entry q i j τ s).mul (hu j)
  have e : (τ • (Lq q *ᵥ (Rq q (s * τ) *ᵥ u s)) + Rq q (s * τ) *ᵥ u') i =
      ∑ j, ((τ * (Lq q * Rq q (s * τ)) i j) * u s j + Rq q (s * τ) i j * u' j) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_mulVec, mulVec, dotProduct,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  simp only [mulVec, dotProduct]
  exact HasDerivAt.sum (u := Finset.univ) fun j _ => h j

theorem Lq_comm (q : Fin 3) (t : ℝ) : Lq q * Rq q t = Rq q t * Lq q := by
  fin_cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Rq, rotX, rotY, rotZ, Lq, Matrix.mul_apply, Fin.sum_univ_three]


theorem Lq_key (q : Fin 3) (t : ℝ) (n : ℕ) (w : Vec3) :
    Lq q *ᵥ (Rq q t *ᵥ (Lq q ^ n *ᵥ w)) = Rq q t *ᵥ (Lq q ^ (n + 1) *ᵥ w) := by
  rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Lq_comm, mul_assoc, ← pow_succ']

/-- Body word Rx(sτ₀) Lx^c₀ Ry(sτ₁) Ly^c₁ Rz(sτ₂) Lz^c₂ v. -/
noncomputable def Wv (τ : Fin 3 → ℝ) (c : Fin 3 → ℕ) (s : ℝ) (v : Vec3) : Vec3 :=
  Rq 0 (s * τ 0) *ᵥ (Lq 0 ^ c 0 *ᵥ (Rq 1 (s * τ 1) *ᵥ (Lq 1 ^ c 1 *ᵥ
    (Rq 2 (s * τ 2) *ᵥ (Lq 2 ^ c 2 *ᵥ v)))))

theorem hasDerivAt_Wv (τ : Fin 3 → ℝ) (c : Fin 3 → ℕ) (s : ℝ) (v : Vec3) :
    HasDerivAt (fun s => Wv τ c s v) (∑ q, τ q • Wv τ (c + Pi.single q 1) s v) s := by
  have h2 := hasDerivAt_Rq 2 (τ 2) (hasDerivAt_const s (Lq 2 ^ c 2 *ᵥ v))
  have h1 := hasDerivAt_Rq 1 (τ 1) (hasDerivAt_mulVec_const (Lq 1 ^ c 1) h2)
  have h0 := hasDerivAt_Rq 0 (τ 0) (hasDerivAt_mulVec_const (Lq 0 ^ c 0) h1)
  refine h0.congr_deriv ?_
  simp only [mulVec_add, mulVec_smul, mulVec_zero, add_zero, Lq_key]
  simp only [Fin.sum_univ_three, Wv, Pi.add_apply, Pi.single_apply]
  simp
  abel

/-- Generator counts of a word t (side b = 0 for T_j, 1 for T_i). -/
def cnt {n : ℕ} (t : Fin n → Fin 2 × Fin 3) (b : Fin 2) (q : Fin 3) : ℕ :=
  ∑ k, if t k = (b, q) then 1 else 0

theorem cnt_cons {n : ℕ} (u : Fin 2 × Fin 3) (t : Fin n → Fin 2 × Fin 3) (b : Fin 2) :
    cnt (Fin.cons u t : Fin (n + 1) → Fin 2 × Fin 3) b =
      cnt t b + (if u.1 = b then Pi.single u.2 1 else 0) := by
  funext q
  simp only [cnt, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.add_apply]
  obtain ⟨u1, u2⟩ := u
  by_cases h1 : u1 = b <;> by_cases h2 : u2 = q <;> simp [h1, h2, Pi.single_apply, Prod.ext_iff] <;>
    first | omega | (subst_vars; simp_all) | skip


theorem hasDerivAt_dot {a b : ℝ → Vec3} {a' b' : Vec3} {s : ℝ} (ha : HasDerivAt a a' s)
    (hb : HasDerivAt b b' s) :
    HasDerivAt (fun s => dot (a s) (b s)) (dot a' (b s) + dot (a s) b') s := by
  rw [hasDerivAt_pi] at ha hb
  have := (((ha 0).mul (hb 0)).add ((ha 1).mul (hb 1))).add ((ha 2).mul (hb 2))
  refine this.congr_deriv ?_
  simp only [dot]; ring

theorem dot_sum_left {ι : Type*} (S : Finset ι) (f : ι → Vec3) (w : Vec3) :
    dot (∑ i ∈ S, f i) w = ∑ i ∈ S, dot (f i) w := by
  simp only [dot, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_add_distrib]

theorem dot_sum_right {ι : Type*} (S : Finset ι) (f : ι → Vec3) (w : Vec3) :
    dot w (∑ i ∈ S, f i) = ∑ i ∈ S, dot w (f i) := by
  simp only [dot, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem dot_smul_left (r : ℝ) (u w : Vec3) : dot (r • u) w = r * dot u w := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

theorem dot_smul_right (r : ℝ) (u w : Vec3) : dot w (r • u) = r * dot w u := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

/-- Coordinates of the two bodies of an incidence: side 0 is T_j, side 1 is T_i. -/
def tau6 (τj τi : Fin 3 → ℝ) (u : Fin 2 × Fin 3) : ℝ := if u.1 = 0 then τj u.2 else τi u.2

/-- One word term of the ray derivatives. -/
noncomputable def wterm (Mj Mi : Matrix (Fin 3) (Fin 3) ℝ) (τj τi : Fin 3 → ℝ) (N V : Vec3) {n : ℕ}
    (t : Fin n → Fin 2 × Fin 3) (s : ℝ) : ℝ :=
  dot (Mj *ᵥ Wv τj (cnt t 0) s N) (Mi *ᵥ Wv τi (cnt t 1) s V)

/-- n-th derivative along the ray s ↦ g(s x) of g = -⟨Mj E(x_j) N, Mi E(x_i) V⟩. -/
noncomputable def phiN (Mj Mi : Matrix (Fin 3) (Fin 3) ℝ) (τj τi : Fin 3 → ℝ) (N V : Vec3)
    (n : ℕ) (s : ℝ) : ℝ :=
  -∑ t : Fin n → Fin 2 × Fin 3, (∏ k, tau6 τj τi (t k)) * wterm Mj Mi τj τi N V t s

theorem hasDerivAt_wterm (Mj Mi : Matrix (Fin 3) (Fin 3) ℝ) (τj τi : Fin 3 → ℝ) (N V : Vec3) {n : ℕ}
    (t : Fin n → Fin 2 × Fin 3) (s : ℝ) :
    HasDerivAt (wterm Mj Mi τj τi N V t)
      (∑ u, tau6 τj τi u * wterm Mj Mi τj τi N V (Fin.cons u t : Fin (n + 1) → _) s) s := by
  have h := hasDerivAt_dot (hasDerivAt_mulVec_const Mj (hasDerivAt_Wv τj (cnt t 0) s N))
    (hasDerivAt_mulVec_const Mi (hasDerivAt_Wv τi (cnt t 1) s V))
  refine h.congr_deriv ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [wterm, cnt_cons, tau6, mulVec_sum, mulVec_smul, dot_sum_left, dot_sum_right,
    dot_smul_left, dot_smul_right]
  simp

theorem sum_cons {n : ℕ} (f : (Fin (n + 1) → Fin 2 × Fin 3) → ℝ) :
    ∑ t, f t = ∑ u, ∑ t : Fin n → Fin 2 × Fin 3, f (Fin.cons u t) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 2 × Fin 3) _ _ (fun _ => rfl)).symm

theorem hasDerivAt_phiN (Mj Mi : Matrix (Fin 3) (Fin 3) ℝ) (τj τi : Fin 3 → ℝ) (N V : Vec3)
    (n : ℕ) (s : ℝ) :
    HasDerivAt (phiN Mj Mi τj τi N V n) (phiN Mj Mi τj τi N V (n + 1) s) s := by
  have h := (HasDerivAt.sum (u := Finset.univ) fun (t : Fin n → Fin 2 × Fin 3) _ =>
    (hasDerivAt_wterm Mj Mi τj τi N V t s).const_mul (∏ k, tau6 τj τi (t k))).neg
  have e : phiN Mj Mi τj τi N V n =
      -∑ (t : Fin n → Fin 2 × Fin 3), fun y => (∏ k, tau6 τj τi (t k)) * wterm Mj Mi τj τi N V t y := by
    funext y; simp [phiN]
  rw [e]
  refine h.congr_deriv ?_
  · rw [phiN, sum_cons]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum]
    rw [neg_inj, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => by ring


/-! ### Third-order Taylor with Lagrange remainder from a derivative chain -/

theorem taylor3 (φ : ℕ → ℝ → ℝ) (hφ : ∀ n s, HasDerivAt (φ n) (φ (n + 1) s) s) (M : ℝ)
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, |φ 4 s| ≤ M) :
    |φ 0 1 - (φ 0 0 + φ 1 0 + φ 2 0 / 2 + φ 3 0 / 6)| ≤ M / 24 := by
  have hit : ∀ k, iteratedDeriv k (φ 0) = φ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [iteratedDeriv_succ, ih]; funext s; exact (hφ k s).deriv
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ 0) :=
    contDiff_of_differentiable_iteratedDeriv fun m _ => by
      rw [hit]; exact fun s => (hφ m s).differentiableAt
  have hU : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hw : ∀ k, ∀ y ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin k (φ 0) (Set.uIcc 0 1) y = φ k y := by
    intro k y hy
    rw [hU, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hcd.contDiffAt.of_le (by exact_mod_cast le_top)) hy, hit]
  obtain ⟨x', hx', hT⟩ := taylor_mean_remainder_lagrange (f := φ 0) (x₀ := 0) (x := 1) (n := 3)
    zero_ne_one (hcd.contDiffOn.of_le (WithTop.coe_le_coe.2 (le_top : ((3 : ℕ) : ℕ∞) ≤ ⊤))) (by
      intro y hy
      have hy' : y ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIoo_of_le zero_le_one] at hy; exact Set.Ioo_subset_Icc_self hy
      refine ((hφ 3 y).differentiableAt.differentiableWithinAt).congr (fun z hz => ?_) (hw 3 y hy')
      rw [Set.uIoo_of_le zero_le_one] at hz; exact hw 3 z (Set.Ioo_subset_Icc_self hz))
  have hx'' : x' ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoo_of_le zero_le_one] at hx'; exact Set.Ioo_subset_Icc_self hx'
  rw [taylor_within_apply] at hT
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, smul_eq_mul] at hT
  rw [hw 0 0 (by simp), hw 1 0 (by simp), hw 2 0 (by simp), hw 3 0 (by simp), hw 4 x' hx''] at hT
  have h4 := hM x' hx''
  have : φ 0 1 - (φ 0 0 + φ 1 0 + φ 2 0 / 2 + φ 3 0 / 6) = φ 4 x' / 24 := by
    have h := hT
    norm_num [Nat.factorial] at h
    linarith
  rw [this, abs_div]
  norm_num
  linarith


/-! ### Norm bounds -/

theorem isRot_rotX (a : ℝ) : IsRot (rotX a) := by
  have h := sin_sq_add_cos_sq a
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotX, Matrix.mul_apply, Fin.sum_univ_three] <;> first | linear_combination h | linear_combination
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotX, Matrix.mul_apply, Fin.sum_univ_three] <;> first | linear_combination h | linear_combination
  · simp [rotX, Matrix.det_fin_three]; linear_combination h

theorem isRot_Rq (q : Fin 3) (t : ℝ) : IsRot (Rq q t) := by
  fin_cases q
  · exact isRot_rotX t
  · exact isRot_rotY t
  · exact isRot_rotZ t

theorem dot_self_nonneg' (v : Vec3) : 0 ≤ dot v v := by
  simp only [dot]; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]

theorem dot_Lq_le (q : Fin 3) (v : Vec3) : dot (Lq q *ᵥ v) (Lq q *ᵥ v) ≤ dot v v := by
  fin_cases q <;> simp [dot, Lq, mulVec, dotProduct, Fin.sum_univ_three] <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

theorem dot_Lq_pow_le (q : Fin 3) (n : ℕ) (v : Vec3) :
    dot (Lq q ^ n *ᵥ v) (Lq q ^ n *ᵥ v) ≤ dot v v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec]
    exact (dot_Lq_le q _).trans ih

theorem dot_Wv_le (τ : Fin 3 → ℝ) (c : Fin 3 → ℕ) (s : ℝ) (v : Vec3) :
    dot (Wv τ c s v) (Wv τ c s v) ≤ dot v v := by
  rw [Wv, (isRot_Rq 0 _).dot]
  refine (dot_Lq_pow_le 0 _ _).trans ?_
  rw [(isRot_Rq 1 _).dot]
  refine (dot_Lq_pow_le 1 _ _).trans ?_
  rw [(isRot_Rq 2 _).dot]
  exact dot_Lq_pow_le 2 _ _

theorem abs_dot_le (u w : Vec3) : |dot u w| ≤ Real.sqrt (dot u u) * Real.sqrt (dot w w) := by
  rw [← Real.sqrt_mul (dot_self_nonneg' u), ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  simp only [dot]
  nlinarith [sq_nonneg (u 0 * w 1 - u 1 * w 0), sq_nonneg (u 0 * w 2 - u 2 * w 0),
    sq_nonneg (u 1 * w 2 - u 2 * w 1)]

theorem abs_wterm_le {Mj Mi : Matrix (Fin 3) (Fin 3) ℝ} (hj : IsRot Mj) (hi : IsRot Mi)
    (τj τi : Fin 3 → ℝ) (N V : Vec3) {n : ℕ} (t : Fin n → Fin 2 × Fin 3) (s : ℝ) :
    |wterm Mj Mi τj τi N V t s| ≤ Real.sqrt (dot N N) * Real.sqrt (dot V V) := by
  refine (abs_dot_le _ _).trans ?_
  rw [hj.dot, hi.dot]
  exact mul_le_mul (Real.sqrt_le_sqrt (dot_Wv_le _ _ _ _)) (Real.sqrt_le_sqrt (dot_Wv_le _ _ _ _))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- |g⁽ⁿ⁾(s)| ≤ L1ⁿ |N| |V| along the ray. -/
theorem abs_phiN_le {Mj Mi : Matrix (Fin 3) (Fin 3) ℝ} (hj : IsRot Mj) (hi : IsRot Mi)
    (τj τi : Fin 3 → ℝ) (N V : Vec3) (n : ℕ) (s : ℝ) :
    |phiN Mj Mi τj τi N V n s| ≤
      (∑ u, |tau6 τj τi u|) ^ n * (Real.sqrt (dot N N) * Real.sqrt (dot V V)) := by
  rw [phiN, abs_neg, Fintype.sum_pow, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [abs_mul, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left (abs_wterm_le hj hi τj τi N V t s)
    (Finset.prod_nonneg fun _ _ => abs_nonneg _)


/-! ### The incidence functions in body coordinates -/

/-- Body coordinates of all six triangles (T₀ fixed). -/
def bc (X : Fin 5 → Fin 3 → ℝ) : Fin 6 → Fin 3 → ℝ := Fin.cases 0 X

/-- Body rotation E(a, b, c) = Rx(a) Ry(b) Rz(c). -/
noncomputable def Eb (τ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := rotX (τ 0) * rotY (τ 1) * rotZ (τ 2)

/-- g_m(x) = -⟨R_j E(x_j) N_a, R_i E(x_i) V_p⟩ (frames.py convention; g_m ≥ 0 at packings). -/
noncomputable def gm (m : Fin 18) (X : Fin 5 → Fin 3 → ℝ) : ℝ :=
  -dot (RD3 (incs m).2.2.1 *ᵥ (Eb (bc X (incs m).2.2.1) *ᵥ N0 (incs m).2.2.2))
    (RD3 (incs m).1 *ᵥ (Eb (bc X (incs m).1) *ᵥ V0 (incs m).2.1))

/-- The ray derivatives of g_m. -/
noncomputable def gN (m : Fin 18) (X : Fin 5 → Fin 3 → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  phiN (RD3 (incs m).2.2.1) (RD3 (incs m).1) (bc X (incs m).2.2.1) (bc X (incs m).1)
    (N0 (incs m).2.2.2) (V0 (incs m).2.1) n s

theorem Wv_zero_cnt (τ : Fin 3 → ℝ) (s : ℝ) (v : Vec3) : Wv τ 0 s v = Eb (fun q => s * τ q) *ᵥ v := by
  simp [Wv, Eb, Rq, mulVec_mulVec, mul_assoc]

theorem gN_zero_one (m : Fin 18) (X : Fin 5 → Fin 3 → ℝ) : gN m X 0 1 = gm m X := by
  simp only [gN, phiN, wterm, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
    Finset.prod_empty, one_mul, gm]
  have h0 : ∀ (t : Fin 0 → Fin 2 × Fin 3) (b : Fin 2), cnt t b = 0 := fun t b => by
    funext q; simp [cnt]
  rw [h0, h0, Wv_zero_cnt, Wv_zero_cnt]
  simp [mulVec_mulVec]

theorem Wv_at_zero (τ : Fin 3 → ℝ) (c : Fin 3 → ℕ) (v : Vec3) :
    Wv τ c 0 v = Lq 0 ^ c 0 *ᵥ (Lq 1 ^ c 1 *ᵥ (Lq 2 ^ c 2 *ᵥ v)) := by
  have h : ∀ q, Rq q 0 = 1 := by
    intro q; fin_cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Rq, rotX, rotY, rotZ]
  simp [Wv, h]

theorem gN_zero_zero (m : Fin 18) (X : Fin 5 → Fin 3 → ℝ) : gN m X 0 0 = 0 := by
  have h := gN_zero_one m 0
  simp only [gN, phiN, wterm, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
    Finset.prod_empty, one_mul] at h ⊢
  rw [Wv_at_zero, Wv_at_zero]
  have h0 : ∀ (t : Fin 0 → Fin 2 × Fin 3) (b : Fin 2), cnt t b = 0 := fun t b => by
    funext q; simp [cnt]
  simp only [h0, Pi.zero_apply, pow_zero, one_mulVec, neg_eq_zero]
  exact inc_zero m

/-- **Taylor for one incidence** (third order, Lagrange remainder): along the ray, with
L1 = Σ |coordinates of T_i and T_j|. -/
theorem gm_taylor (m : Fin 18) (X : Fin 5 → Fin 3 → ℝ) :
    |gm m X - (gN m X 1 0 + gN m X 2 0 / 2 + gN m X 3 0 / 6)| ≤
      (∑ u, |tau6 (bc X (incs m).2.2.1) (bc X (incs m).1) u|) ^ 4 *
        (Real.sqrt (dot (N0 (incs m).2.2.2) (N0 (incs m).2.2.2)) *
          Real.sqrt (dot (V0 (incs m).2.1) (V0 (incs m).2.1))) / 24 := by
  have h := taylor3 (gN m X) (fun n s => hasDerivAt_phiN _ _ _ _ _ _ n s) _
    (fun s _ => abs_phiN_le (isRot_RD3 _) (isRot_RD3 _) _ _ _ _ 4 s)
  rw [gN_zero_one, gN_zero_zero, zero_add] at h
  exact h

end N6.Psatz
