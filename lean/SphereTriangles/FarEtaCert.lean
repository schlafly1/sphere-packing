/-
  BoxCover, part 20: rigorous η. For rational ZYZ references of items i, j and a rational
  target (A, D, B), `etaOK` checks by exact rational interval arithmetic (Taylor at q/2^20,
  20 double-angle steps, outward rounding to 2^-100) that the reference relative rotation
  zyzInv(ψi,ti,φi)·zyz(ψj,tj,φj) is η-close to zyz(A,D,B) (`eta_close`). Basis: every Rot is
  linear (`rot_lin`), so closeness follows from the column differences (`close_of_cols`).
  Mirror for the generator: python/n5_eta_cert.py.
-/
module

public import SphereTriangles.FarRelClose
public meta import SphereTriangles.FarRelClose
public import SphereTriangles.FarPoseClose
public meta import SphereTriangles.FarPoseClose
public import SphereTriangles.IntervalArith
public meta import SphereTriangles.IntervalArith


@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.Far SphereTriangles.IV SphereTriangles.IntervalTrig

lemma rot_lin (Q : Rot) (x : Vec3) :
    Q.app x 0 = x 0 * Q.app (ev 0) 0 + x 1 * Q.app (ev 1) 0 + x 2 * Q.app (ev 2) 0 ∧
    Q.app x 1 = x 0 * Q.app (ev 0) 1 + x 1 * Q.app (ev 1) 1 + x 2 * Q.app (ev 2) 1 ∧
    Q.app x 2 = x 0 * Q.app (ev 0) 2 + x 1 * Q.app (ev 1) 2 + x 2 * Q.app (ev 2) 2 := by
  have h0 : dot (Q.app x) (Q.app (ev 0)) = x 0 := by rw [Q.dot_app, dot_ev]
  have h1 : dot (Q.app x) (Q.app (ev 1)) = x 1 := by rw [Q.dot_app, dot_ev]
  have h2 : dot (Q.app x) (Q.app (ev 2)) = x 2 := by rw [Q.dot_app, dot_ev]
  have h00 : dot (Q.app (ev 0)) (Q.app (ev 0)) = 1 := by rw [Q.dot_app, dot_ev_ev]; simp
  have h11 : dot (Q.app (ev 1)) (Q.app (ev 1)) = 1 := by rw [Q.dot_app, dot_ev_ev]; simp
  have h22 : dot (Q.app (ev 2)) (Q.app (ev 2)) = 1 := by rw [Q.dot_app, dot_ev_ev]; simp
  have h01 : dot (Q.app (ev 0)) (Q.app (ev 1)) = 0 := by rw [Q.dot_app, dot_ev_ev]; simp
  have h02 : dot (Q.app (ev 0)) (Q.app (ev 2)) = 0 := by rw [Q.dot_app, dot_ev_ev]; simp
  have h12 : dot (Q.app (ev 1)) (Q.app (ev 2)) = 0 := by rw [Q.dot_app, dot_ev_ev]; simp
  have hxx : dot (Q.app x) (Q.app x) = dot x x := Q.dot_app x x
  generalize Q.app x = v at *
  generalize Q.app (ev 0) = f at *
  generalize Q.app (ev 1) = g at *
  generalize Q.app (ev 2) = h at *
  simp only [dot] at *
  have S : (v 0 - (x 0 * f 0 + x 1 * g 0 + x 2 * h 0)) ^ 2 +
      (v 1 - (x 0 * f 1 + x 1 * g 1 + x 2 * h 1)) ^ 2 +
      (v 2 - (x 0 * f 2 + x 1 * g 2 + x 2 * h 2)) ^ 2 = 0 := by
    linear_combination hxx - 2 * (x 0 * h0 + x 1 * h1 + x 2 * h2) +
      (x 0 * x 0 * h00 + x 1 * x 1 * h11 + x 2 * x 2 * h22 +
        2 * x 0 * x 1 * h01 + 2 * x 0 * x 2 * h02 + 2 * x 1 * x 2 * h12)
  have q0 := sq_nonneg (v 0 - (x 0 * f 0 + x 1 * g 0 + x 2 * h 0))
  have q1 := sq_nonneg (v 1 - (x 0 * f 1 + x 1 * g 1 + x 2 * h 1))
  have q2 := sq_nonneg (v 2 - (x 0 * f 2 + x 1 * g 2 + x 2 * h 2))
  have e0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith :
    (v 0 - (x 0 * f 0 + x 1 * g 0 + x 2 * h 0)) ^ 2 = 0)
  have e1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith :
    (v 1 - (x 0 * f 1 + x 1 * g 1 + x 2 * h 1)) ^ 2 = 0)
  have e2 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith :
    (v 2 - (x 0 * f 2 + x 1 * g 2 + x 2 * h 2)) ^ 2 = 0)
  exact ⟨by linarith, by linarith, by linarith⟩

lemma cs3 (x0 x1 x2 d0 d1 d2 : ℝ) (hx : x0 * x0 + x1 * x1 + x2 * x2 = 1) :
    (x0 * d0 + x1 * d1 + x2 * d2) ^ 2 ≤ d0 ^ 2 + d1 ^ 2 + d2 ^ 2 := by
  have e : (x0 * d0 + x1 * d1 + x2 * d2) ^ 2 + ((x0 * d1 - x1 * d0) ^ 2 + (x0 * d2 - x2 * d0) ^ 2 +
      (x1 * d2 - x2 * d1) ^ 2) = (x0 * x0 + x1 * x1 + x2 * x2) * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) := by ring
  rw [hx, one_mul] at e
  nlinarith [sq_nonneg (x0 * d1 - x1 * d0), sq_nonneg (x0 * d2 - x2 * d0), sq_nonneg (x1 * d2 - x2 * d1)]

/-- Sum of squared column differences. -/
noncomputable def colD (P Q : Rot) : ℝ :=
  ∑ k : Fin 3, ∑ i : Fin 3, (P.app (ev k) i - Q.app (ev k) i) ^ 2

theorem close_of_cols {P Q : Rot} {Δ η : ℝ} (hΔ : colD P Q ≤ Δ) (h0 : 0 ≤ η) (h1 : η ≤ Real.pi)
    (hc : Real.cos η ≤ 1 - Δ / 2) : Close P Q η := by
  intro x hx
  have uP := unit_rot P hx; have uQ := unit_rot Q hx
  obtain ⟨p0, p1, p2⟩ := rot_lin P x; obtain ⟨r0, r1, r2⟩ := rot_lin Q x
  simp only [colD, Fin.sum_univ_three] at hΔ
  have hx' : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by simpa [dot] using hx
  have c : ∀ i : Fin 3, P.app x i - Q.app x i =
      x 0 * (P.app (ev 0) i - Q.app (ev 0) i) + x 1 * (P.app (ev 1) i - Q.app (ev 1) i) +
        x 2 * (P.app (ev 2) i - Q.app (ev 2) i) → (P.app x i - Q.app x i) ^ 2 ≤
      (P.app (ev 0) i - Q.app (ev 0) i) ^ 2 + (P.app (ev 1) i - Q.app (ev 1) i) ^ 2 +
        (P.app (ev 2) i - Q.app (ev 2) i) ^ 2 := fun i e => by rw [e]; exact cs3 _ _ _ _ _ _ hx'
  have c0 := c 0 (by rw [p0, r0]; ring)
  have c1 := c 1 (by rw [p1, r1]; ring)
  have c2 := c 2 (by rw [p2, r2]; ring)
  have hd : dot (P.app x) (Q.app x) = 1 - ((P.app x 0 - Q.app x 0) ^ 2 + (P.app x 1 - Q.app x 1) ^ 2 +
      (P.app x 2 - Q.app x 2) ^ 2) / 2 := by
    simp only [dot] at uP uQ ⊢; linear_combination (1 / 2) * uP + (1 / 2) * uQ
  have s0 := sq_nonneg (P.app x 0 - Q.app x 0)
  have s1 := sq_nonneg (P.app x 1 - Q.app x 1)
  have s2 := sq_nonneg (P.app x 2 - Q.app x 2)
  have k1 : dot (P.app x) (Q.app x) ≤ 1 := by rw [hd]; linarith
  have k2 : Real.cos η ≤ dot (P.app x) (Q.app x) := by rw [hd]; linarith
  exact arccos_le_of_cos_le k1 h0 h1 k2

/-! ### Rounded interval cos/sin and rotation chains -/

def RD : ℚ := 2 ^ 100

def rnd (a : I) : I := ⟨(⌊a.lo * RD⌋ : ℚ) / RD, (⌈a.hi * RD⌉ : ℚ) / RD⟩

lemma mem_rnd {x : ℝ} {a : I} (h : mem x a) : mem x (rnd a) := by
  have hR : (0 : ℚ) < RD := by norm_num [RD]
  have l : ((⌊a.lo * RD⌋ : ℚ) / RD) ≤ a.lo := by rw [div_le_iff₀ hR]; exact Int.floor_le _
  have u : a.hi ≤ ((⌈a.hi * RD⌉ : ℚ) / RD) := by rw [le_div_iff₀ hR]; exact Int.le_ceil _
  exact ⟨le_trans (by exact_mod_cast l) h.1, le_trans h.2 (by exact_mod_cast u)⟩

def csK (q : ℚ) : ℕ → I × I
  | 0 => (⟨cosLo q, cosHi q⟩, ⟨sinLo q, sinHi q⟩)
  | k + 1 => (rnd (dbl (csK q k).1), rnd (mul (const 2) (mul (csK q k).2 (csK q k).1)))

lemma csK_mem (q : ℚ) (hq : |q| ≤ 1) (k : ℕ) :
    mem (Real.cos (q * 2 ^ k)) (csK q k).1 ∧ mem (Real.sin (q * 2 ^ k)) (csK q k).2 := by
  induction k with
  | zero =>
    rw [pow_zero, mul_one]; exact ⟨cos_mem q hq, sin_mem q hq⟩
  | succ k ih =>
    obtain ⟨hc, hs⟩ := ih
    have e : (q : ℝ) * 2 ^ (k + 1) = 2 * ((q : ℝ) * 2 ^ k) := by ring
    rw [e]
    refine ⟨mem_rnd (mem_dbl hc), mem_rnd ?_⟩
    rw [Real.sin_two_mul]
    have := mem_mul (mem_const 2) (mem_mul hs hc)
    simpa [mul_assoc] using this

def cosI (q : ℚ) : I := (csK (q / 2 ^ 20) 20).1
def sinI (q : ℚ) : I := (csK (q / 2 ^ 20) 20).2

lemma cs_mem (q : ℚ) (hq : |q / 2 ^ 20| ≤ 1) : mem (Real.cos q) (cosI q) ∧ mem (Real.sin q) (sinI q) := by
  have h := csK_mem _ hq 20
  have e : (((q / 2 ^ 20 : ℚ)) : ℝ) * 2 ^ 20 = q := by push_cast; ring
  rw [e] at h; exact h

noncomputable def appL : List (Bool × ℚ) → Vec3 → Vec3
  | [], x => x
  | p :: L, x => (if p.1 then rotZ (p.2 : ℝ) else rotY (p.2 : ℝ)).app (appL L x)

def appLI : List (Bool × ℚ) → (Fin 3 → I) → (Fin 3 → I)
  | [], X => X
  | p :: L, X => fun i => rnd ((if p.1 then rotZI (cosI p.2) (sinI p.2) (appLI L X)
      else rotYI (cosI p.2) (sinI p.2) (appLI L X)) i)

def angOK (L : List (Bool × ℚ)) : Bool := L.all fun p => decide (|p.2 / 2 ^ 20| ≤ 1)

lemma mem_appLI (L : List (Bool × ℚ)) (hL : angOK L = true) {x : Vec3} {X : Fin 3 → I}
    (hx : ∀ i, mem (x i) (X i)) : ∀ i, mem (appL L x i) (appLI L X i) := by
  induction L with
  | nil => exact hx
  | cons p L ih =>
    obtain ⟨b, q⟩ := p
    simp only [angOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    have ih' := ih hL.2
    obtain ⟨hc, hs⟩ := cs_mem q hL.1
    intro i
    simp only [appL, appLI]
    apply mem_rnd
    cases b
    · simpa using mem_rotY hc hs ih' i
    · simpa using mem_rotZ hc hs ih' i

def evI (k : Fin 3) : Fin 3 → I := fun i => const (if i = k then 1 else 0)

lemma mem_evI (k : Fin 3) : ∀ i, mem (ev k i) (evI k i) := by
  intro i; unfold ev evI; split_ifs <;> simp [mem, const]

def colDI (L1 L2 : List (Bool × ℚ)) : ℚ :=
  ∑ k : Fin 3, ∑ i : Fin 3, err (sub (appLI L1 (evI k) i) (appLI L2 (evI k) i)) 0 ^ 2

def etaOK (L1 L2 : List (Bool × ℚ)) (η : ℚ) : Bool :=
  angOK L1 && angOK L2 && decide (0 ≤ η) && decide (η ≤ 1) &&
    decide (cosHi η ≤ 1 - colDI L1 L2 / 2)

theorem close_of_etaOK {P Q : Rot} {L1 L2 : List (Bool × ℚ)} {η : ℚ}
    (hP : ∀ x, P.app x = appL L1 x) (hQ : ∀ x, Q.app x = appL L2 x) (h : etaOK L1 L2 η = true) :
    Close P Q η := by
  simp only [etaOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a1, a2⟩, e0⟩, e1⟩, hc⟩ := h
  have hb : colD P Q ≤ (colDI L1 L2 : ℝ) := by
    unfold colD colDI; push_cast
    apply Finset.sum_le_sum; intro k _; apply Finset.sum_le_sum; intro i _
    have m := mem_sub (mem_appLI L1 a1 (mem_evI k) i) (mem_appLI L2 a2 (mem_evI k) i)
    rw [← hP, ← hQ] at m
    have e := abs_sub_le_err 0 m
    simp only [Rat.cast_zero, sub_zero] at e
    have := sq_le_sq' (abs_le.1 e).1 (abs_le.1 e).2
    exact this
  have hη1 : |η| ≤ 1 := abs_le.2 ⟨by linarith, e1⟩
  have cm := (cos_mem η hη1).2
  have hc' : ((cosHi η : ℚ) : ℝ) ≤ ((1 - colDI L1 L2 / 2 : ℚ) : ℝ) := by exact_mod_cast hc
  push_cast at hc'
  have p3 := Real.pi_gt_three
  have e0' : (0 : ℝ) ≤ η := by exact_mod_cast e0
  have e1' : (η : ℝ) ≤ 1 := by exact_mod_cast e1
  exact close_of_cols hb e0' (by linarith) (le_trans cm hc')

lemma comp_app' (P Q : Rot) (x : Vec3) : (P.comp Q).app x = P.app (Q.app x) := rfl

def LRel (ψi ti φi ψj tj φj : ℚ) : List (Bool × ℚ) :=
  [(true, -φi), (false, -ti), (true, -ψi), (true, ψj), (false, tj), (true, φj)]
def LZ (A D B : ℚ) : List (Bool × ℚ) := [(true, A), (false, D), (true, B)]

/-- Rigorous η for the reference relative rotation of a pair of bins. -/
theorem eta_close {ψi ti φi ψj tj φj A D B η : ℚ}
    (h : etaOK (LRel ψi ti φi ψj tj φj) (LZ A D B) η = true) :
    Close ((zyzInv ψi ti φi).comp (zyz ψj tj φj)) (zyz A D B) η := by
  refine close_of_etaOK (fun x => ?_) (fun x => ?_) h
  · rw [comp_app', zyzInv_app, zyz_app]; simp only [appL, LRel, Rat.cast_neg, Bool.false_eq_true, ↓reduceIte]
  · rw [zyz_app]; simp only [appL, LZ, Bool.false_eq_true, ↓reduceIte]

/-- Smoke test (data from python/n5_eta_cert.py). -/
example : Close ((zyzInv (3/10 : ℚ) (11/10 : ℚ) (-2/5 : ℚ)).comp (zyz (2 : ℚ) (9/10 : ℚ) (7/10 : ℚ)))
    (zyz (985609/375000 : ℚ) (4132751/3000000 : ℚ) (-421/1000 : ℚ)) (17499/50000000000 : ℚ) :=
  eta_close (by native_decide)

end SphereTriangles.Far.G1
