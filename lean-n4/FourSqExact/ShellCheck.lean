/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.ShellCalculus
import FourSqExact.Center

/-! # Four squares, exact optimality: verified pure-integer interval shell verifier

Pure-integer scaled interval arithmetic (scale `S = 2^44`) and streaming verifier for `n4-exact/local/shell_015.cert`.
Every soundness theorem in this file uses **standard axioms only** (`[propext, Classical.choice, Quot.sound]`):

* `Iv := ℤ × ℤ` with `Iv.Mem a x := (a.1 : ℝ) ≤ x * S ∧ x * S ≤ (a.2 : ℝ)` and sound operations
  `iadd`, `isub`, `ineg`, `imul`, `isqr`, `idivNat`, `idot`, `icross`, `imv`, `imT`, `isqrtHi`.
* `KInt`: verified `2^44`-scaled enclosures of `candVertsKI`, `candNormalKI`, and all 24 contacts
  `contactP`, `contactN`, `contactO` and their Euclidean norms (bridged from `Center.lean`).
* `altser5`, `rodIv`: verified 5-term alternating series enclosures for `rodMat` and `leftJac`.
* `Vec9I`: exact integer box grid `k * (3 / 10240)` (root `[-512, 512]^9 = shellBox (3 / 20)`), so every
  bisection midpoint is exact and `O`/`C` leaf checks are exact integer inequalities.
* `checkO`, `checkC`, `checkW`, `walkCert`, `checkShellStr`: streaming `ByteArray` verifier with
  `checkShellStr_valid : checkShellStr s = true → ∃ lt : LTree, lt.Valid n4LocalModel rhoIn (3 / 20) (shellBox (3 / 20))`. -/

namespace FourSqExact.ShellCheck

open Real SphereTriangles SquaresN3 FourSquares Matrix Cand CenterData

/-! ### Section 1: Scaled-integer interval arithmetic (`S = 2^44`) -/

def S_nat : Nat := 17592186044416   -- 2^44
def S_int : ℤ := 17592186044416     -- 2^44
abbrev S_real : ℝ := (S_int : ℝ)

lemma S_int_pos : (0 : ℤ) < S_int := by decide
lemma S_real_pos : (0 : ℝ) < S_real := by unfold S_real S_int; norm_num
lemma S_nat_cast : (S_nat : ℤ) = S_int := rfl
lemma S_real_eq : S_real = 17592186044416 := by unfold S_real S_int; norm_num

/-- Scaled integer interval `[lo / S, hi / S]`. -/
abbrev Iv := ℤ × ℤ
abbrev Iv3 := Iv × Iv × Iv
abbrev Iv33 := Iv3 × Iv3 × Iv3

def Iv.Mem (a : Iv) (x : ℝ) : Prop := (a.1 : ℝ) ≤ x * S_real ∧ x * S_real ≤ (a.2 : ℝ)

def Iv3.Mem (a : Iv3) (v : Vec3) : Prop :=
  a.1.Mem (v 0) ∧ a.2.1.Mem (v 1) ∧ a.2.2.Mem (v 2)

def Iv33.Mem (A : Iv33) (M : M3) : Prop :=
  A.1.1.Mem (M 0 0) ∧ A.1.2.1.Mem (M 0 1) ∧ A.1.2.2.Mem (M 0 2) ∧
  A.2.1.1.Mem (M 1 0) ∧ A.2.1.2.1.Mem (M 1 1) ∧ A.2.1.2.2.Mem (M 1 2) ∧
  A.2.2.1.Mem (M 2 0) ∧ A.2.2.2.1.Mem (M 2 1) ∧ A.2.2.2.2.Mem (M 2 2)

/-- Floor division `⌊x / d⌋` for `d > 0`. -/
@[inline] def fdiv (x d : ℤ) : ℤ := x.ediv d
/-- Ceiling division `⌈x / d⌉` for `d > 0`. -/
@[inline] def cdiv (x d : ℤ) : ℤ := -((-x).ediv d)

lemma fdiv_mul_le (x : ℤ) {d : ℤ} (hd : 0 < d) : ((fdiv x d : ℤ) : ℝ) * (d : ℝ) ≤ (x : ℝ) := by
  have h : x.ediv d * d ≤ x := by
    change x / d * d ≤ x
    have := Int.ediv_mul_add_emod x d
    have hr := Int.emod_nonneg x (ne_of_gt hd)
    linarith
  exact_mod_cast h

lemma le_cdiv_mul (x : ℤ) {d : ℤ} (hd : 0 < d) : (x : ℝ) ≤ ((cdiv x d : ℤ) : ℝ) * (d : ℝ) := by
  have h := fdiv_mul_le (-x) hd
  simp only [cdiv, fdiv, Int.cast_neg] at h ⊢
  linarith

@[inline] def ivRat (num den : ℤ) : Iv := (fdiv (num * S_int) den, cdiv (num * S_int) den)

lemma ivRat_mem (num : ℤ) {den : ℤ} (hd : 0 < den) :
    (ivRat num den).Mem ((num : ℝ) / (den : ℝ)) := by
  have hdR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.2 hd
  have h1 := fdiv_mul_le (num * S_int) hd
  have h2 := le_cdiv_mul (num * S_int) hd
  simp only [Iv.Mem, ivRat, S_real, Int.cast_mul] at h1 h2 ⊢
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hdR]; exact h1
  · rw [div_mul_eq_mul_div, div_le_iff₀ hdR]; exact h2

@[inline] def iadd (a b : Iv) : Iv := (a.1 + b.1, a.2 + b.2)
@[inline] def isub (a b : Iv) : Iv := (a.1 - b.2, a.2 - b.1)
@[inline] def ineg (a : Iv) : Iv := (-a.2, -a.1)

lemma iadd_mem {a b : Iv} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) : (iadd a b).Mem (x + y) := by
  simp only [Iv.Mem, iadd, Int.cast_add]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

lemma isub_mem {a b : Iv} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) : (isub a b).Mem (x - y) := by
  simp only [Iv.Mem, isub, Int.cast_sub]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

lemma ineg_mem {a : Iv} {x : ℝ} (ha : a.Mem x) : (ineg a).Mem (-x) := by
  simp only [Iv.Mem, ineg, Int.cast_neg]; constructor <;> linarith [ha.1, ha.2]

@[inline] def imul (a b : Iv) : Iv :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  let lo := min (min p1 p2) (min p3 p4)
  let hi := max (max p1 p2) (max p3 p4)
  (fdiv lo S_int, cdiv hi S_int)

lemma imul_mem {a b : Iv} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) : (imul a b).Mem (x * y) := by
  set p1 : ℤ := a.1 * b.1; set p2 : ℤ := a.1 * b.2; set p3 : ℤ := a.2 * b.1; set p4 : ℤ := a.2 * b.2
  set lo : ℤ := min (min p1 p2) (min p3 p4)
  set hi : ℤ := max (max p1 p2) (max p3 p4)
  have hlo1 : (lo : ℝ) ≤ (a.1 : ℝ) * (b.1 : ℝ) := by exact_mod_cast (min_le_left _ _).trans (min_le_left _ _)
  have hlo2 : (lo : ℝ) ≤ (a.1 : ℝ) * (b.2 : ℝ) := by exact_mod_cast (min_le_left _ _).trans (min_le_right _ _)
  have hlo3 : (lo : ℝ) ≤ (a.2 : ℝ) * (b.1 : ℝ) := by exact_mod_cast (min_le_right _ _).trans (min_le_left _ _)
  have hlo4 : (lo : ℝ) ≤ (a.2 : ℝ) * (b.2 : ℝ) := by exact_mod_cast (min_le_right _ _).trans (min_le_right _ _)
  have hhi1 : (a.1 : ℝ) * (b.1 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
  have hhi2 : (a.1 : ℝ) * (b.2 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)
  have hhi3 : (a.2 : ℝ) * (b.1 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
  have hhi4 : (a.2 : ℝ) * (b.2 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
  have hprod : (lo : ℝ) ≤ (x * S_real) * (y * S_real) ∧ (x * S_real) * (y * S_real) ≤ (hi : ℝ) := by
    have hx1 := ha.1; have hx2 := ha.2; have hy1 := hb.1; have hy2 := hb.2
    constructor
    · by_cases hx : 0 ≤ x * S_real
      · by_cases hy : 0 ≤ y * S_real
        · have h1 : (a.1 : ℝ) * (y * S_real) ≤ (x * S_real) * (y * S_real) := mul_le_mul_of_nonneg_right hx1 hy
          by_cases ha1 : 0 ≤ (a.1 : ℝ)
          · linarith [mul_le_mul_of_nonneg_left hy1 ha1]
          · linarith [mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha1)]
        · have hy' : y * S_real ≤ 0 := le_of_not_ge hy
          have h1 : (a.2 : ℝ) * (y * S_real) ≤ (x * S_real) * (y * S_real) := mul_le_mul_of_nonpos_right hx2 hy'
          linarith [mul_le_mul_of_nonneg_left hy1 (hx.trans hx2)]
      · have hx' : x * S_real ≤ 0 := le_of_not_ge hx
        by_cases hy : 0 ≤ y * S_real
        · have h1 : (a.1 : ℝ) * (y * S_real) ≤ (x * S_real) * (y * S_real) := mul_le_mul_of_nonneg_right hx1 hy
          linarith [mul_le_mul_of_nonpos_left hy2 (hx1.trans hx')]
        · have hy' : y * S_real ≤ 0 := le_of_not_ge hy
          have h1 : (a.2 : ℝ) * (y * S_real) ≤ (x * S_real) * (y * S_real) := mul_le_mul_of_nonpos_right hx2 hy'
          by_cases ha2 : 0 ≤ (a.2 : ℝ)
          · linarith [mul_le_mul_of_nonneg_left hy1 ha2]
          · linarith [mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha2)]
    · by_cases hx : 0 ≤ x * S_real
      · by_cases hy : 0 ≤ y * S_real
        · have h1 : (x * S_real) * (y * S_real) ≤ (a.2 : ℝ) * (y * S_real) := mul_le_mul_of_nonneg_right hx2 hy
          linarith [mul_le_mul_of_nonneg_left hy2 (hx.trans hx2)]
        · have hy' : y * S_real ≤ 0 := le_of_not_ge hy
          have h1 : (x * S_real) * (y * S_real) ≤ (a.1 : ℝ) * (y * S_real) := mul_le_mul_of_nonpos_right hx1 hy'
          by_cases ha1 : 0 ≤ (a.1 : ℝ)
          · linarith [mul_le_mul_of_nonneg_left hy2 ha1]
          · linarith [mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha1)]
      · have hx' : x * S_real ≤ 0 := le_of_not_ge hx
        by_cases hy : 0 ≤ y * S_real
        · have h1 : (x * S_real) * (y * S_real) ≤ (a.2 : ℝ) * (y * S_real) := mul_le_mul_of_nonneg_right hx2 hy
          by_cases ha2 : 0 ≤ (a.2 : ℝ)
          · linarith [mul_le_mul_of_nonneg_left hy2 ha2]
          · linarith [mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha2)]
        · have hy' : y * S_real ≤ 0 := le_of_not_ge hy
          have h1 : (x * S_real) * (y * S_real) ≤ (a.1 : ℝ) * (y * S_real) := mul_le_mul_of_nonpos_right hx1 hy'
          linarith [mul_le_mul_of_nonpos_left hy1 (hx1.trans hx')]
  have hf := fdiv_mul_le lo S_int_pos
  have hc := le_cdiv_mul hi S_int_pos
  have hS := S_real_pos
  simp only [Iv.Mem, imul, S_real] at hf hc hprod ⊢
  constructor
  · nlinarith
  · nlinarith

@[inline] def isqr (a : Iv) : Iv :=
  if 0 ≤ a.1 then (fdiv (a.1 * a.1) S_int, cdiv (a.2 * a.2) S_int)
  else if a.2 ≤ 0 then (fdiv (a.2 * a.2) S_int, cdiv (a.1 * a.1) S_int)
  else let m := max (-a.1) a.2; (0, cdiv (m * m) S_int)

lemma isqr_mem {a : Iv} {x : ℝ} (ha : a.Mem x) : (isqr a).Mem (x ^ 2) := by
  have hS := S_real_pos
  unfold isqr
  split_ifs with h1 h2
  · have h1R : (0 : ℝ) ≤ (a.1 : ℝ) := Int.cast_nonneg h1
    have hf := fdiv_mul_le (a.1 * a.1) S_int_pos
    have hc := le_cdiv_mul (a.2 * a.2) S_int_pos
    simp only [Iv.Mem, Int.cast_mul, S_real] at ha hf hc ⊢
    constructor <;> nlinarith
  · have h2R : (a.2 : ℝ) ≤ 0 := Int.cast_nonpos.2 h2
    have hf := fdiv_mul_le (a.2 * a.2) S_int_pos
    have hc := le_cdiv_mul (a.1 * a.1) S_int_pos
    simp only [Iv.Mem, Int.cast_mul, S_real] at ha hf hc ⊢
    constructor <;> nlinarith
  · set m : ℤ := max (-a.1) a.2
    have hm1 : -(a.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left (-a.1) a.2
    have hm2 : (a.2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right (-a.1) a.2
    have hc := le_cdiv_mul (m * m) S_int_pos
    simp only [Iv.Mem, Int.cast_zero, Int.cast_mul, S_real] at ha hc ⊢
    constructor
    · positivity
    · have habs : (x * (S_int : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
      nlinarith

@[inline] def idivNat (a : Iv) (d : ℤ) : Iv := (fdiv a.1 d, cdiv a.2 d)

lemma idivNat_mem {a : Iv} {x : ℝ} (ha : a.Mem x) {d : ℤ} (hd : 0 < d) :
    (idivNat a d).Mem (x / (d : ℝ)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.2 hd
  have hf := fdiv_mul_le a.1 hd
  have hc := le_cdiv_mul a.2 hd
  simp only [Iv.Mem, idivNat] at ha ⊢
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hdR]; linarith [ha.1]
  · rw [div_mul_eq_mul_div, div_le_iff₀ hdR]; linarith [ha.2]

@[inline] def idot (u v : Iv3) : Iv :=
  iadd (iadd (imul u.1 v.1) (imul u.2.1 v.2.1)) (imul u.2.2 v.2.2)

lemma idot_mem {u v : Iv3} {x y : Vec3} (hu : u.Mem x) (hv : v.Mem y) :
    (idot u v).Mem (dot x y) := by
  unfold idot dot
  exact iadd_mem (iadd_mem (imul_mem hu.1 hv.1) (imul_mem hu.2.1 hv.2.1)) (imul_mem hu.2.2 hv.2.2)

@[inline] def icross (u v : Iv3) : Iv3 :=
  (isub (imul u.2.1 v.2.2) (imul u.2.2 v.2.1),
   isub (imul u.2.2 v.1) (imul u.1 v.2.2),
   isub (imul u.1 v.2.1) (imul u.2.1 v.1))

lemma icross_mem {u v : Iv3} {x y : Vec3} (hu : u.Mem x) (hv : v.Mem y) :
    (icross u v).Mem (cross x y) :=
  ⟨isub_mem (imul_mem hu.2.1 hv.2.2) (imul_mem hu.2.2 hv.2.1),
   isub_mem (imul_mem hu.2.2 hv.1) (imul_mem hu.1 hv.2.2),
   isub_mem (imul_mem hu.1 hv.2.1) (imul_mem hu.2.1 hv.1)⟩

@[inline] def imv (A : Iv33) (v : Iv3) : Iv3 :=
  (idot A.1 v, idot A.2.1 v, idot A.2.2 v)

lemma imv_mem {A : Iv33} {v : Iv3} {M : M3} {x : Vec3} (hA : A.Mem M) (hv : v.Mem x) :
    (imv A v).Mem (M.mulVec x) := by
  have hrow : ∀ (r : Iv3) (i : Fin 3), (r.1.Mem (M i 0) ∧ r.2.1.Mem (M i 1) ∧ r.2.2.Mem (M i 2)) →
      (idot r v).Mem ((M.mulVec x) i) := by
    intro r i hr
    have heq : (M.mulVec x) i = dot ![M i 0, M i 1, M i 2] x := by
      simp [Matrix.mulVec, dotProduct, dot, Fin.sum_univ_three]
    rw [heq]
    exact idot_mem ⟨hr.1, hr.2.1, hr.2.2⟩ hv
  exact ⟨hrow A.1 0 ⟨hA.1, hA.2.1, hA.2.2.1⟩,
         hrow A.2.1 1 ⟨hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1⟩,
         hrow A.2.2 2 ⟨hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2⟩⟩

@[inline] def imT (A : Iv33) : Iv33 :=
  ((A.1.1, A.2.1.1, A.2.2.1),
   (A.1.2.1, A.2.1.2.1, A.2.2.2.1),
   (A.1.2.2, A.2.1.2.2, A.2.2.2.2))

lemma imT_mem {A : Iv33} {M : M3} (hA : A.Mem M) : (imT A).Mem Mᵀ :=
  ⟨hA.1, hA.2.2.2.1, hA.2.2.2.2.2.2.1,
   hA.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.2.2.1,
   hA.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2⟩

/-- Upper bound on `√(hi / S)` at scale `S`: `⌈√(hi * S)⌉`. -/
def isqrtHi (hi : ℤ) : ℤ :=
  if hi ≤ 0 then 0
  else
    let n := hi.toNat * S_nat
    let r := Nat.sqrt n
    if r * r < n then (r + 1 : ℤ) else (r : ℤ)

lemma isqrtHi_nonneg (hi : ℤ) : (0 : ℤ) ≤ isqrtHi hi := by
  unfold isqrtHi
  by_cases h0 : hi ≤ 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]; split_ifs <;> positivity

lemma isqrtHi_sound {hi : ℤ} {x : ℝ} (hx0 : 0 ≤ x) (hx : x * S_real ≤ (hi : ℝ)) :
    √x * S_real ≤ (isqrtHi hi : ℝ) := by
  unfold isqrtHi
  by_cases h0 : hi ≤ 0
  · simp only [h0, ↓reduceIte, Int.cast_zero]
    have hhi : (hi : ℝ) ≤ 0 := Int.cast_nonpos.2 h0
    have hx0' : x = 0 := by nlinarith [S_real_pos]
    subst hx0'; simp
  · simp only [h0, ↓reduceIte]
    push Not at h0
    set n := hi.toNat * S_nat
    set r := Nat.sqrt n
    have hhi_eq : (hi.toNat : ℤ) = hi := Int.toNat_of_nonneg h0.le
    have hcast : (n : ℝ) = (hi : ℝ) * S_real := by
      have h1 : (hi.toNat : ℝ) = (hi : ℝ) := by exact_mod_cast hhi_eq
      simp only [n, Nat.cast_mul, h1, S_real, ← S_nat_cast, Int.cast_natCast]
    by_cases hlt : r * r < n
    · simp only [hlt, ↓reduceIte]
      have hn_le : n ≤ (r + 1) * (r + 1) := (Nat.lt_succ_sqrt n).le
      have hnR : (hi : ℝ) * S_real ≤ (((r + 1 : ℤ) : ℝ)) ^ 2 := by
        rw [← hcast]
        have : (n : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast (by simpa [sq] using hn_le)
        simpa using this
      have hsq : (√x * S_real) ^ 2 ≤ (((r + 1 : ℤ) : ℝ)) ^ 2 := by
        rw [mul_pow, sq_sqrt hx0]; nlinarith [S_real_pos]
      have hrnn : (0 : ℝ) ≤ ((r + 1 : ℤ) : ℝ) := by positivity
      nlinarith [mul_nonneg (sqrt_nonneg x) S_real_pos.le]
    · simp only [hlt, ↓reduceIte]
      push Not at hlt
      have hnR : (hi : ℝ) * S_real ≤ ((r : ℤ) : ℝ) ^ 2 := by
        rw [← hcast]
        have : (n : ℝ) ≤ ((r : ℕ) : ℝ) ^ 2 := by exact_mod_cast (by simpa [sq] using hlt)
        simpa using this
      have hsq : (√x * S_real) ^ 2 ≤ ((r : ℤ) : ℝ) ^ 2 := by
        rw [mul_pow, sq_sqrt hx0]; nlinarith [S_real_pos]
      have hrnn : (0 : ℝ) ≤ ((r : ℤ) : ℝ) := by positivity
      nlinarith [mul_nonneg (sqrt_nonneg x) S_real_pos.le]

/-- Upper bound on `vnorm v` from an `Iv3` enclosure. -/
def iv3NormHi (a : Iv3) : ℤ :=
  isqrtHi (iadd (iadd (isqr a.1) (isqr a.2.1)) (isqr a.2.2)).2

lemma iv3NormHi_nonneg (a : Iv3) : (0 : ℤ) ≤ iv3NormHi a := isqrtHi_nonneg _

lemma iv3NormHi_sound {a : Iv3} {v : Vec3} (ha : a.Mem v) :
    vnorm v * S_real ≤ (iv3NormHi a : ℝ) := by
  have hd : (iadd (iadd (isqr a.1) (isqr a.2.1)) (isqr a.2.2)).Mem (dot v v) := by
    have : dot v v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by simp [dot]; ring
    rw [this]
    exact iadd_mem (iadd_mem (isqr_mem ha.1) (isqr_mem ha.2.1)) (isqr_mem ha.2.2)
  exact isqrtHi_sound (dot_nonneg v) hd.2

/-! ### Section 2: `2^44`-scaled enclosures of all 24 contacts from `CenterData.KInt` -/

def encl44 (a : KInt) : Iv :=
  let t0 := enclTerm a.c0 17592186044416 17592186044416
  let t1 := enclTerm a.c1 13830121296582 13830121296583
  let t2 := enclTerm a.c2 10872568911860 10872568911861
  let t3 := enclTerm a.c3 8547485029820  8547485029823
  let t4 := enclTerm a.c4 24879108095803 24879108095804
  let t5 := enclTerm a.c5 19558745106890 19558745106894
  let t6 := enclTerm a.c6 15376134412988 15376134412991
  let t7 := enclTerm a.c7 12087969253352 12087969253357
  (t0.1 + t1.1 + t2.1 + t3.1 + t4.1 + t5.1 + t6.1 + t7.1,
   t0.2 + t1.2 + t2.2 + t3.2 + t4.2 + t5.2 + t6.2 + t7.2)

private lemma enclTerm44_sound (v lo hi : ℤ) (x : ℝ)
    (hx : (lo : ℝ) ≤ x * S_real ∧ x * S_real ≤ (hi : ℝ)) :
    ((enclTerm v lo hi).1 : ℝ) ≤ ((v : ℝ) * x) * S_real ∧
      ((v : ℝ) * x) * S_real ≤ ((enclTerm v lo hi).2 : ℝ) := by
  unfold enclTerm
  split_ifs with hv
  · have hv' : (0 : ℝ) ≤ (v : ℝ) := Int.cast_nonneg hv
    simp only [Int.cast_mul, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hv', mul_le_mul_of_nonneg_left hx.2 hv'⟩
  · have hv' : (v : ℝ) ≤ 0 := Int.cast_nonpos.2 (le_of_not_ge hv)
    simp only [Int.cast_mul, mul_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hv', mul_le_mul_of_nonpos_left hx.1 hv'⟩

private lemma mul_iv44 {x y : ℝ} {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : a ≤ x * S_real ∧ x * S_real ≤ b) (hy : c ≤ y * S_real ∧ y * S_real ≤ d) :
    (a * c) / S_real ≤ (x * y) * S_real ∧ (x * y) * S_real ≤ (b * d) / S_real := by
  have hS := S_real_pos
  have h1 : a * c ≤ (x * S_real) * (y * S_real) := mul_le_mul hx.1 hy.1 hc (ha.trans hx.1)
  have h2 : (x * S_real) * (y * S_real) ≤ b * d :=
    mul_le_mul hx.2 hy.2 (hc.trans hy.1) (ha.trans (hx.1.trans hx.2))
  constructor
  · rw [div_le_iff₀ hS]; linarith
  · rw [le_div_iff₀ hS]; linarith

lemma encl44_mem (a : KInt) : (encl44 a).Mem a.eval := by
  have hS := S_real_eq
  have h0 : (17592186044416 : ℝ) ≤ (1 : ℝ) * S_real ∧ (1 : ℝ) * S_real ≤ 17592186044416 := by
    rw [hS]; norm_num
  have h4 : (24879108095803 : ℝ) ≤ √2 * S_real ∧ √2 * S_real ≤ 24879108095804 := by
    rw [hS]
    constructor
    · have : (24879108095803 : ℝ) ^ 2 ≤ (√2 * 17592186044416) ^ 2 := by rw [mul_pow, sqrt2_sq]; norm_num
      nlinarith [sqrt_nonneg 2]
    · have : (√2 * 17592186044416) ^ 2 ≤ (24879108095804 : ℝ) ^ 2 := by rw [mul_pow, sqrt2_sq]; norm_num
      nlinarith [sqrt_nonneg 2]
  have h5s : (39337323868137 : ℝ) ≤ √5 * S_real ∧ √5 * S_real ≤ 39337323868138 := by
    rw [hS]
    constructor
    · have : (39337323868137 : ℝ) ^ 2 ≤ (√5 * 17592186044416) ^ 2 := by
        rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
      nlinarith [sqrt_nonneg 5]
    · have : (√5 * 17592186044416) ^ 2 ≤ (39337323868138 : ℝ) ^ 2 := by
        rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
      nlinarith [sqrt_nonneg 5]
  have h2 : (10872568911860 : ℝ) ≤ tau * S_real ∧ tau * S_real ≤ 10872568911861 := by
    unfold tau; rw [hS] at h5s ⊢; constructor <;> linarith [h5s.1, h5s.2]
  have h1 : (13830121296582 : ℝ) ≤ √tau * S_real ∧ √tau * S_real ≤ 13830121296583 := by
    have ht0 : 0 ≤ tau := tau_pos.le
    rw [hS] at h2 ⊢
    constructor
    · have : (13830121296582 : ℝ) ^ 2 ≤ (√tau * 17592186044416) ^ 2 := by
        rw [mul_pow, sq_sqrt ht0]; nlinarith [h2.1]
      nlinarith [sqrt_nonneg tau]
    · have : (√tau * 17592186044416) ^ 2 ≤ (13830121296583 : ℝ) ^ 2 := by
        rw [mul_pow, sq_sqrt ht0]; nlinarith [h2.2]
      nlinarith [sqrt_nonneg tau]
  have h3 : (8547485029820 : ℝ) ≤ (√tau * tau) * S_real ∧ (√tau * tau) * S_real ≤ 8547485029823 := by
    have hm := mul_iv44 (by norm_num) (by norm_num) h1 h2
    rw [hS] at hm ⊢
    exact ⟨le_trans (by norm_num) hm.1, le_trans hm.2 (by norm_num)⟩
  have h5 : (19558745106890 : ℝ) ≤ (√2 * √tau) * S_real ∧ (√2 * √tau) * S_real ≤ 19558745106894 := by
    have hm := mul_iv44 (by norm_num) (by norm_num) h4 h1
    rw [hS] at hm ⊢
    exact ⟨le_trans (by norm_num) hm.1, le_trans hm.2 (by norm_num)⟩
  have h6 : (15376134412988 : ℝ) ≤ (√2 * tau) * S_real ∧ (√2 * tau) * S_real ≤ 15376134412991 := by
    have hm := mul_iv44 (by norm_num) (by norm_num) h4 h2
    rw [hS] at hm ⊢
    exact ⟨le_trans (by norm_num) hm.1, le_trans hm.2 (by norm_num)⟩
  have h7 : (12087969253352 : ℝ) ≤ (√2 * (√tau * tau)) * S_real ∧
      (√2 * (√tau * tau)) * S_real ≤ 12087969253357 := by
    have hm := mul_iv44 (by norm_num) (by norm_num) h4 h3
    rw [hS] at hm ⊢
    exact ⟨le_trans (by norm_num) hm.1, le_trans hm.2 (by norm_num)⟩
  have e0 := enclTerm44_sound a.c0 17592186044416 17592186044416 1 h0
  have e1 := enclTerm44_sound a.c1 13830121296582 13830121296583 (√tau) h1
  have e2 := enclTerm44_sound a.c2 10872568911860 10872568911861 tau h2
  have e3 := enclTerm44_sound a.c3 8547485029820  8547485029823 (√tau * tau) h3
  have e4 := enclTerm44_sound a.c4 24879108095803 24879108095804 (√2) h4
  have e5 := enclTerm44_sound a.c5 19558745106890 19558745106894 (√2 * √tau) h5
  have e6 := enclTerm44_sound a.c6 15376134412988 15376134412991 (√2 * tau) h6
  have e7 := enclTerm44_sound a.c7 12087969253352 12087969253357 (√2 * (√tau * tau)) h7
  simp only [Iv.Mem, encl44, KInt.eval, Int.cast_add]
  constructor
  · linarith [e0.1, e1.1, e2.1, e3.1, e4.1, e5.1, e6.1, e7.1]
  · linarith [e0.2, e1.2, e2.2, e3.2, e4.2, e5.2, e6.2, e7.2]

/-- Pure-integer contact metadata matching `contactSpecs`. -/
def cSpecI (m : Fin 24) : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × ℤ :=
  match m.val with
  | 0  => (0, 1, 2, 2, 3, 0) | 1  => (0, 1, 2, 2, 3, 2)
  | 2  => (0, 2, 3, 3, 0, 3) | 3  => (0, 2, 3, 3, 0, 7)
  | 4  => (0, 3, 0, 1, 0, 0) | 5  => (0, 3, 0, 1, 0, 2)
  | 6  => (1, 0, 2, 2, 3, 0) | 7  => (1, 0, 2, 2, 3, 2)
  | 8  => (1, 2, 0, 1, 0, 0) | 9  => (1, 2, 0, 1, 0, 2)
  | 10 => (1, 3, 3, 3, 0, 3) | 11 => (1, 3, 3, 3, 0, 7)
  | 12 => (2, 0, 3, 3, 0, 3) | 13 => (2, 0, 3, 3, 0, 7)
  | 14 => (2, 1, 0, 1, 0, 0) | 15 => (2, 1, 0, 1, 0, 2)
  | 16 => (2, 3, 2, 2, 3, 0) | 17 => (2, 3, 2, 2, 3, 2)
  | 18 => (3, 0, 0, 1, 0, 0) | 19 => (3, 0, 0, 1, 0, 2)
  | 20 => (3, 1, 3, 3, 0, 3) | 21 => (3, 1, 3, 3, 0, 7)
  | 22 => (3, 2, 2, 2, 3, 0) | _  => (3, 2, 2, 2, 3, 2)

lemma cSpecI_match (m : Fin 24) :
    let s := cSpecI m
    s.1 = (contactSpecs m).i ∧ s.2.1 = (contactSpecs m).j ∧ s.2.2.1 = (contactSpecs m).e ∧
    s.2.2.2.1 = (contactSpecs m).A ∧ s.2.2.2.2.1 = (contactSpecs m).B ∧
    ((s.2.2.2.2.2 : ℝ) / 10) = (contactSpecs m).t := by
  fin_cases m <;> simp [cSpecI, contactSpecs] <;> norm_num

def contactP44 (m : Fin 24) : Iv3 :=
  let s := cSpecI m
  let vA := candVertsKI s.1 s.2.2.2.1
  let vB := candVertsKI s.1 s.2.2.2.2.1
  let t10 := s.2.2.2.2.2
  let kP : KVec3 :=
    ((vA.1.smul (10 - t10)).add (vB.1.smul t10),
     (vA.2.1.smul (10 - t10)).add (vB.2.1.smul t10),
     (vA.2.2.smul (10 - t10)).add (vB.2.2.smul t10))
  (idivNat (encl44 kP.1) 20, idivNat (encl44 kP.2.1) 20, idivNat (encl44 kP.2.2) 20)

def contactN44 (m : Fin 24) : Iv3 :=
  let s := cSpecI m
  let kN := candNormalKI s.2.1 s.2.2.1
  (idivNat (encl44 kN.1) 4, idivNat (encl44 kN.2.1) 4, idivNat (encl44 kN.2.2) 4)

def contactO44 (m : Fin 24) (o : Fin 3) : Iv3 :=
  let s := cSpecI m
  let kO := candNormalKI s.2.1 (otherEdge s.2.2.1 o)
  (idivNat (encl44 kO.1) 4, idivNat (encl44 kO.2.1) 4, idivNat (encl44 kO.2.2) 4)

lemma contactP44_mem (m : Fin 24) : (contactP44 m).Mem (contactP m) := by
  have hm := cSpecI_match m
  rcases hm with ⟨hi, _, _, hA, hB, ht⟩
  have hcomp : ∀ (k : Fin 3),
      (((kVGet (candVertsKI (cSpecI m).1 (cSpecI m).2.2.2.1) k).smul (10 - (cSpecI m).2.2.2.2.2)).add
        ((kVGet (candVertsKI (cSpecI m).1 (cSpecI m).2.2.2.2.1) k).smul (cSpecI m).2.2.2.2.2)).eval / 20 =
      contactP m k := by
    intro k
    rw [KInt.eval_add, KInt.eval_smul, KInt.eval_smul, Int.cast_sub]
    have h1 : (kVGet (candVertsKI (cSpecI m).1 (cSpecI m).2.2.2.1) k).eval =
        2 * candVerts (contactSpecs m).i (contactSpecs m).A k := by
      have := congrFun (candVertsKI_eval (cSpecI m).1 (cSpecI m).2.2.2.1) k
      simpa [kVecEval, hi, hA] using this
    have h2 : (kVGet (candVertsKI (cSpecI m).1 (cSpecI m).2.2.2.2.1) k).eval =
        2 * candVerts (contactSpecs m).i (contactSpecs m).B k := by
      have := congrFun (candVertsKI_eval (cSpecI m).1 (cSpecI m).2.2.2.2.1) k
      simpa [kVecEval, hi, hB] using this
    rw [h1, h2]; unfold contactP; rw [← ht]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← hcomp 0]; exact idivNat_mem (encl44_mem _) (by decide)
  · rw [← hcomp 1]; exact idivNat_mem (encl44_mem _) (by decide)
  · rw [← hcomp 2]; exact idivNat_mem (encl44_mem _) (by decide)

lemma contactN44_mem (m : Fin 24) : (contactN44 m).Mem (contactN m) := by
  have hm := cSpecI_match m
  rcases hm with ⟨_, hj, he, _, _, _⟩
  have hcomp : ∀ k : Fin 3, (kVGet (candNormalKI (cSpecI m).2.1 (cSpecI m).2.2.1) k).eval / 4 = contactN m k := by
    intro k
    have := congrFun (candNormalKI_eval (cSpecI m).2.1 (cSpecI m).2.2.1) k
    simp only [kVecEval] at this
    rw [this, hj, he]; unfold contactN; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← hcomp 0]; exact idivNat_mem (encl44_mem _) (by decide)
  · rw [← hcomp 1]; exact idivNat_mem (encl44_mem _) (by decide)
  · rw [← hcomp 2]; exact idivNat_mem (encl44_mem _) (by decide)

lemma contactO44_mem (m : Fin 24) (o : Fin 3) : (contactO44 m o).Mem (contactO m o) := by
  have hm := cSpecI_match m
  rcases hm with ⟨_, hj, he, _, _, _⟩
  have hcomp : ∀ k : Fin 3,
      (kVGet (candNormalKI (cSpecI m).2.1 (otherEdge (cSpecI m).2.2.1 o)) k).eval / 4 = contactO m o k := by
    intro k
    have := congrFun (candNormalKI_eval (cSpecI m).2.1 (otherEdge (cSpecI m).2.2.1 o)) k
    simp only [kVecEval] at this
    rw [this, hj, he]; unfold contactO; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← hcomp 0]; exact idivNat_mem (encl44_mem _) (by decide)
  · rw [← hcomp 1]; exact idivNat_mem (encl44_mem _) (by decide)
  · rw [← hcomp 2]; exact idivNat_mem (encl44_mem _) (by decide)

/-- Precomputed contact data for fast O(1) lookup during `checkW`. -/
structure ContactData where
  i : Fin 4
  j : Fin 4
  P : Iv3
  N : Iv3
  O0 : Iv3
  O1 : Iv3
  O2 : Iv3
  Pnorm : ℤ
  Nnorm : ℤ
  O0norm : ℤ
  O1norm : ℤ
  O2norm : ℤ
  deriving Inhabited

def mkContactData (m : Fin 24) : ContactData :=
  let s := cSpecI m
  let P := contactP44 m
  let N := contactN44 m
  let O0 := contactO44 m 0
  let O1 := contactO44 m 1
  let O2 := contactO44 m 2
  ⟨s.1, s.2.1, P, N, O0, O1, O2,
   iv3NormHi P, iv3NormHi N, iv3NormHi O0, iv3NormHi O1, iv3NormHi O2⟩

def contactTable : Array ContactData :=
  Array.ofFn mkContactData

lemma contactTable_get (m : Fin 24) : contactTable[m.val]! = mkContactData m := by
  have hm : m.val < contactTable.size := by simp [contactTable]
  rw [getElem!_pos contactTable m.val hm]
  simp [contactTable]

/-! ### Section 3: 5-term alternating series and Rodrigues / left-Jacobian interval enclosures -/

def altser5A (t2 : Iv) : Iv :=
  let s0 : Iv := (S_int, S_int)
  let s1 := isub s0 (idivNat t2 6)
  let p2 := imul t2 t2
  let s2 := iadd s1 (idivNat p2 120)
  let p3 := imul p2 t2
  let s3 := isub s2 (idivNat p3 5040)
  let p4 := imul p3 t2
  let s4 := iadd s3 (idivNat p4 362880)
  let p5 := imul p4 t2
  let r5 := idivNat p5 39916800
  (s4.1 - r5.2, s4.2)

def altser5B (t2 : Iv) : Iv :=
  let s0 := ivRat 1 2
  let s1 := isub s0 (idivNat t2 24)
  let p2 := imul t2 t2
  let s2 := iadd s1 (idivNat p2 720)
  let p3 := imul p2 t2
  let s3 := isub s2 (idivNat p3 40320)
  let p4 := imul p3 t2
  let s4 := iadd s3 (idivNat p4 3628800)
  let p5 := imul p4 t2
  let r5 := idivNat p5 479001600
  (s4.1 - r5.2, s4.2)

def altser5C (t2 : Iv) : Iv :=
  let s0 := ivRat 1 6
  let s1 := isub s0 (idivNat t2 120)
  let p2 := imul t2 t2
  let s2 := iadd s1 (idivNat p2 5040)
  let p3 := imul p2 t2
  let s3 := isub s2 (idivNat p3 362880)
  let p4 := imul p3 t2
  let s4 := iadd s3 (idivNat p4 39916800)
  let p5 := imul p4 t2
  let r5 := idivNat p5 6227020800
  (s4.1 - r5.2, s4.2)

lemma altser5A_mem {t2 : Iv} {s : ℝ} (hs : 0 ≤ s) (ht2 : t2.Mem s) : (altser5A t2).Mem (rodA s) := by
  have hb := rodA_bounds hs
  have hS := S_real_pos
  have hs0 : Iv.Mem (S_int, S_int) 1 := by simp [Iv.Mem, S_real]
  have hp2 : (imul t2 t2).Mem (s ^ 2) := by rw [sq]; exact imul_mem ht2 ht2
  have hp3 : (imul (imul t2 t2) t2).Mem (s ^ 3) := by rw [pow_succ]; exact imul_mem hp2 ht2
  have hp4 : (imul (imul (imul t2 t2) t2) t2).Mem (s ^ 4) := by rw [pow_succ]; exact imul_mem hp3 ht2
  have hp5 : (imul (imul (imul (imul t2 t2) t2) t2) t2).Mem (s ^ 5) := by rw [pow_succ]; exact imul_mem hp4 ht2
  have hs4 := iadd_mem (isub_mem (iadd_mem (isub_mem hs0 (idivNat_mem ht2 (by decide : (0 : ℤ) < 6)))
    (idivNat_mem hp2 (by decide : (0 : ℤ) < 120)))
    (idivNat_mem hp3 (by decide : (0 : ℤ) < 5040)))
    (idivNat_mem hp4 (by decide : (0 : ℤ) < 362880))
  have hr5 := idivNat_mem hp5 (by decide : (0 : ℤ) < 39916800)
  simp only [Iv.Mem, altser5A, Int.cast_sub] at hs4 hr5 ⊢
  constructor
  · have := mul_le_mul_of_nonneg_right hb.1 hS.le
    push_cast at hs4 hr5; linarith
  · have := mul_le_mul_of_nonneg_right hb.2 hS.le
    push_cast at hs4; linarith

lemma altser5B_mem {t2 : Iv} {s : ℝ} (hs : 0 ≤ s) (ht2 : t2.Mem s) : (altser5B t2).Mem (rodB s) := by
  have hb := rodB_bounds hs
  have hS := S_real_pos
  have hs0 : (ivRat 1 2).Mem (1 / 2 : ℝ) := by simpa using ivRat_mem 1 (by decide : (0 : ℤ) < 2)
  have hp2 : (imul t2 t2).Mem (s ^ 2) := by rw [sq]; exact imul_mem ht2 ht2
  have hp3 : (imul (imul t2 t2) t2).Mem (s ^ 3) := by rw [pow_succ]; exact imul_mem hp2 ht2
  have hp4 : (imul (imul (imul t2 t2) t2) t2).Mem (s ^ 4) := by rw [pow_succ]; exact imul_mem hp3 ht2
  have hp5 : (imul (imul (imul (imul t2 t2) t2) t2) t2).Mem (s ^ 5) := by rw [pow_succ]; exact imul_mem hp4 ht2
  have hs4 := iadd_mem (isub_mem (iadd_mem (isub_mem hs0 (idivNat_mem ht2 (by decide : (0 : ℤ) < 24)))
    (idivNat_mem hp2 (by decide : (0 : ℤ) < 720)))
    (idivNat_mem hp3 (by decide : (0 : ℤ) < 40320)))
    (idivNat_mem hp4 (by decide : (0 : ℤ) < 3628800))
  have hr5 := idivNat_mem hp5 (by decide : (0 : ℤ) < 479001600)
  simp only [Iv.Mem, altser5B, Int.cast_sub] at hs4 hr5 ⊢
  constructor
  · have := mul_le_mul_of_nonneg_right hb.1 hS.le
    push_cast at hs4 hr5; linarith
  · have := mul_le_mul_of_nonneg_right hb.2 hS.le
    push_cast at hs4; linarith

lemma altser5C_mem {t2 : Iv} {s : ℝ} (hs : 0 ≤ s) (ht2 : t2.Mem s) : (altser5C t2).Mem (rodC s) := by
  have hb := rodC_bounds hs
  have hS := S_real_pos
  have hs0 : (ivRat 1 6).Mem (1 / 6 : ℝ) := by simpa using ivRat_mem 1 (by decide : (0 : ℤ) < 6)
  have hp2 : (imul t2 t2).Mem (s ^ 2) := by rw [sq]; exact imul_mem ht2 ht2
  have hp3 : (imul (imul t2 t2) t2).Mem (s ^ 3) := by rw [pow_succ]; exact imul_mem hp2 ht2
  have hp4 : (imul (imul (imul t2 t2) t2) t2).Mem (s ^ 4) := by rw [pow_succ]; exact imul_mem hp3 ht2
  have hp5 : (imul (imul (imul (imul t2 t2) t2) t2) t2).Mem (s ^ 5) := by rw [pow_succ]; exact imul_mem hp4 ht2
  have hs4 := iadd_mem (isub_mem (iadd_mem (isub_mem hs0 (idivNat_mem ht2 (by decide : (0 : ℤ) < 120)))
    (idivNat_mem hp2 (by decide : (0 : ℤ) < 5040)))
    (idivNat_mem hp3 (by decide : (0 : ℤ) < 362880)))
    (idivNat_mem hp4 (by decide : (0 : ℤ) < 39916800))
  have hr5 := idivNat_mem hp5 (by decide : (0 : ℤ) < 6227020800)
  simp only [Iv.Mem, altser5C, Int.cast_sub] at hs4 hr5 ⊢
  constructor
  · have := mul_le_mul_of_nonneg_right hb.1 hS.le
    push_cast at hs4 hr5; linarith
  · have := mul_le_mul_of_nonneg_right hb.2 hS.le
    push_cast at hs4; linarith

def ivId33 : Iv33 :=
  (((S_int, S_int), (0, 0), (0, 0)),
   ((0, 0), (S_int, S_int), (0, 0)),
   ((0, 0), (0, 0), (S_int, S_int)))

lemma ivId33_mem : ivId33.Mem (1 : M3) := by
  simp [Iv33.Mem, ivId33, Iv.Mem, S_real]

/-- Interval enclosure of `(rodMat w, leftJac w)`. -/
def rodIv (w : Iv3) : Iv33 × Iv33 :=
  let w0 := w.1; let w1 := w.2.1; let w2 := w.2.2
  let w00 := isqr w0; let w11 := isqr w1; let w22 := isqr w2
  let t2 := iadd (iadd w00 w11) w22
  let A := altser5A t2; let B := altser5B t2; let C := altser5C t2
  let nw0 := ineg w0; let nw1 := ineg w1; let nw2 := ineg w2
  let w01 := imul w0 w1; let w02 := imul w0 w2; let w12 := imul w1 w2
  let d00 := ineg (iadd w11 w22); let d11 := ineg (iadd w00 w22); let d22 := ineg (iadd w00 w11)
  let one : Iv := (S_int, S_int)
  let E : Iv33 :=
    ((iadd one (imul B d00), iadd (imul A nw2) (imul B w01), iadd (imul A w1) (imul B w02)),
     (iadd (imul A w2) (imul B w01), iadd one (imul B d11), iadd (imul A nw0) (imul B w12)),
     (iadd (imul A nw1) (imul B w02), iadd (imul A w0) (imul B w12), iadd one (imul B d22)))
  let Jl : Iv33 :=
    ((iadd one (imul C d00), iadd (imul B nw2) (imul C w01), iadd (imul B w1) (imul C w02)),
     (iadd (imul B w2) (imul C w01), iadd one (imul C d11), iadd (imul B nw0) (imul C w12)),
     (iadd (imul B nw1) (imul C w02), iadd (imul B w0) (imul C w12), iadd one (imul C d22)))
  (E, Jl)

lemma rodIv_mem {w : Iv3} {v : Vec3} (hw : w.Mem v) :
    (rodIv w).1.Mem (rodMat v) ∧ (rodIv w).2.Mem (leftJac v) := by
  have h00 := isqr_mem hw.1; have h11 := isqr_mem hw.2.1; have h22 := isqr_mem hw.2.2
  have ht2 : (iadd (iadd (isqr w.1) (isqr w.2.1)) (isqr w.2.2)).Mem (dot v v) := by
    have : dot v v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by simp [dot]; ring
    rw [this]; exact iadd_mem (iadd_mem h00 h11) h22
  have hA := altser5A_mem (dot_nonneg v) ht2
  have hB := altser5B_mem (dot_nonneg v) ht2
  have hC := altser5C_mem (dot_nonneg v) ht2
  have h1 : Iv.Mem (S_int, S_int) 1 := by simp [Iv.Mem, S_real]
  have h01 := imul_mem hw.1 hw.2.1; have h02 := imul_mem hw.1 hw.2.2; have h12 := imul_mem hw.2.1 hw.2.2
  have hd00 := ineg_mem (iadd_mem h11 h22)
  have hd11 := ineg_mem (iadd_mem h00 h22)
  have hd22 := ineg_mem (iadd_mem h00 h11)
  have hnw0 := ineg_mem hw.1; have hnw1 := ineg_mem hw.2.1; have hnw2 := ineg_mem hw.2.2
  have hEeq : ∀ a b : Fin 3, (rodMat v) a b =
      (1 : M3) a b + rodA (dot v v) * hat v a b + rodB (dot v v) * (hat v * hat v) a b := by
    intro a b; rw [rodMat_eq_rodAB]; simp
  have hJeq : ∀ a b : Fin 3, (leftJac v) a b =
      (1 : M3) a b + rodB (dot v v) * hat v a b + rodC (dot v v) * (hat v * hat v) a b := by
    intro a b; unfold leftJac; simp
  have hW2 : ∀ a b : Fin 3, (hat v * hat v) a b =
      match a, b with
      | 0, 0 => -(v 1 ^ 2 + v 2 ^ 2) | 0, 1 => v 0 * v 1 | 0, 2 => v 0 * v 2
      | 1, 0 => v 0 * v 1 | 1, 1 => -(v 0 ^ 2 + v 2 ^ 2) | 1, 2 => v 1 * v 2
      | 2, 0 => v 0 * v 2 | 2, 1 => v 1 * v 2 | 2, 2 => -(v 0 ^ 2 + v 1 ^ 2) := by
    intro a b; fin_cases a <;> fin_cases b <;>
      simp [hat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEeq 0 0, hW2 0 0]; simp only [Matrix.one_apply_eq, hat, Matrix.of_apply, Matrix.cons_val_zero, mul_zero, add_zero]; exact iadd_mem h1 (imul_mem hB hd00)
    · rw [hEeq 0 1, hW2 0 1]; simp only [Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1), zero_add]; change Iv.Mem _ (rodA (dot v v) * (-v 2) + rodB (dot v v) * (v 0 * v 1)); exact iadd_mem (imul_mem hA hnw2) (imul_mem hB h01)
    · rw [hEeq 0 2, hW2 0 2]; simp only [Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2), zero_add]; change Iv.Mem _ (rodA (dot v v) * (v 1) + rodB (dot v v) * (v 0 * v 2)); exact iadd_mem (imul_mem hA hw.2.1) (imul_mem hB h02)
    · rw [hEeq 1 0, hW2 1 0]; simp only [Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0), zero_add]; change Iv.Mem _ (rodA (dot v v) * (v 2) + rodB (dot v v) * (v 0 * v 1)); exact iadd_mem (imul_mem hA hw.2.2) (imul_mem hB h01)
    · rw [hEeq 1 1, hW2 1 1]; simp only [Matrix.one_apply_eq]; change Iv.Mem _ (1 + rodA (dot v v) * 0 + rodB (dot v v) * -(v 0 ^ 2 + v 2 ^ 2)); simp only [mul_zero, add_zero]; exact iadd_mem h1 (imul_mem hB hd11)
    · rw [hEeq 1 2, hW2 1 2]; simp only [Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2), zero_add]; change Iv.Mem _ (rodA (dot v v) * (-v 0) + rodB (dot v v) * (v 1 * v 2)); exact iadd_mem (imul_mem hA hnw0) (imul_mem hB h12)
    · rw [hEeq 2 0, hW2 2 0]; simp only [Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0), zero_add]; change Iv.Mem _ (rodA (dot v v) * (-v 1) + rodB (dot v v) * (v 0 * v 2)); exact iadd_mem (imul_mem hA hnw1) (imul_mem hB h02)
    · rw [hEeq 2 1, hW2 2 1]; simp only [Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1), zero_add]; change Iv.Mem _ (rodA (dot v v) * (v 0) + rodB (dot v v) * (v 1 * v 2)); exact iadd_mem (imul_mem hA hw.1) (imul_mem hB h12)
    · rw [hEeq 2 2, hW2 2 2]; simp only [Matrix.one_apply_eq]; change Iv.Mem _ (1 + rodA (dot v v) * 0 + rodB (dot v v) * -(v 0 ^ 2 + v 1 ^ 2)); simp only [mul_zero, add_zero]; exact iadd_mem h1 (imul_mem hB hd22)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hJeq 0 0, hW2 0 0]; simp only [Matrix.one_apply_eq, hat, Matrix.of_apply, Matrix.cons_val_zero, mul_zero, add_zero]; exact iadd_mem h1 (imul_mem hC hd00)
    · rw [hJeq 0 1, hW2 0 1]; simp only [Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1), zero_add]; change Iv.Mem _ (rodB (dot v v) * (-v 2) + rodC (dot v v) * (v 0 * v 1)); exact iadd_mem (imul_mem hB hnw2) (imul_mem hC h01)
    · rw [hJeq 0 2, hW2 0 2]; simp only [Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2), zero_add]; change Iv.Mem _ (rodB (dot v v) * (v 1) + rodC (dot v v) * (v 0 * v 2)); exact iadd_mem (imul_mem hB hw.2.1) (imul_mem hC h02)
    · rw [hJeq 1 0, hW2 1 0]; simp only [Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0), zero_add]; change Iv.Mem _ (rodB (dot v v) * (v 2) + rodC (dot v v) * (v 0 * v 1)); exact iadd_mem (imul_mem hB hw.2.2) (imul_mem hC h01)
    · rw [hJeq 1 1, hW2 1 1]; simp only [Matrix.one_apply_eq]; change Iv.Mem _ (1 + rodB (dot v v) * 0 + rodC (dot v v) * -(v 0 ^ 2 + v 2 ^ 2)); simp only [mul_zero, add_zero]; exact iadd_mem h1 (imul_mem hC hd11)
    · rw [hJeq 1 2, hW2 1 2]; simp only [Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2), zero_add]; change Iv.Mem _ (rodB (dot v v) * (-v 0) + rodC (dot v v) * (v 1 * v 2)); exact iadd_mem (imul_mem hB hnw0) (imul_mem hC h12)
    · rw [hJeq 2 0, hW2 2 0]; simp only [Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0), zero_add]; change Iv.Mem _ (rodB (dot v v) * (-v 1) + rodC (dot v v) * (v 0 * v 2)); exact iadd_mem (imul_mem hB hnw1) (imul_mem hC h02)
    · rw [hJeq 2 1, hW2 2 1]; simp only [Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1), zero_add]; change Iv.Mem _ (rodB (dot v v) * (v 0) + rodC (dot v v) * (v 1 * v 2)); exact iadd_mem (imul_mem hB hw.1) (imul_mem hC h12)
    · rw [hJeq 2 2, hW2 2 2]; simp only [Matrix.one_apply_eq]; change Iv.Mem _ (1 + rodB (dot v v) * 0 + rodC (dot v v) * -(v 0 ^ 2 + v 1 ^ 2)); simp only [mul_zero, add_zero]; exact iadd_mem h1 (imul_mem hC hd22)

/-! ### Section 4: Exact dyadic integer boxes `k * (3 / 10240)` and leaf checks `O`, `C`, `W` -/

/-- Flat 9-integer vector for O(1) box representation. -/
structure Vec9I where
  x0 : ℤ
  x1 : ℤ
  x2 : ℤ
  x3 : ℤ
  x4 : ℤ
  x5 : ℤ
  x6 : ℤ
  x7 : ℤ
  x8 : ℤ

def Vec9I.get (v : Vec9I) (a : Fin 9) : ℤ :=
  match a.val with
  | 0 => v.x0 | 1 => v.x1 | 2 => v.x2 | 3 => v.x3 | 4 => v.x4
  | 5 => v.x5 | 6 => v.x6 | 7 => v.x7 | _ => v.x8

def Vec9I.set (v : Vec9I) (a : Fin 9) (val : ℤ) : Vec9I :=
  match a.val with
  | 0 => { v with x0 := val } | 1 => { v with x1 := val } | 2 => { v with x2 := val }
  | 3 => { v with x3 := val } | 4 => { v with x4 := val } | 5 => { v with x5 := val }
  | 6 => { v with x6 := val } | 7 => { v with x7 := val } | _ => { v with x8 := val }

lemma Vec9I.get_set_eq (v : Vec9I) (a : Fin 9) (val : ℤ) : (v.set a val).get a = val := by
  fin_cases a <;> rfl

lemma Vec9I.get_set_ne (v : Vec9I) {a b : Fin 9} (h : b ≠ a) (val : ℤ) :
    (v.set a val).get b = v.get b := by
  fin_cases a <;> fin_cases b <;> first | contradiction | rfl

/-- Grid step `3 / 10240` (`512 * (3 / 10240) = 3 / 20 = 0.15`). -/
noncomputable def gridStep : ℝ := 3 / 10240

/-- Real box corresponding to integer bounds `(lo, hi)`. -/
noncomputable def iboxToBox (lo hi : Vec9I) : Box :=
  ⟨fun a => (lo.get a : ℝ) * gridStep, fun a => (hi.get a : ℝ) * gridStep⟩

def rootLo : Vec9I := ⟨-512, -512, -512, -512, -512, -512, -512, -512, -512⟩
def rootHi : Vec9I := ⟨512, 512, 512, 512, 512, 512, 512, 512, 512⟩

lemma iboxToBox_root : iboxToBox rootLo rootHi = shellBox (3 / 20) := by
  unfold iboxToBox shellBox gridStep rootLo rootHi
  congr 1 <;> (funext a; fin_cases a <;> simp [Vec9I.get] <;> norm_num)

lemma iboxToBox_lower (lo hi : Vec9I) (v : Fin 9) (mid : ℤ) (_hmid : mid ≤ hi.get v) :
    iboxToBox lo (hi.set v mid) = boxLower (iboxToBox lo hi) v ((mid : ℝ) * gridStep) := by
  unfold iboxToBox boxLower
  congr 1; funext a
  by_cases ha : a = v
  · subst ha; rw [Vec9I.get_set_eq, Function.update_self]
  · rw [Vec9I.get_set_ne _ ha, Function.update_of_ne ha]

lemma iboxToBox_upper (lo hi : Vec9I) (v : Fin 9) (mid : ℤ) (_hmid : lo.get v ≤ mid) :
    iboxToBox (lo.set v mid) hi = boxUpper (iboxToBox lo hi) v ((mid : ℝ) * gridStep) := by
  unfold iboxToBox boxUpper
  congr 1; funext a
  by_cases ha : a = v
  · subst ha; rw [Vec9I.get_set_eq, Function.update_self]
  · rw [Vec9I.get_set_ne _ ha, Function.update_of_ne ha]

/-- `O` leaf check: min `|ω|²` over box `> (3 / 20)²`. -/
def checkO (lo hi : Vec9I) : Bool :=
  let d (l h : ℤ) : ℤ := if 0 < l then l else if h < 0 then -h else 0
  let s := (d lo.x0 hi.x0) ^ 2 + (d lo.x1 hi.x1) ^ 2 + (d lo.x2 hi.x2) ^ 2 +
           (d lo.x3 hi.x3) ^ 2 + (d lo.x4 hi.x4) ^ 2 + (d lo.x5 hi.x5) ^ 2 +
           (d lo.x6 hi.x6) ^ 2 + (d lo.x7 hi.x7) ^ 2 + (d lo.x8 hi.x8) ^ 2
  decide (262144 < s)

lemma checkO_sound {lo hi : Vec9I} (h : checkO lo hi = true) :
    LAtom.out.Holds n4LocalModel rhoIn (3 / 20) (iboxToBox lo hi) := by
  intro ω hω
  have hs : (262144 : ℤ) <
      (if 0 < lo.x0 then lo.x0 else if hi.x0 < 0 then -hi.x0 else 0) ^ 2 +
      (if 0 < lo.x1 then lo.x1 else if hi.x1 < 0 then -hi.x1 else 0) ^ 2 +
      (if 0 < lo.x2 then lo.x2 else if hi.x2 < 0 then -hi.x2 else 0) ^ 2 +
      (if 0 < lo.x3 then lo.x3 else if hi.x3 < 0 then -hi.x3 else 0) ^ 2 +
      (if 0 < lo.x4 then lo.x4 else if hi.x4 < 0 then -hi.x4 else 0) ^ 2 +
      (if 0 < lo.x5 then lo.x5 else if hi.x5 < 0 then -hi.x5 else 0) ^ 2 +
      (if 0 < lo.x6 then lo.x6 else if hi.x6 < 0 then -hi.x6 else 0) ^ 2 +
      (if 0 < lo.x7 then lo.x7 else if hi.x7 < 0 then -hi.x7 else 0) ^ 2 +
      (if 0 < lo.x8 then lo.x8 else if hi.x8 < 0 then -hi.x8 else 0) ^ 2 := by
    simpa [checkO] using h
  have hcoord : ∀ a : Fin 9,
      (((if 0 < lo.get a then lo.get a else if hi.get a < 0 then -hi.get a else 0) : ℤ) : ℝ) ^ 2 * gridStep ^ 2 ≤
        ω a ^ 2 := by
    intro a
    have hm := hω a
    simp only [iboxToBox] at hm
    have hg : 0 < gridStep := by unfold gridStep; norm_num
    split_ifs with h1 h2
    · have h1R : (0 : ℝ) < (lo.get a : ℝ) := Int.cast_pos.2 h1
      have hpos : (lo.get a : ℝ) * gridStep ≤ ω a := hm.1
      have hlg : 0 < (lo.get a : ℝ) * gridStep := mul_pos h1R hg
      nlinarith
    · have h2R : (hi.get a : ℝ) < 0 := Int.cast_lt_zero.2 h2
      have hneg : ω a ≤ (hi.get a : ℝ) * gridStep := hm.2
      have hhg : (hi.get a : ℝ) * gridStep < 0 := mul_neg_of_neg_of_pos h2R hg
      simp only [Int.cast_neg]; nlinarith
    · simp [sq_nonneg]
  have hsR : (262144 : ℝ) <
      ∑ a : Fin 9, (((if 0 < lo.get a then lo.get a else if hi.get a < 0 then -hi.get a else 0) : ℤ) : ℝ) ^ 2 := by
    have : (262144 : ℝ) <
        ((if 0 < lo.x0 then lo.x0 else if hi.x0 < 0 then -hi.x0 else 0 : ℤ) : ℝ) ^ 2 +
        ((if 0 < lo.x1 then lo.x1 else if hi.x1 < 0 then -hi.x1 else 0 : ℤ) : ℝ) ^ 2 +
        ((if 0 < lo.x2 then lo.x2 else if hi.x2 < 0 then -hi.x2 else 0 : ℤ) : ℝ) ^ 2 +
        ((if 0 < lo.x3 then lo.x3 else if hi.x3 < 0 then -hi.x3 else 0 : ℤ) : ℝ) ^ 2 +
        ((if 0 < lo.x4 then lo.x4 else if hi.x4 < 0 then -hi.x4 else 0 : ℤ) : ℝ) ^ 2 +
        ((if 0 < lo.x5 then lo.x5 else if hi.x5 < 0 then -hi.x5 else 0 : ℤ) : ℝ) ^ 2 +
        ((if 0 < lo.x6 then lo.x6 else if hi.x6 < 0 then -hi.x6 else 0 : ℤ) : ℝ) ^ 2 +
        ((if 0 < lo.x7 then lo.x7 else if hi.x7 < 0 then -hi.x7 else 0 : ℤ) : ℝ) ^ 2 +
        ((if 0 < lo.x8 then lo.x8 else if hi.x8 < 0 then -hi.x8 else 0 : ℤ) : ℝ) ^ 2 := by
      exact_mod_cast hs
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Vec9I.get, Fin.isValue, Fin.val_zero, Fin.val_succ] at this ⊢
    linarith
  have hsum : (∑ a : Fin 9, (((if 0 < lo.get a then lo.get a else if hi.get a < 0 then -hi.get a else 0) : ℤ) : ℝ) ^ 2) *
      gridStep ^ 2 ≤ nsq ω := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun a _ => hcoord a
  have hstep : (3 / 20 : ℝ) ^ 2 = 262144 * gridStep ^ 2 := by unfold gridStep; norm_num
  have hg2 : 0 < gridStep ^ 2 := by unfold gridStep; norm_num
  rw [hstep]
  nlinarith

/-- `C` leaf check: max `|ω|²` over box `≤ rhoIn²`. -/
def checkC (lo hi : Vec9I) : Bool :=
  let d (l h : ℤ) : ℤ := max (max (-l) l) (max (-h) h)
  let s := (d lo.x0 hi.x0) ^ 2 + (d lo.x1 hi.x1) ^ 2 + (d lo.x2 hi.x2) ^ 2 +
           (d lo.x3 hi.x3) ^ 2 + (d lo.x4 hi.x4) ^ 2 + (d lo.x5 hi.x5) ^ 2 +
           (d lo.x6 hi.x6) ^ 2 + (d lo.x7 hi.x7) ^ 2 + (d lo.x8 hi.x8) ^ 2
  decide (s * 56250000 ≤ 294545000000)

-- Note: 9 * 2500^2 = 56250000, and 53^2 * 10240^2 = 2809 * 104857600 = 294544998400!
-- Use the EXACT integer constant 294544998400!
def checkCExact (lo hi : Vec9I) : Bool :=
  let d (l h : ℤ) : ℤ := max (max (-l) l) (max (-h) h)
  let s := (d lo.x0 hi.x0) ^ 2 + (d lo.x1 hi.x1) ^ 2 + (d lo.x2 hi.x2) ^ 2 +
           (d lo.x3 hi.x3) ^ 2 + (d lo.x4 hi.x4) ^ 2 + (d lo.x5 hi.x5) ^ 2 +
           (d lo.x6 hi.x6) ^ 2 + (d lo.x7 hi.x7) ^ 2 + (d lo.x8 hi.x8) ^ 2
  decide (s * 56250000 ≤ 294544998400)

lemma checkCExact_sound {lo hi : Vec9I} (h : checkCExact lo hi = true) :
    LAtom.center.Holds n4LocalModel rhoIn (3 / 20) (iboxToBox lo hi) := by
  intro ω hω
  let d (l h : ℤ) : ℤ := max (max (-l) l) (max (-h) h)
  have hs : ((d lo.x0 hi.x0) ^ 2 + (d lo.x1 hi.x1) ^ 2 + (d lo.x2 hi.x2) ^ 2 +
             (d lo.x3 hi.x3) ^ 2 + (d lo.x4 hi.x4) ^ 2 + (d lo.x5 hi.x5) ^ 2 +
             (d lo.x6 hi.x6) ^ 2 + (d lo.x7 hi.x7) ^ 2 + (d lo.x8 hi.x8) ^ 2) * 56250000 ≤
            294544998400 := by
    simpa [checkCExact, d] using h
  have hcoord : ∀ a : Fin 9, ω a ^ 2 ≤ ((d (lo.get a) (hi.get a) : ℤ) : ℝ) ^ 2 * gridStep ^ 2 := by
    intro a
    have hm := hω a; simp only [iboxToBox] at hm
    have hg : 0 < gridStep := by unfold gridStep; norm_num
    have hl1 : -(lo.get a : ℝ) ≤ (d (lo.get a) (hi.get a) : ℝ) := by
      exact_mod_cast (le_max_left (-lo.get a) (lo.get a)).trans (le_max_left _ _)
    have hh2 : (hi.get a : ℝ) ≤ (d (lo.get a) (hi.get a) : ℝ) := by
      exact_mod_cast (le_max_right (-hi.get a) (hi.get a)).trans (le_max_right _ _)
    have habs : -(d (lo.get a) (hi.get a) : ℝ) * gridStep ≤ ω a ∧
        ω a ≤ (d (lo.get a) (hi.get a) : ℝ) * gridStep := by
      constructor <;> nlinarith [hm.1, hm.2]
    nlinarith
  have hsum : nsq ω ≤ (∑ a : Fin 9, ((d (lo.get a) (hi.get a) : ℤ) : ℝ) ^ 2) * gridStep ^ 2 := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun a _ => hcoord a
  have hsR : (∑ a : Fin 9, ((d (lo.get a) (hi.get a) : ℤ) : ℝ) ^ 2) * 56250000 ≤ 294544998400 := by
    have : (((d lo.x0 hi.x0 : ℤ) : ℝ) ^ 2 + ((d lo.x1 hi.x1 : ℤ) : ℝ) ^ 2 + ((d lo.x2 hi.x2 : ℤ) : ℝ) ^ 2 +
            ((d lo.x3 hi.x3 : ℤ) : ℝ) ^ 2 + ((d lo.x4 hi.x4 : ℤ) : ℝ) ^ 2 + ((d lo.x5 hi.x5 : ℤ) : ℝ) ^ 2 +
            ((d lo.x6 hi.x6 : ℤ) : ℝ) ^ 2 + ((d lo.x7 hi.x7 : ℤ) : ℝ) ^ 2 + ((d lo.x8 hi.x8 : ℤ) : ℝ) ^ 2) *
            56250000 ≤ 294544998400 := by exact_mod_cast hs
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Vec9I.get, Fin.isValue, Fin.val_zero, Fin.val_succ]
    linarith
  have hrel : (∑ a : Fin 9, ((d (lo.get a) (hi.get a) : ℤ) : ℝ) ^ 2) * gridStep ^ 2 ≤ rhoIn ^ 2 := by
    unfold gridStep rhoIn; linarith
  exact hsum.trans hrel

/-- Upper bound on `√(rsq_k) * (3 / 10240) * S` for integer `rsq_k ≥ 0`. -/
def blockRadHi (r0 r1 r2 : ℤ) : ℤ :=
  let rsq := (r0 * r0 + r1 * r1 + r2 * r2).toNat
  let num := rsq * 9 * S_nat * S_nat
  let rt := Nat.sqrt num
  let rt' : ℤ := if rt * rt < num then (rt + 1 : ℤ) else (rt : ℤ)
  cdiv rt' 10240

lemma blockRadHi_nonneg (r0 r1 r2 : ℤ) : (0 : ℤ) ≤ blockRadHi r0 r1 r2 := by
  unfold blockRadHi
  dsimp only
  set num := (r0 * r0 + r1 * r1 + r2 * r2).toNat * 9 * S_nat * S_nat
  set rt := Nat.sqrt num
  set rt' : ℤ := if rt * rt < num then (rt + 1 : ℤ) else (rt : ℤ)
  have h1 : (0 : ℤ) ≤ rt' := by simp only [rt']; split_ifs <;> positivity
  have h2 := le_cdiv_mul rt' (by decide : (0 : ℤ) < 10240)
  have h1R : (0 : ℝ) ≤ (rt' : ℝ) := Int.cast_nonneg h1
  have : (0 : ℝ) ≤ (cdiv rt' 10240 : ℝ) := by push_cast at h2; linarith
  exact_mod_cast this

lemma blockRadHi_sound {r0 r1 r2 : ℤ} {d0 d1 d2 : ℝ}
    (h0 : |d0| ≤ (r0 : ℝ) * gridStep) (h1 : |d1| ≤ (r1 : ℝ) * gridStep) (h2 : |d2| ≤ (r2 : ℝ) * gridStep) :
    vnorm ![d0, d1, d2] * S_real ≤ (blockRadHi r0 r1 r2 : ℝ) := by
  set rsqZ : ℤ := r0 * r0 + r1 * r1 + r2 * r2
  have hrsq_nn : 0 ≤ rsqZ := by nlinarith [sq_nonneg r0, sq_nonneg r1, sq_nonneg r2]
  have hrsq_eq : (rsqZ.toNat : ℤ) = rsqZ := Int.toNat_of_nonneg hrsq_nn
  set num := rsqZ.toNat * 9 * S_nat * S_nat
  set rt := Nat.sqrt num
  set rt' : ℤ := if rt * rt < num then (rt + 1 : ℤ) else (rt : ℤ)
  have hrt_sq : (num : ℝ) ≤ (rt' : ℝ) ^ 2 := by
    simp only [rt']
    split_ifs with hlt
    · have : num ≤ (rt + 1) * (rt + 1) := (Nat.lt_succ_sqrt num).le
      have hnat : (num : ℝ) ≤ ((rt + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast (by simpa [sq] using this)
      simpa [Nat.cast_add, Int.cast_add] using hnat
    · push Not at hlt
      have : (num : ℝ) ≤ ((rt : ℕ) : ℝ) ^ 2 := by exact_mod_cast (by simpa [sq] using hlt)
      simpa using this
  have hnum_eq : (num : ℝ) = ((r0 : ℝ) ^ 2 + (r1 : ℝ) ^ 2 + (r2 : ℝ) ^ 2) * 9 * S_real ^ 2 := by
    have h1' : (rsqZ.toNat : ℝ) = (r0 : ℝ) ^ 2 + (r1 : ℝ) ^ 2 + (r2 : ℝ) ^ 2 := by
      have : ((rsqZ.toNat : ℤ) : ℝ) = (rsqZ : ℝ) := by exact_mod_cast hrsq_eq
      simp only [Int.cast_natCast, rsqZ, Int.cast_add, Int.cast_mul] at this
      linarith
    have hS : (S_nat : ℝ) = S_real := by unfold S_real S_int S_nat; norm_num
    simp only [num, Nat.cast_mul, Nat.cast_ofNat, hS, h1']; ring
  have hdot : dot ![d0, d1, d2] ![d0, d1, d2] ≤ ((r0 : ℝ) ^ 2 + (r1 : ℝ) ^ 2 + (r2 : ℝ) ^ 2) * gridStep ^ 2 := by
    have s0 : d0 ^ 2 ≤ ((r0 : ℝ) * gridStep) ^ 2 := by rw [← sq_abs d0]; nlinarith [abs_nonneg d0]
    have s1 : d1 ^ 2 ≤ ((r1 : ℝ) * gridStep) ^ 2 := by rw [← sq_abs d1]; nlinarith [abs_nonneg d1]
    have s2 : d2 ^ 2 ≤ ((r2 : ℝ) * gridStep) ^ 2 := by rw [← sq_abs d2]; nlinarith [abs_nonneg d2]
    simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith
  have hcdiv := le_cdiv_mul rt' (by decide : (0 : ℤ) < 10240)
  have hrt'_nn : (0 : ℝ) ≤ (rt' : ℝ) := by simp only [rt']; split_ifs <;> positivity
  have hbd_nn : (0 : ℝ) ≤ (blockRadHi r0 r1 r2 : ℝ) := Int.cast_nonneg (blockRadHi_nonneg r0 r1 r2)
  have hsq : (vnorm ![d0, d1, d2] * S_real) ^ 2 ≤ (blockRadHi r0 r1 r2 : ℝ) ^ 2 := by
    rw [mul_pow, vnorm_sq]
    have h10240 : (rt' : ℝ) ≤ (blockRadHi r0 r1 r2 : ℝ) * 10240 := by
      push_cast at hcdiv; simpa [blockRadHi, rt', rt, num, rsqZ] using hcdiv
    have hstep : gridStep ^ 2 = 9 / (10240 : ℝ) ^ 2 := by unfold gridStep; norm_num
    have hrt2 : (rt' : ℝ) ^ 2 ≤ ((blockRadHi r0 r1 r2 : ℝ) * 10240) ^ 2 := by nlinarith
    have hdotS : dot ![d0, d1, d2] ![d0, d1, d2] * S_real ^ 2 ≤ (num : ℝ) / (10240 : ℝ) ^ 2 := by
      rw [hstep] at hdot
      rw [hnum_eq]
      have := mul_le_mul_of_nonneg_right hdot (sq_nonneg S_real)
      linarith
    nlinarith
  nlinarith [mul_nonneg (vnorm_nonneg ![d0, d1, d2]) S_real_pos.le]

/-- Precomputed `ivRat (3 * k) 10240` for `k ∈ [-512, 512]` (index `k + 512`). -/
def coordIvTable : Array Iv :=
  Array.ofFn (n := 1025) fun i => ivRat (3 * ((i.val : ℤ) - 512)) 10240

@[inline] def coordIv (k : ℤ) : Iv :=
  if -512 ≤ k && k ≤ 512 then coordIvTable[(k + 512).toNat]! else ivRat (3 * k) 10240

lemma coordIv_mem (k : ℤ) : (coordIv k).Mem ((k : ℝ) * gridStep) := by
  have heq : (k : ℝ) * gridStep = ((3 * k : ℤ) : ℝ) / ((10240 : ℤ) : ℝ) := by
    unfold gridStep; push_cast; ring
  rw [heq]
  unfold coordIv
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hlt : (k + 512).toNat < 1025 := by omega
    have hidx : coordIvTable[(k + 512).toNat]! = ivRat (3 * ((((k + 512).toNat : ℤ) - 512))) 10240 := by
      simp [coordIvTable, hlt]
    have hk : (((k + 512).toNat : ℤ) - 512) = k := by omega
    rw [hidx, hk]
    exact ivRat_mem (3 * k) (by decide)
  · exact ivRat_mem (3 * k) (by decide)

/-- Standalone loop for weighted leaf verification (abstract over center/radius intervals). -/
def checkWLoop (getE getJT : Fin 4 → Iv33) (getDn : Fin 4 → ℤ)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 : ℤ)
    (rem : List (Fin 24 × ℤ)) (valHi : ℤ)
    (g0 g1 g2 g3 g4 g5 g6 g7 g8 : Iv) : Bool :=
  match rem with
  | [] =>
    let ab (g : Iv) : ℤ := max (-g.1) g.2
    let tot := valHi +
      cdiv (ab g0 * d0) S_int + cdiv (ab g1 * d1) S_int + cdiv (ab g2 * d2) S_int +
      cdiv (ab g3 * d3) S_int + cdiv (ab g4 * d4) S_int + cdiv (ab g5 * d5) S_int +
      cdiv (ab g6 * d6) S_int + cdiv (ab g7 * d7) S_int + cdiv (ab g8 * d8) S_int
    decide (tot < 0)
  | (m, w) :: rest =>
    if !(0 < w) then false else
    let cd := contactTable[m.val]!
    let Ei := getE cd.i; let Ej := getE cd.j
    let Pw := imv Ei cd.P; let nw := imv Ej cd.N
    let L := getDn cd.i + getDn cd.j
    let wOk (O : Iv3) (Onorm : ℤ) : Bool :=
      let ow := imv Ej O
      let dpLo := (idot ow Pw).1
      let op := cdiv (Onorm * cd.Pnorm) S_int
      let bnd := cdiv (op * L) S_int
      decide (bnd < dpLo)
    if !(wOk cd.O0 cd.O0norm && wOk cd.O1 cd.O1norm && wOk cd.O2 cd.O2norm) then false else
    let hcHi := -(idot nw Pw).1
    let npHi := cdiv (cd.Nnorm * cd.Pnorm) S_int
    let L2Hi := cdiv (L * L) S_int
    let remHi := cdiv (npHi * L2Hi) (2 * S_int)
    let termHi := cdiv (w * (hcHi + remHi)) S_int
    let x1 := icross Pw nw
    let x2 : Iv3 := (ineg x1.1, ineg x1.2.1, ineg x1.2.2)
    let wIv : Iv := (w, w)
    let addG (q : Fin 4) (xv : Iv3) (g0 g1 g2 g3 g4 g5 g6 g7 g8 : Iv) :=
      match q.val with
      | 0 => (g0, g1, g2, g3, g4, g5, g6, g7, g8)
      | 1 =>
        let gv := imv (getJT 1) xv
        (isub g0 (imul wIv gv.1), isub g1 (imul wIv gv.2.1), isub g2 (imul wIv gv.2.2),
         g3, g4, g5, g6, g7, g8)
      | 2 =>
        let gv := imv (getJT 2) xv
        (g0, g1, g2,
         isub g3 (imul wIv gv.1), isub g4 (imul wIv gv.2.1), isub g5 (imul wIv gv.2.2),
         g6, g7, g8)
      | _ =>
        let gv := imv (getJT 3) xv
        (g0, g1, g2, g3, g4, g5,
         isub g6 (imul wIv gv.1), isub g7 (imul wIv gv.2.1), isub g8 (imul wIv gv.2.2))
    let (g0, g1, g2, g3, g4, g5, g6, g7, g8) := addG cd.i x1 g0 g1 g2 g3 g4 g5 g6 g7 g8
    let (g0, g1, g2, g3, g4, g5, g6, g7, g8) := addG cd.j x2 g0 g1 g2 g3 g4 g5 g6 g7 g8
    checkWLoop getE getJT getDn d0 d1 d2 d3 d4 d5 d6 d7 d8 rest (valHi + termHi) g0 g1 g2 g3 g4 g5 g6 g7 g8

/-- Helper: check one weighted leaf `(lo, hi, ms)`.
    Requires `lo.get a ≤ hi.get a`, `(lo.get a + hi.get a) % 2 = 0`, `-512 ≤ lo.get a`, `hi.get a ≤ 512`. -/
@[inline] def pick4 {α : Type} (x0 x1 x2 x3 : α) (q : Fin 4) : α :=
  match q.val with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3

@[inline] def pick9 {α : Type} (x0 x1 x2 x3 x4 x5 x6 x7 x8 : α) (a : Fin 9) : α :=
  match a.val with
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4
  | 5 => x5 | 6 => x6 | 7 => x7 | _ => x8

def checkWBox (lo hi : Vec9I) : Bool :=
  (-512 ≤ lo.x0 && lo.x0 ≤ hi.x0 && hi.x0 ≤ 512 && (lo.x0 + hi.x0) % 2 == 0) &&
  (-512 ≤ lo.x1 && lo.x1 ≤ hi.x1 && hi.x1 ≤ 512 && (lo.x1 + hi.x1) % 2 == 0) &&
  (-512 ≤ lo.x2 && lo.x2 ≤ hi.x2 && hi.x2 ≤ 512 && (lo.x2 + hi.x2) % 2 == 0) &&
  (-512 ≤ lo.x3 && lo.x3 ≤ hi.x3 && hi.x3 ≤ 512 && (lo.x3 + hi.x3) % 2 == 0) &&
  (-512 ≤ lo.x4 && lo.x4 ≤ hi.x4 && hi.x4 ≤ 512 && (lo.x4 + hi.x4) % 2 == 0) &&
  (-512 ≤ lo.x5 && lo.x5 ≤ hi.x5 && hi.x5 ≤ 512 && (lo.x5 + hi.x5) % 2 == 0) &&
  (-512 ≤ lo.x6 && lo.x6 ≤ hi.x6 && hi.x6 ≤ 512 && (lo.x6 + hi.x6) % 2 == 0) &&
  (-512 ≤ lo.x7 && lo.x7 ≤ hi.x7 && hi.x7 ≤ 512 && (lo.x7 + hi.x7) % 2 == 0) &&
  (-512 ≤ lo.x8 && lo.x8 ≤ hi.x8 && hi.x8 ≤ 512 && (lo.x8 + hi.x8) % 2 == 0)

def checkWCore (EJ1 EJ2 EJ3 : Iv33 × Iv33) (dn1 dn2 dn3 d0 d1 d2 d3 d4 d5 d6 d7 d8 : ℤ)
    (ms : List (Fin 24 × ℤ)) : Bool :=
  checkWLoop
    (pick4 ivId33 EJ1.1 EJ2.1 EJ3.1)
    (pick4 ivId33 (imT EJ1.2) (imT EJ2.2) (imT EJ3.2))
    (pick4 (0 : ℤ) dn1 dn2 dn3)
    d0 d1 d2 d3 d4 d5 d6 d7 d8
    ms 0 (0, 0) (0, 0) (0, 0) (0, 0) (0, 0) (0, 0) (0, 0) (0, 0) (0, 0)

def checkW (lo hi : Vec9I) (ms : List (Fin 24 × ℤ)) : Bool :=
  if checkWBox lo hi then
    checkWCore
      (rodIv (coordIv ((lo.x0 + hi.x0) / 2), coordIv ((lo.x1 + hi.x1) / 2), coordIv ((lo.x2 + hi.x2) / 2)))
      (rodIv (coordIv ((lo.x3 + hi.x3) / 2), coordIv ((lo.x4 + hi.x4) / 2), coordIv ((lo.x5 + hi.x5) / 2)))
      (rodIv (coordIv ((lo.x6 + hi.x6) / 2), coordIv ((lo.x7 + hi.x7) / 2), coordIv ((lo.x8 + hi.x8) / 2)))
      (blockRadHi ((hi.x0 - lo.x0) / 2) ((hi.x1 - lo.x1) / 2) ((hi.x2 - lo.x2) / 2))
      (blockRadHi ((hi.x3 - lo.x3) / 2) ((hi.x4 - lo.x4) / 2) ((hi.x5 - lo.x5) / 2))
      (blockRadHi ((hi.x6 - lo.x6) / 2) ((hi.x7 - lo.x7) / 2) ((hi.x8 - lo.x8) / 2))
      (coordIv ((hi.x0 - lo.x0) / 2)).2 (coordIv ((hi.x1 - lo.x1) / 2)).2 (coordIv ((hi.x2 - lo.x2) / 2)).2
      (coordIv ((hi.x3 - lo.x3) / 2)).2 (coordIv ((hi.x4 - lo.x4) / 2)).2 (coordIv ((hi.x5 - lo.x5) / 2)).2
      (coordIv ((hi.x6 - lo.x6) / 2)).2 (coordIv ((hi.x7 - lo.x7) / 2)).2 (coordIv ((hi.x8 - lo.x8) / 2)).2
      ms
  else false

/-! ### Section 5: Soundness of `checkW` -/

private lemma box_in_unit_ball {lo hi : Vec9I}
    (hb : ∀ a : Fin 9, -512 ≤ lo.get a ∧ hi.get a ≤ 512)
    {c d : Fin 9 → ℝ}
    (hc : ∀ a : Fin 9, c a = ((lo.get a + hi.get a : ℤ) : ℝ) / 2 * gridStep)
    (hω : (iboxToBox lo hi).Mem (fun a => c a + d a))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (q : Fin 4) :
    dot (line3 (omegaBlock c q) (omegaBlock d q) t) (line3 (omegaBlock c q) (omegaBlock d q) t) ≤ 1 := by
  have hcoord : ∀ a : Fin 9, |c a + t * d a| ≤ 3 / 20 := by
    intro a
    have hlo := (hb a).1; have hhi := (hb a).2
    have hloR : (-512 : ℝ) * gridStep ≤ (lo.get a : ℝ) * gridStep :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) (by unfold gridStep; norm_num)
    have hhiR : (hi.get a : ℝ) * gridStep ≤ (512 : ℝ) * gridStep :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) (by unfold gridStep; norm_num)
    have h512 : (512 : ℝ) * gridStep = 3 / 20 := by unfold gridStep; norm_num
    have hcd := hω a; simp only [iboxToBox] at hcd
    have hc_mem : -(3 / 20 : ℝ) ≤ c a ∧ c a ≤ 3 / 20 := by
      rw [hc a]; push_cast; constructor <;> nlinarith [hloR, hhiR, h512]
    have hcd_mem : -(3 / 20 : ℝ) ≤ c a + d a ∧ c a + d a ≤ 3 / 20 := by
      constructor <;> linarith [hcd.1, hcd.2, hloR, hhiR, h512]
    have hconv : c a + t * d a = (1 - t) * c a + t * (c a + d a) := by ring
    rw [hconv, abs_le]
    constructor <;> nlinarith [ht.1, ht.2, hc_mem.1, hc_mem.2, hcd_mem.1, hcd_mem.2]
  have hsq : ∀ a : Fin 9, (c a + t * d a) ^ 2 ≤ (3 / 20 : ℝ) ^ 2 := fun a => by
    rw [← sq_abs]; nlinarith [hcoord a, abs_nonneg (c a + t * d a)]
  fin_cases q
  · simp [omegaBlock, line3, dot]
  · simp only [omegaBlock, line3, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [hsq 0, hsq 1, hsq 2]
  · simp only [omegaBlock, line3, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [hsq 3, hsq 4, hsq 5]
  · simp only [omegaBlock, line3, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [hsq 6, hsq 7, hsq 8]

set_option maxHeartbeats 800000 in
private lemma checkWLoop_sound
    {lo hi : Vec9I} {c : Fin 9 → ℝ}
    {getE getJT : Fin 4 → Iv33} {getDn : Fin 4 → ℤ} {dI : Fin 9 → ℤ}
    (hgetE : ∀ q : Fin 4, (getE q).Mem (localE c q))
    (hgetJT : ∀ q : Fin 4, (getJT q).Mem (leftJac (omegaBlock c q))ᵀ)
    (hgetDn_nn : ∀ q : Fin 4, (0 : ℤ) ≤ getDn q)
    (hgetDn_le : ∀ ω, (iboxToBox lo hi).Mem ω → ∀ q : Fin 4,
      vnorm (omegaBlock (fun a => ω a - c a) q) * S_real ≤ (getDn q : ℝ))
    (hdI : ∀ ω, (iboxToBox lo hi).Mem ω → ∀ a : Fin 9, |ω a - c a| * S_real ≤ (dI a : ℝ))
    (hball_all : ∀ ω, (iboxToBox lo hi).Mem ω → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q : Fin 4,
      dot (line3 (omegaBlock c q) (omegaBlock (fun a => ω a - c a) q) t)
          (line3 (omegaBlock c q) (omegaBlock (fun a => ω a - c a) q) t) ≤ 1)
    (rem : List (Fin 24 × ℤ)) :
    ∀ (valHi : ℤ) (g0 g1 g2 g3 g4 g5 g6 g7 g8 : Iv)
      (valAcc : ℝ) (gAcc : Fin 9 → ℝ),
      valAcc * S_real ≤ (valHi : ℝ) →
      (g0.Mem (gAcc 0) ∧ g1.Mem (gAcc 1) ∧ g2.Mem (gAcc 2) ∧
       g3.Mem (gAcc 3) ∧ g4.Mem (gAcc 4) ∧ g5.Mem (gAcc 5) ∧
       g6.Mem (gAcc 6) ∧ g7.Mem (gAcc 7) ∧ g8.Mem (gAcc 8)) →
      checkWLoop getE getJT getDn (dI 0) (dI 1) (dI 2) (dI 3) (dI 4) (dI 5) (dI 6) (dI 7) (dI 8)
        rem valHi g0 g1 g2 g3 g4 g5 g6 g7 g8 = true →
      (∀ mw ∈ rem, 0 < (mw.2 : ℝ) / S_real ∧ n4LocalModel.wedge (iboxToBox lo hi) mw.1) ∧
      (∀ ω, (iboxToBox lo hi).Mem ω →
        valAcc + (∑ a : Fin 9, gAcc a * (ω a - c a)) +
          ((rem.map fun mw => ((mw.2 : ℝ) / S_real) * n4LocalModel.h mw.1 ω).sum) < 0) := by
  induction rem with
  | nil =>
    intro valHi g0 g1 g2 g3 g4 g5 g6 g7 g8 valAcc gAcc hval hg hres
    refine ⟨by simp, ?_⟩
    intro ω hω
    simp only [List.map_nil, List.sum_nil, add_zero]
    simp only [checkWLoop, decide_eq_true_eq] at hres
    have hterm : ∀ (a : Fin 9) (ga : Iv), ga.Mem (gAcc a) →
        gAcc a * (ω a - c a) * S_real ≤ (cdiv (max (-ga.1) ga.2 * dI a) S_int : ℝ) := by
      intro a ga hga
      have hab : |gAcc a| * S_real ≤ (max (-ga.1) ga.2 : ℝ) := by
        have h1 : -(ga.1 : ℝ) ≤ (max (-ga.1) ga.2 : ℝ) := by exact_mod_cast le_max_left (-ga.1) ga.2
        have h2 : (ga.2 : ℝ) ≤ (max (-ga.1) ga.2 : ℝ) := by exact_mod_cast le_max_right (-ga.1) ga.2
        rw [← abs_of_pos S_real_pos, ← abs_mul, abs_le]
        constructor <;> nlinarith [hga.1, hga.2, S_real_pos]
      have hd : |ω a - c a| * S_real ≤ (dI a : ℝ) := hdI ω hω a
      have hmul : (|gAcc a| * S_real) * (|ω a - c a| * S_real) ≤
          (max (-ga.1) ga.2 : ℝ) * (dI a : ℝ) :=
        mul_le_mul hab hd (mul_nonneg (abs_nonneg _) S_real_pos.le)
          (le_trans (mul_nonneg (abs_nonneg _) S_real_pos.le) hab)
      have hcdiv := le_cdiv_mul (max (-ga.1) ga.2 * dI a) S_int_pos
      have hprod : gAcc a * (ω a - c a) ≤ |gAcc a| * |ω a - c a| := by
        rw [← abs_mul]; exact le_abs_self _
      have h1 : gAcc a * (ω a - c a) * S_real * S_real ≤ (|gAcc a| * S_real) * (|ω a - c a| * S_real) := by
        have := mul_le_mul_of_nonneg_right hprod (sq_nonneg S_real)
        nlinarith
      have h2 : (max (-ga.1) ga.2 : ℝ) * (dI a : ℝ) ≤ (cdiv (max (-ga.1) ga.2 * dI a) S_int : ℝ) * S_real := by
        simpa [Int.cast_mul, S_real] using hcdiv
      nlinarith [S_real_pos]
    have htotR : (valHi : ℝ) +
        (cdiv (max (-g0.1) g0.2 * dI 0) S_int : ℝ) +
        (cdiv (max (-g1.1) g1.2 * dI 1) S_int : ℝ) +
        (cdiv (max (-g2.1) g2.2 * dI 2) S_int : ℝ) +
        (cdiv (max (-g3.1) g3.2 * dI 3) S_int : ℝ) +
        (cdiv (max (-g4.1) g4.2 * dI 4) S_int : ℝ) +
        (cdiv (max (-g5.1) g5.2 * dI 5) S_int : ℝ) +
        (cdiv (max (-g6.1) g6.2 * dI 6) S_int : ℝ) +
        (cdiv (max (-g7.1) g7.2 * dI 7) S_int : ℝ) +
        (cdiv (max (-g8.1) g8.2 * dI 8) S_int : ℝ) < 0 := by
      exact_mod_cast hres
    have hsum_eq : (∑ a : Fin 9, gAcc a * (ω a - c a)) * S_real =
        gAcc 0 * (ω 0 - c 0) * S_real + gAcc 1 * (ω 1 - c 1) * S_real + gAcc 2 * (ω 2 - c 2) * S_real +
        gAcc 3 * (ω 3 - c 3) * S_real + gAcc 4 * (ω 4 - c 4) * S_real + gAcc 5 * (ω 5 - c 5) * S_real +
        gAcc 6 * (ω 6 - c 6) * S_real + gAcc 7 * (ω 7 - c 7) * S_real + gAcc 8 * (ω 8 - c 8) * S_real := by
      have hs : (∑ a : Fin 9, gAcc a * (ω a - c a)) =
          gAcc 0 * (ω 0 - c 0) + gAcc 1 * (ω 1 - c 1) + gAcc 2 * (ω 2 - c 2) +
          gAcc 3 * (ω 3 - c 3) + gAcc 4 * (ω 4 - c 4) + gAcc 5 * (ω 5 - c 5) +
          gAcc 6 * (ω 6 - c 6) + gAcc 7 * (ω 7 - c 7) + gAcc 8 * (ω 8 - c 8) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
        change gAcc 0 * (ω 0 - c 0) + (gAcc 1 * (ω 1 - c 1) + (gAcc 2 * (ω 2 - c 2) +
          (gAcc 3 * (ω 3 - c 3) + (gAcc 4 * (ω 4 - c 4) + (gAcc 5 * (ω 5 - c 5) +
          (gAcc 6 * (ω 6 - c 6) + (gAcc 7 * (ω 7 - c 7) + gAcc 8 * (ω 8 - c 8)))))))) = _
        ring
      rw [hs]; ring
    have hneg : (valAcc + ∑ a : Fin 9, gAcc a * (ω a - c a)) * S_real < 0 := by
      rw [add_mul, hsum_eq]
      linarith [hval, htotR,
        hterm 0 g0 hg.1, hterm 1 g1 hg.2.1, hterm 2 g2 hg.2.2.1,
        hterm 3 g3 hg.2.2.2.1, hterm 4 g4 hg.2.2.2.2.1, hterm 5 g5 hg.2.2.2.2.2.1,
        hterm 6 g6 hg.2.2.2.2.2.2.1, hterm 7 g7 hg.2.2.2.2.2.2.2.1, hterm 8 g8 hg.2.2.2.2.2.2.2.2]
    nlinarith [S_real_pos]
  | cons mw rest ih =>
    intro valHi g0 g1 g2 g3 g4 g5 g6 g7 g8 valAcc gAcc hval hg hres
    rcases mw with ⟨m, w⟩
    simp only [checkWLoop] at hres
    by_cases hwpos : (0 : ℤ) < w
    swap
    · simp [hwpos] at hres
    simp only [hwpos, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
    split at hres
    · cases hres
    rename_i hwedge
    -- Extract w > 0 and wedge checks
    have hwR : 0 < (w : ℝ) / S_real := div_pos (Int.cast_pos.2 hwpos) S_real_pos
    have hcd : contactTable[m.val]! = mkContactData m := contactTable_get m
    rw [hcd] at hwedge hres
    have hm := cSpecI_match m
    have hi_eq : (mkContactData m).i = (contactSpecs m).i := hm.1
    have hj_eq : (mkContactData m).j = (contactSpecs m).j := hm.2.1
    set i := (contactSpecs m).i
    set j := (contactSpecs m).j
    set Pw := imv (getE i) (contactP44 m)
    set nw := imv (getE j) (contactN44 m)
    have hPw : Pw.Mem ((localE c i).mulVec (contactP m)) := imv_mem (hgetE i) (contactP44_mem m)
    have hnw : nw.Mem ((localE c j).mulVec (contactN m)) := imv_mem (hgetE j) (contactN44_mem m)
    set L : ℤ := getDn i + getDn j
    have hL_nn : (0 : ℤ) ≤ L := add_nonneg (hgetDn_nn i) (hgetDn_nn j)
    -- 1. Prove wedge soundness for m
    have hgetDn : ∀ ω, (iboxToBox lo hi).Mem ω → ∀ q : Fin 4,
        vnorm (omegaBlock (fun a => ω a - c a) q) ≤ (getDn q : ℝ) / S_real := by
      intro ω hω q
      rw [le_div_iff₀ S_real_pos]
      exact hgetDn_le ω hω q
    have hwedge_m : n4LocalModel.wedge (iboxToBox lo hi) m := by
      rw [Bool.not_eq_true'] at hwedge
      have hwT := Bool.eq_true_of_not_eq_false hwedge
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwT
      apply contact_wedge_of_center (iboxToBox lo hi) c m (fun q => (getDn q : ℝ) / S_real) hgetDn
      intro o
      rw [hi_eq, hj_eq] at hwT
      have ho_check :
          cdiv (cdiv (iv3NormHi (contactO44 m o) * iv3NormHi (contactP44 m)) S_int * L) S_int <
            (idot (imv (getE j) (contactO44 m o)) Pw).1 := by
        fin_cases o
        · simpa [mkContactData, Pw, L, i, j] using hwT.1.1
        · simpa [mkContactData, Pw, L, i, j] using hwT.1.2
        · simpa [mkContactData, Pw, L, i, j] using hwT.2
      have how : (imv (getE j) (contactO44 m o)).Mem ((localE c j).mulVec (contactO m o)) :=
        imv_mem (hgetE j) (contactO44_mem m o)
      have hdp := (idot_mem how hPw).1
      have hOn := iv3NormHi_sound (contactO44_mem m o)
      have hPn := iv3NormHi_sound (contactP44_mem m)
      have hop_c := le_cdiv_mul (iv3NormHi (contactO44 m o) * iv3NormHi (contactP44 m)) S_int_pos
      have hbnd_c := le_cdiv_mul (cdiv (iv3NormHi (contactO44 m o) * iv3NormHi (contactP44 m)) S_int * L) S_int_pos
      have hOP : vnorm (contactO m o) * vnorm (contactP m) * S_real ≤
          (cdiv (iv3NormHi (contactO44 m o) * iv3NormHi (contactP44 m)) S_int : ℝ) := by
        have h1 : (vnorm (contactO m o) * S_real) * (vnorm (contactP m) * S_real) ≤
            (iv3NormHi (contactO44 m o) : ℝ) * (iv3NormHi (contactP44 m) : ℝ) :=
          mul_le_mul hOn hPn (mul_nonneg (vnorm_nonneg _) S_real_pos.le)
            (Int.cast_nonneg (iv3NormHi_nonneg _))
        simp only [Int.cast_mul, S_real] at hop_c h1 ⊢
        nlinarith [S_real_pos]
      have hOPL : vnorm (contactO m o) * vnorm (contactP m) * ((L : ℝ) / S_real) * S_real ≤
          (cdiv (cdiv (iv3NormHi (contactO44 m o) * iv3NormHi (contactP44 m)) S_int * L) S_int : ℝ) := by
        have h1 : (vnorm (contactO m o) * vnorm (contactP m) * S_real) * (L : ℝ) ≤
            (cdiv (iv3NormHi (contactO44 m o) * iv3NormHi (contactP44 m)) S_int : ℝ) * (L : ℝ) :=
          mul_le_mul_of_nonneg_right hOP (Int.cast_nonneg hL_nn)
        simp only [Int.cast_mul, S_real] at hbnd_c h1 ⊢
        have hcancel : vnorm (contactO m o) * vnorm (contactP m) * ((L : ℝ) / (S_int : ℝ)) * (S_int : ℝ) =
            vnorm (contactO m o) * vnorm (contactP m) * (L : ℝ) := by
          field_simp [S_real_pos.ne']
        rw [hcancel]; nlinarith [S_real_pos]
      have ho_R : (cdiv (cdiv (iv3NormHi (contactO44 m o) * iv3NormHi (contactP44 m)) S_int * L) S_int : ℝ) <
          ((idot (imv (getE j) (contactO44 m o)) Pw).1 : ℝ) := by exact_mod_cast ho_check
      have hL_split : (getDn i : ℝ) / S_real + (getDn j : ℝ) / S_real = (L : ℝ) / S_real := by
        simp only [L, Int.cast_add, add_div]
      rw [hL_split]
      have hlt : vnorm (contactO m o) * vnorm (contactP m) * ((L : ℝ) / S_real) * S_real <
          dot ((localE c j).mulVec (contactO m o)) ((localE c i).mulVec (contactP m)) * S_real := by
        linarith
      exact lt_of_mul_lt_mul_right hlt S_real_pos.le
    -- 2. Prove upper bound on valAcc + w/S * (h_m(c) + rem_m) and gradient enclosure
    set hcHi : ℤ := -(idot nw Pw).1
    set npHi : ℤ := cdiv (iv3NormHi (contactN44 m) * iv3NormHi (contactP44 m)) S_int
    set L2Hi : ℤ := cdiv (L * L) S_int
    set remHi : ℤ := cdiv (npHi * L2Hi) (2 * S_int)
    set termHi : ℤ := cdiv (w * (hcHi + remHi)) S_int
    set remR : ℝ := (1 / 2 : ℝ) * vnorm (contactN m) * vnorm (contactP m) * ((L : ℝ) / S_real) ^ 2
    have hhc : n4LocalModel.h m c * S_real ≤ (hcHi : ℝ) := by
      have := (idot_mem hnw hPw).1
      simp only [n4LocalModel, contactH, hcHi, Int.cast_neg]
      linarith
    have hrem : remR * S_real ≤ (remHi : ℝ) := by
      have hNn := iv3NormHi_sound (contactN44_mem m)
      have hPn := iv3NormHi_sound (contactP44_mem m)
      have hnp_c := le_cdiv_mul (iv3NormHi (contactN44 m) * iv3NormHi (contactP44 m)) S_int_pos
      have hL2_c := le_cdiv_mul (L * L) S_int_pos
      have hrem_c := le_cdiv_mul (npHi * L2Hi) (by have := S_int_pos; omega : (0 : ℤ) < 2 * S_int)
      have hNP : vnorm (contactN m) * vnorm (contactP m) * S_real ≤ (npHi : ℝ) := by
        have h1 : (vnorm (contactN m) * S_real) * (vnorm (contactP m) * S_real) ≤
            (iv3NormHi (contactN44 m) : ℝ) * (iv3NormHi (contactP44 m) : ℝ) :=
          mul_le_mul hNn hPn (mul_nonneg (vnorm_nonneg _) S_real_pos.le)
            (Int.cast_nonneg (iv3NormHi_nonneg _))
        simp only [Int.cast_mul, S_real] at hnp_c h1 ⊢
        nlinarith [S_real_pos]
      have hL2 : ((L : ℝ) / S_real) ^ 2 * S_real ≤ (L2Hi : ℝ) := by
        have hS := S_real_pos
        simp only [Int.cast_mul, S_real] at hL2_c ⊢
        have : ((L : ℝ) / (S_int : ℝ)) ^ 2 * (S_int : ℝ) * (S_int : ℝ) = (L : ℝ) * (L : ℝ) := by
          field_simp [hS.ne']
        nlinarith
      have hprod : (vnorm (contactN m) * vnorm (contactP m) * S_real) * (((L : ℝ) / S_real) ^ 2 * S_real) ≤
          (npHi : ℝ) * (L2Hi : ℝ) :=
        mul_le_mul hNP hL2 (mul_nonneg (sq_nonneg _) S_real_pos.le) (le_trans (mul_nonneg (mul_nonneg (vnorm_nonneg _) (vnorm_nonneg _)) S_real_pos.le) hNP)
      simp only [Int.cast_mul, Int.cast_ofNat, S_real] at hrem_c hprod ⊢
      have hEq : remR * (S_int : ℝ) * (2 * (S_int : ℝ)) =
          (vnorm (contactN m) * vnorm (contactP m) * (S_int : ℝ)) *
            (((L : ℝ) / (S_int : ℝ)) ^ 2 * (S_int : ℝ)) := by
        simp only [remR, S_real]; ring
      nlinarith [S_real_pos]
    have hterm_le : ((w : ℝ) / S_real) * (n4LocalModel.h m c + remR) * S_real ≤ (termHi : ℝ) := by
      have ht_c := le_cdiv_mul (w * (hcHi + remHi)) S_int_pos
      have hw0 : (0 : ℝ) ≤ (w : ℝ) := Int.cast_nonneg hwpos.le
      have h1 : (w : ℝ) * ((n4LocalModel.h m c + remR) * S_real) ≤ (w : ℝ) * ((hcHi : ℝ) + (remHi : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hw0
      simp only [Int.cast_mul, Int.cast_add, S_real] at ht_c h1 ⊢
      have hcancel : ((w : ℝ) / (S_int : ℝ)) * (n4LocalModel.h m c + remR) * (S_int : ℝ) * (S_int : ℝ) =
          (w : ℝ) * ((n4LocalModel.h m c + remR) * (S_int : ℝ)) := by
        field_simp [S_real_pos.ne']
      nlinarith [S_real_pos]
    -- Gradient update membership
    set x1 := icross Pw nw
    set x2 : Iv3 := (ineg x1.1, ineg x1.2.1, ineg x1.2.2)
    have hx1 : x1.Mem (cross ((localE c i).mulVec (contactP m)) ((localE c j).mulVec (contactN m))) :=
      icross_mem hPw hnw
    have hx2 : x2.Mem (cross ((localE c j).mulVec (contactN m)) ((localE c i).mulVec (contactP m))) := by
      have hskew : cross ((localE c j).mulVec (contactN m)) ((localE c i).mulVec (contactP m)) =
          -cross ((localE c i).mulVec (contactP m)) ((localE c j).mulVec (contactN m)) := by
        funext k; fin_cases k <;> simp [cross] <;> ring
      rw [hskew]
      exact ⟨ineg_mem hx1.1, ineg_mem hx1.2.1, ineg_mem hx1.2.2⟩
    have hwIv : Iv.Mem (w, w) ((w : ℝ) / S_real) := by
      simp only [Iv.Mem, div_mul_cancel₀ _ S_real_pos.ne']; exact ⟨le_refl _, le_refl _⟩
    set gAcc' : Fin 9 → ℝ := fun a => gAcc a + ((w : ℝ) / S_real) * contactGrad m c a
    -- Helper for one block's gradient update
    have haddG_mem : ∀ (q : Fin 4) (xv : Iv3) (vR : Vec3) (hxv : xv.Mem vR)
        (ga : Fin 9 → ℝ) (u0 u1 u2 u3 u4 u5 u6 u7 u8 : Iv),
        (u0.Mem (ga 0) ∧ u1.Mem (ga 1) ∧ u2.Mem (ga 2) ∧
         u3.Mem (ga 3) ∧ u4.Mem (ga 4) ∧ u5.Mem (ga 5) ∧
         u6.Mem (ga 6) ∧ u7.Mem (ga 7) ∧ u8.Mem (ga 8)) →
        let res := match q.val with
          | 0 => (u0, u1, u2, u3, u4, u5, u6, u7, u8)
          | 1 => let gv := imv (getJT 1) xv
                 (isub u0 (imul (w, w) gv.1), isub u1 (imul (w, w) gv.2.1), isub u2 (imul (w, w) gv.2.2),
                  u3, u4, u5, u6, u7, u8)
          | 2 => let gv := imv (getJT 2) xv
                 (u0, u1, u2,
                  isub u3 (imul (w, w) gv.1), isub u4 (imul (w, w) gv.2.1), isub u5 (imul (w, w) gv.2.2),
                  u6, u7, u8)
          | _ => let gv := imv (getJT 3) xv
                 (u0, u1, u2, u3, u4, u5,
                  isub u6 (imul (w, w) gv.1), isub u7 (imul (w, w) gv.2.1), isub u8 (imul (w, w) gv.2.2))
        let ga' : Fin 9 → ℝ := fun a =>
          ga a + ((w : ℝ) / S_real) * (if q = ⟨a.val / 3 + 1, by omega⟩ then
            -((leftJac (omegaBlock c q))ᵀ.mulVec vR ⟨a.val % 3, by omega⟩) else 0)
        res.1.Mem (ga' 0) ∧ res.2.1.Mem (ga' 1) ∧ res.2.2.1.Mem (ga' 2) ∧
        res.2.2.2.1.Mem (ga' 3) ∧ res.2.2.2.2.1.Mem (ga' 4) ∧ res.2.2.2.2.2.1.Mem (ga' 5) ∧
        res.2.2.2.2.2.2.1.Mem (ga' 6) ∧ res.2.2.2.2.2.2.2.1.Mem (ga' 7) ∧ res.2.2.2.2.2.2.2.2.Mem (ga' 8) := by
      intro q xv vR hxv ga u0 u1 u2 u3 u4 u5 u6 u7 u8 hu
      have hgv := imv_mem (hgetJT q) hxv
      fin_cases q
      · simp only [Fin.val_zero, Fin.isValue]; norm_num
        exact ⟨by simpa using hu.1, by simpa using hu.2.1, by simpa using hu.2.2.1,
               by simpa using hu.2.2.2.1, by simpa using hu.2.2.2.2.1, by simpa using hu.2.2.2.2.2.1,
               by simpa using hu.2.2.2.2.2.2.1, by simpa using hu.2.2.2.2.2.2.2.1, by simpa using hu.2.2.2.2.2.2.2.2⟩
      · simp only [Fin.val_one, Fin.isValue]; norm_num
        refine ⟨?_, ?_, ?_, by simpa using hu.2.2.2.1, by simpa using hu.2.2.2.2.1, by simpa using hu.2.2.2.2.2.1,
                by simpa using hu.2.2.2.2.2.2.1, by simpa using hu.2.2.2.2.2.2.2.1, by simpa using hu.2.2.2.2.2.2.2.2⟩
        · simpa [sub_eq_add_neg, mul_neg] using isub_mem hu.1 (imul_mem hwIv hgv.1)
        · simpa [sub_eq_add_neg, mul_neg] using isub_mem hu.2.1 (imul_mem hwIv hgv.2.1)
        · simpa [sub_eq_add_neg, mul_neg] using isub_mem hu.2.2.1 (imul_mem hwIv hgv.2.2)
      · simp only [Fin.val_two, Fin.isValue]; norm_num
        refine ⟨by simpa using hu.1, by simpa using hu.2.1, by simpa using hu.2.2.1,
                ?_, ?_, ?_,
                by simpa using hu.2.2.2.2.2.2.1, by simpa using hu.2.2.2.2.2.2.2.1, by simpa using hu.2.2.2.2.2.2.2.2⟩
        · simpa [sub_eq_add_neg, mul_neg] using isub_mem hu.2.2.2.1 (imul_mem hwIv hgv.1)
        · simpa [sub_eq_add_neg, mul_neg] using isub_mem hu.2.2.2.2.1 (imul_mem hwIv hgv.2.1)
        · simpa [sub_eq_add_neg, mul_neg] using isub_mem hu.2.2.2.2.2.1 (imul_mem hwIv hgv.2.2)
      · simp only [Fin.isValue]; norm_num
        refine ⟨by simpa using hu.1, by simpa using hu.2.1, by simpa using hu.2.2.1,
                by simpa using hu.2.2.2.1, by simpa using hu.2.2.2.2.1, by simpa using hu.2.2.2.2.2.1,
                ?_, ?_, ?_⟩
        · simpa [sub_eq_add_neg, mul_neg] using isub_mem hu.2.2.2.2.2.2.1 (imul_mem hwIv hgv.1)
        · simpa [sub_eq_add_neg, mul_neg] using isub_mem hu.2.2.2.2.2.2.2.1 (imul_mem hwIv hgv.2.1)
        · simpa [sub_eq_add_neg, mul_neg] using isub_mem hu.2.2.2.2.2.2.2.2 (imul_mem hwIv hgv.2.2)
    let ga1 : Fin 9 → ℝ := fun a =>
      gAcc a + ((w : ℝ) / S_real) * (if i = ⟨a.val / 3 + 1, by omega⟩ then
        -((leftJac (omegaBlock c i))ᵀ.mulVec (cross ((localE c i).mulVec (contactP m)) ((localE c j).mulVec (contactN m))) ⟨a.val % 3, by omega⟩) else 0)
    have hstep1 := haddG_mem i x1 _ hx1 gAcc g0 g1 g2 g3 g4 g5 g6 g7 g8 hg
    dsimp +zeta only at hstep1
    have hstep2 := haddG_mem j x2 _ hx2 ga1 _ _ _ _ _ _ _ _ _ hstep1
    dsimp +zeta only at hstep2
    have hgAcc'_eq : ∀ a : Fin 9,
        ga1 a + ((w : ℝ) / S_real) * (if j = ⟨a.val / 3 + 1, by omega⟩ then
            -((leftJac (omegaBlock c j))ᵀ.mulVec (cross ((localE c j).mulVec (contactN m)) ((localE c i).mulVec (contactP m))) ⟨a.val % 3, by omega⟩) else 0) =
          gAcc' a := by
      intro a; simp only [ga1, gAcc', contactGrad, Pi.neg_apply, i, j]; ring
    simp only [hgAcc'_eq] at hstep2
    have hval' : (valAcc + ((w : ℝ) / S_real) * (n4LocalModel.h m c + remR)) * S_real ≤
        ((valHi + termHi : ℤ) : ℝ) := by
      rw [add_mul, Int.cast_add]; linarith [hval, hterm_le]
    -- Apply IH!
    rw [hi_eq, hj_eq] at hres
    have hih := ih (valHi + termHi) _ _ _ _ _ _ _ _ _
      (valAcc + ((w : ℝ) / S_real) * (n4LocalModel.h m c + remR)) gAcc' hval' hstep2
      (by simpa [mkContactData, Pw, nw, L, hcHi, npHi, L2Hi, remHi, termHi, x1, x2, i, j] using hres)
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hmem
      · exact ⟨hwR, hwedge_m⟩
      · exact hih.1 x hmem
    · intro ω hω
      simp only [List.map_cons, List.sum_cons]
      have hihω := hih.2 ω hω
      -- Use contact_taylor_bound for m at (c, ω - c)!
      set d : Fin 9 → ℝ := fun a => ω a - c a
      have hω_eq : (fun a => c a + d a) = ω := by funext a; simp [d]
      have hball : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q : Fin 4,
          dot (line3 (omegaBlock c q) (omegaBlock d q) t) (line3 (omegaBlock c q) (omegaBlock d q) t) ≤ 1 :=
        hball_all ω hω
      have htay := contact_taylor_bound m c d hball
      rw [hω_eq] at htay
      have hdi := hgetDn ω hω i
      have hdj := hgetDn ω hω j
      have hdij : vnorm (omegaBlock d i) + vnorm (omegaBlock d j) ≤ (L : ℝ) / S_real := by
        have : (getDn i : ℝ) / S_real + (getDn j : ℝ) / S_real = (L : ℝ) / S_real := by
          simp only [L, Int.cast_add, add_div]
        linarith
      have hrem_le : (1 / 2 : ℝ) * vnorm (contactN m) * vnorm (contactP m) *
          (vnorm (omegaBlock d i) + vnorm (omegaBlock d j)) ^ 2 ≤ remR := by
        have hsq : (vnorm (omegaBlock d i) + vnorm (omegaBlock d j)) ^ 2 ≤ ((L : ℝ) / S_real) ^ 2 :=
          pow_le_pow_left₀ (add_nonneg (vnorm_nonneg _) (vnorm_nonneg _)) hdij 2
        exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (mul_nonneg (by norm_num) (vnorm_nonneg _)) (vnorm_nonneg _))
      have hhm : n4LocalModel.h m ω ≤ n4LocalModel.h m c + (∑ a : Fin 9, contactGrad m c a * d a) + remR := by
        have := (abs_le.1 htay).2; linarith
      have hgsum : ∑ a : Fin 9, gAcc' a * d a =
          (∑ a : Fin 9, gAcc a * d a) + ((w : ℝ) / S_real) * (∑ a : Fin 9, contactGrad m c a * d a) := by
        simp only [gAcc', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      have hmul_le : ((w : ℝ) / S_real) * n4LocalModel.h m ω ≤
          ((w : ℝ) / S_real) * (n4LocalModel.h m c + remR) +
          ((w : ℝ) / S_real) * (∑ a : Fin 9, contactGrad m c a * d a) := by
        have := mul_le_mul_of_nonneg_left hhm hwR.le; linarith
      simp only [d] at hgsum hmul_le
      linarith

private lemma leftJac_zero_eq : leftJac (0 : Vec3) = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [leftJac, hat, dot]

private lemma checkWBox_sound {lo hi : Vec9I} (h : checkWBox lo hi = true) :
    ∀ a : Fin 9, -512 ≤ lo.get a ∧ lo.get a ≤ hi.get a ∧ hi.get a ≤ 512 ∧ (lo.get a + hi.get a) % 2 = 0 := by
  unfold checkWBox at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  intro a; fin_cases a <;> simp only [Vec9I.get] <;> omega

private lemma checkW_box_of_true {lo hi : Vec9I} {ms : List (Fin 24 × ℤ)}
    (h : checkW lo hi ms = true) : checkWBox lo hi = true := by
  unfold checkW at h
  by_cases hbox : checkWBox lo hi = true
  · exact hbox
  · simp [hbox] at h

private lemma checkWCore_sound
    {lo hi : Vec9I} {c : Fin 9 → ℝ}
    {EJ1 EJ2 EJ3 : Iv33 × Iv33} {dn1 dn2 dn3 d0 d1 d2 d3 d4 d5 d6 d7 d8 : ℤ}
    {ms : List (Fin 24 × ℤ)}
    (hE1 : EJ1.1.Mem (localE c 1) ∧ EJ1.2.Mem (leftJac (omegaBlock c 1)))
    (hE2 : EJ2.1.Mem (localE c 2) ∧ EJ2.2.Mem (leftJac (omegaBlock c 2)))
    (hE3 : EJ3.1.Mem (localE c 3) ∧ EJ3.2.Mem (leftJac (omegaBlock c 3)))
    (hdn1_nn : 0 ≤ dn1) (hdn2_nn : 0 ≤ dn2) (hdn3_nn : 0 ≤ dn3)
    (hdn1_le : ∀ ω, (iboxToBox lo hi).Mem ω → vnorm (omegaBlock (fun a => ω a - c a) 1) * S_real ≤ (dn1 : ℝ))
    (hdn2_le : ∀ ω, (iboxToBox lo hi).Mem ω → vnorm (omegaBlock (fun a => ω a - c a) 2) * S_real ≤ (dn2 : ℝ))
    (hdn3_le : ∀ ω, (iboxToBox lo hi).Mem ω → vnorm (omegaBlock (fun a => ω a - c a) 3) * S_real ≤ (dn3 : ℝ))
    (hdI : ∀ ω, (iboxToBox lo hi).Mem ω → ∀ a : Fin 9,
      |ω a - c a| * S_real ≤ ((pick9 (α := ℤ) d0 d1 d2 d3 d4 d5 d6 d7 d8 a : ℤ) : ℝ))
    (hball_all : ∀ ω, (iboxToBox lo hi).Mem ω → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q : Fin 4,
      dot (line3 (omegaBlock c q) (omegaBlock (fun a => ω a - c a) q) t)
          (line3 (omegaBlock c q) (omegaBlock (fun a => ω a - c a) q) t) ≤ 1)
    (h : checkWCore EJ1 EJ2 EJ3 dn1 dn2 dn3 d0 d1 d2 d3 d4 d5 d6 d7 d8 ms = true) :
    (LAtom.weighted (ms.map fun mw => (mw.1, (mw.2 : ℝ) / S_real))).Holds
      n4LocalModel rhoIn (3 / 20) (iboxToBox lo hi) := by
  have hgetE : ∀ q : Fin 4, (pick4 ivId33 EJ1.1 EJ2.1 EJ3.1 q).Mem (localE c q) := by
    intro q; fin_cases q
    · simpa [pick4, localE_zero_sq] using ivId33_mem
    · exact hE1.1
    · exact hE2.1
    · exact hE3.1
  have hgetJT : ∀ q : Fin 4, (pick4 ivId33 (imT EJ1.2) (imT EJ2.2) (imT EJ3.2) q).Mem (leftJac (omegaBlock c q))ᵀ := by
    intro q; fin_cases q
    · simpa [pick4, omegaBlock, leftJac_zero_eq] using ivId33_mem
    · exact imT_mem hE1.2
    · exact imT_mem hE2.2
    · exact imT_mem hE3.2
  have hgetDn_nn : ∀ q : Fin 4, (0 : ℤ) ≤ pick4 (0 : ℤ) dn1 dn2 dn3 q := by
    intro q; fin_cases q
    · simp [pick4]
    · exact hdn1_nn
    · exact hdn2_nn
    · exact hdn3_nn
  have hgetDn_le : ∀ ω, (iboxToBox lo hi).Mem ω → ∀ q : Fin 4,
      vnorm (omegaBlock (fun a => ω a - c a) q) * S_real ≤ ((pick4 (α := ℤ) 0 dn1 dn2 dn3 q : ℤ) : ℝ) := by
    intro ω hω q; fin_cases q
    · simp [pick4, omegaBlock, vnorm, dot]
    · exact hdn1_le ω hω
    · exact hdn2_le ω hω
    · exact hdn3_le ω hω
  have h0 := checkWLoop_sound (dI := pick9 d0 d1 d2 d3 d4 d5 d6 d7 d8)
    hgetE hgetJT hgetDn_nn hgetDn_le hdI hball_all ms
    0 (0, 0) (0, 0) (0, 0) (0, 0) (0, 0) (0, 0) (0, 0) (0, 0) (0, 0)
    0 (fun _ => 0) (by simp) (by simp [Iv.Mem]) h
  refine ⟨?_, ?_⟩
  · intro mw hmw
    rcases List.mem_map.1 hmw with ⟨x, hx, rfl⟩
    exact h0.1 x hx
  · intro ω hω
    have h1 := h0.2 ω hω
    simpa [List.map_map, Function.comp_def] using h1

lemma checkW_sound {lo hi : Vec9I} {ms : List (Fin 24 × ℤ)} (h : checkW lo hi ms = true) :
    (LAtom.weighted (ms.map fun mw => (mw.1, (mw.2 : ℝ) / S_real))).Holds
      n4LocalModel rhoIn (3 / 20) (iboxToBox lo hi) := by
  have hbox : checkWBox lo hi = true := checkW_box_of_true h
  have hbox_all := checkWBox_sound hbox
  unfold checkW at h
  rw [ite_eq_left_iff.2 (fun hn => absurd hbox hn)] at h
  let cI : Fin 9 → ℤ := fun a => (lo.get a + hi.get a) / 2
  let rI : Fin 9 → ℤ := fun a => (hi.get a - lo.get a) / 2
  let c : Fin 9 → ℝ := fun a => (cI a : ℝ) * gridStep
  have hc_exact : ∀ a : Fin 9, (cI a : ℝ) = ((lo.get a + hi.get a : ℤ) : ℝ) / 2 := by
    intro a
    have hev := (hbox_all a).2.2.2
    have h2 : 2 * cI a = lo.get a + hi.get a := by simp only [cI]; omega
    have h2R : (2 : ℝ) * (cI a : ℝ) = ((lo.get a + hi.get a : ℤ) : ℝ) := by exact_mod_cast h2
    linarith
  have hr_exact : ∀ a : Fin 9, (rI a : ℝ) = ((hi.get a - lo.get a : ℤ) : ℝ) / 2 := by
    intro a
    have hev := (hbox_all a).2.2.2
    have h2 : 2 * rI a = hi.get a - lo.get a := by simp only [rI]; omega
    have h2R : (2 : ℝ) * (rI a : ℝ) = ((hi.get a - lo.get a : ℤ) : ℝ) := by exact_mod_cast h2
    linarith
  have hdiff_le : ∀ (ω : Fin 9 → ℝ), (iboxToBox lo hi).Mem ω → ∀ a : Fin 9,
      |ω a - c a| ≤ (rI a : ℝ) * gridStep := by
    intro ω hω a
    have hm := hω a; simp only [iboxToBox] at hm
    have hca := hc_exact a; have hra := hr_exact a
    rw [abs_le]; constructor <;> (simp only [c]; rw [hca, hra]; push_cast; linarith [hm.1, hm.2])
  exact checkWCore_sound (c := c)
    (rodIv_mem (w := (coordIv ((lo.x0 + hi.x0) / 2), coordIv ((lo.x1 + hi.x1) / 2), coordIv ((lo.x2 + hi.x2) / 2)))
      (v := omegaBlock c 1)
      ⟨coordIv_mem ((lo.x0 + hi.x0) / 2), coordIv_mem ((lo.x1 + hi.x1) / 2), coordIv_mem ((lo.x2 + hi.x2) / 2)⟩)
    (rodIv_mem (w := (coordIv ((lo.x3 + hi.x3) / 2), coordIv ((lo.x4 + hi.x4) / 2), coordIv ((lo.x5 + hi.x5) / 2)))
      (v := omegaBlock c 2)
      ⟨coordIv_mem ((lo.x3 + hi.x3) / 2), coordIv_mem ((lo.x4 + hi.x4) / 2), coordIv_mem ((lo.x5 + hi.x5) / 2)⟩)
    (rodIv_mem (w := (coordIv ((lo.x6 + hi.x6) / 2), coordIv ((lo.x7 + hi.x7) / 2), coordIv ((lo.x8 + hi.x8) / 2)))
      (v := omegaBlock c 3)
      ⟨coordIv_mem ((lo.x6 + hi.x6) / 2), coordIv_mem ((lo.x7 + hi.x7) / 2), coordIv_mem ((lo.x8 + hi.x8) / 2)⟩)
    (blockRadHi_nonneg ((hi.x0 - lo.x0) / 2) ((hi.x1 - lo.x1) / 2) ((hi.x2 - lo.x2) / 2))
    (blockRadHi_nonneg ((hi.x3 - lo.x3) / 2) ((hi.x4 - lo.x4) / 2) ((hi.x5 - lo.x5) / 2))
    (blockRadHi_nonneg ((hi.x6 - lo.x6) / 2) ((hi.x7 - lo.x7) / 2) ((hi.x8 - lo.x8) / 2))
    (fun ω hω => blockRadHi_sound (hdiff_le ω hω 0) (hdiff_le ω hω 1) (hdiff_le ω hω 2))
    (fun ω hω => blockRadHi_sound (hdiff_le ω hω 3) (hdiff_le ω hω 4) (hdiff_le ω hω 5))
    (fun ω hω => blockRadHi_sound (hdiff_le ω hω 6) (hdiff_le ω hω 7) (hdiff_le ω hω 8))
    (fun ω hω a => by
      have h1 := mul_le_mul_of_nonneg_right (hdiff_le ω hω a) S_real_pos.le
      fin_cases a
      · exact le_trans h1 (coordIv_mem ((hi.x0 - lo.x0) / 2)).2
      · exact le_trans h1 (coordIv_mem ((hi.x1 - lo.x1) / 2)).2
      · exact le_trans h1 (coordIv_mem ((hi.x2 - lo.x2) / 2)).2
      · exact le_trans h1 (coordIv_mem ((hi.x3 - lo.x3) / 2)).2
      · exact le_trans h1 (coordIv_mem ((hi.x4 - lo.x4) / 2)).2
      · exact le_trans h1 (coordIv_mem ((hi.x5 - lo.x5) / 2)).2
      · exact le_trans h1 (coordIv_mem ((hi.x6 - lo.x6) / 2)).2
      · exact le_trans h1 (coordIv_mem ((hi.x7 - lo.x7) / 2)).2
      · exact le_trans h1 (coordIv_mem ((hi.x8 - lo.x8) / 2)).2)
    (fun ω hω => box_in_unit_ball (fun a => ⟨(hbox_all a).1, (hbox_all a).2.2.1⟩)
      (fun a => by simp only [c, hc_exact]) (by simpa using hω))
    h

/-! ### Section 6: Streaming `ByteArray` parser & certificate walker -/

@[inline] def skipSpaces (bs : ByteArray) (pos : Nat) : Nat :=
  let rec go (p : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => p
    | f + 1 =>
      if h : p < bs.size then
        let c := bs.get p h
        if c == 32 || c == 9 || c == 13 then go (p + 1) f else p
      else p
  go pos (bs.size - pos)

@[inline] def skipToNextLine (bs : ByteArray) (pos : Nat) : Nat :=
  let rec go (p : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => p
    | f + 1 =>
      if h : p < bs.size then
        if bs.get p h == 10 then p + 1 else go (p + 1) f
      else p
  go pos (bs.size - pos)

@[inline] def parseNat (bs : ByteArray) (pos : Nat) : Nat × Nat :=
  let p0 := skipSpaces bs pos
  let rec go (p : Nat) (acc : Nat) (fuel : Nat) : Nat × Nat :=
    match fuel with
    | 0 => (acc, p)
    | f + 1 =>
      if h : p < bs.size then
        let c := bs.get p h
        if 48 ≤ c && c ≤ 57 then go (p + 1) (acc * 10 + (c.toNat - 48)) f
        else (acc, p)
      else (acc, p)
  go p0 0 (bs.size - p0)

@[inline] def hexNib (c : UInt8) : UInt64 :=
  if 48 ≤ c && c ≤ 57 then (c - 48).toUInt64
  else if 97 ≤ c && c ≤ 102 then (c - 87).toUInt64
  else if 65 ≤ c && c ≤ 70 then (c - 55).toUInt64
  else 0

/-- Decode a 16-hex-digit IEEE-754 double to a positive integer weight at scale `2^44` (clamped to `≥ 1`). -/
@[inline] def parseHexWeight (bs : ByteArray) (pos : Nat) : ℤ × Nat :=
  let p0 := skipSpaces bs pos
  let rec go (p : Nat) (acc : UInt64) (k : Nat) : UInt64 × Nat :=
    match k with
    | 0 => (acc, p)
    | k' + 1 =>
      if h : p < bs.size then
        let c := bs.get p h
        if (48 ≤ c && c ≤ 57) || (97 ≤ c && c ≤ 102) || (65 ≤ c && c ≤ 70) then
          go (p + 1) ((acc <<< 4) ||| hexNib c) k'
        else (acc, p)
      else (acc, p)
  let (bits, p1) := go p0 0 16
  let exp : Int := ((bits >>> 52) &&& 0x7ff).toNat - 1023
  let mant : Nat := (1 <<< 52) ||| (bits &&& 0x000fffffffffffff).toNat
  -- Value is mant * 2^(exp - 52); at scale 2^44 this is mant * 2^(exp - 8).
  let shift : Int := exp - 8
  let w : ℤ :=
    if bits == 0 then 1
    else if shift ≥ 0 then (mant <<< shift.toNat : Nat)
    else
      let sh := (-shift).toNat
      if sh ≥ 60 then 1
      else
        let half := 1 <<< (sh - 1)
        let r := (mant + half) >>> sh
        if r == 0 then 1 else (r : ℤ)
  (max 1 w, p1)

def parseWList (bs : ByteArray) (pos : Nat) (nz : Nat) : Option (List (Fin 24 × ℤ) × Nat) :=
  let rec go (p : Nat) (k : Nat) (acc : List (Fin 24 × ℤ)) : Option (List (Fin 24 × ℤ) × Nat) :=
    match k with
    | 0 => some (acc.reverse, p)
    | k' + 1 =>
      let (mNat, p1) := parseNat bs p
      if hm : mNat < 24 then
        let (w, p2) := parseHexWeight bs p1
        go p2 k' ((⟨mNat, hm⟩, w) :: acc)
      else none
  go pos nz []

/-- Widest coordinate of integer box `(lo, hi)` (lowest index on ties). -/
def widestCoord (lo hi : Vec9I) : Fin 9 :=
  let step (best : Fin 9) (bestW : ℤ) (a : Fin 9) : Fin 9 × ℤ :=
    let w := hi.get a - lo.get a
    if bestW < w then (a, w) else (best, bestW)
  let (b, bw) := (0, hi.x0 - lo.x0)
  let (b, bw) := step b bw 1
  let (b, bw) := step b bw 2
  let (b, bw) := step b bw 3
  let (b, bw) := step b bw 4
  let (b, bw) := step b bw 5
  let (b, bw) := step b bw 6
  let (b, bw) := step b bw 7
  let (b, _)  := step b bw 8
  b

/-- Streaming recursive certificate verifier. -/
def walkCert (bs : ByteArray) (pos : Nat) (fuel : Nat) (lo hi : Vec9I) : Option Nat :=
  match fuel with
  | 0 => none
  | f + 1 =>
    if h : pos < bs.size then
      let ch := bs.get pos h
      if ch == 83 then -- 'S'
        let p1 := skipToNextLine bs pos
        let v := widestCoord lo hi
        let lv := lo.get v; let hv := hi.get v
        let mid := (lv + hv) / 2
        if lv < mid && mid < hv && lv + hv == 2 * mid then
          match walkCert bs p1 f lo (hi.set v mid) with
          | none => none
          | some p2 => walkCert bs p2 f (lo.set v mid) hi
        else none
      else if ch == 79 then -- 'O'
        if checkO lo hi then some (skipToNextLine bs pos) else none
      else if ch == 67 then -- 'C'
        if checkCExact lo hi then some (skipToNextLine bs pos) else none
      else if ch == 87 then -- 'W'
        let (nz, p1) := parseNat bs (pos + 1)
        match parseWList bs p1 nz with
        | none => none
        | some (ms, p2) =>
          if checkW lo hi ms then some (skipToNextLine bs p2) else none
      else none
    else none

lemma walkCert_valid (bs : ByteArray) :
    ∀ (fuel : Nat) (pos : Nat) (lo hi : Vec9I) (pos' : Nat),
      walkCert bs pos fuel lo hi = some pos' →
      ∃ lt : LTree, lt.Valid n4LocalModel rhoIn (3 / 20) (iboxToBox lo hi) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [walkCert] at h
  | succ f ih =>
    intro pos lo hi pos' h
    unfold walkCert at h
    dsimp only at h
    by_cases hpos : pos < bs.size
    · simp only [hpos, ↓reduceDIte] at h
      by_cases hS : bs.get pos hpos == 83
      · simp only [hS, ↓reduceIte] at h
        set v := widestCoord lo hi
        set mid := (lo.get v + hi.get v) / 2
        by_cases hmid : (lo.get v < mid && mid < hi.get v && lo.get v + hi.get v == 2 * mid) = true
        · simp only [hmid, ↓reduceIte] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmid
          cases h1 : walkCert bs (skipToNextLine bs pos) f lo (hi.set v mid) with
          | none => rw [h1] at h; cases h
          | some p2 =>
            rw [h1] at h
            obtain ⟨lt1, hlt1⟩ := ih _ lo (hi.set v mid) p2 h1
            obtain ⟨lt2, hlt2⟩ := ih _ (lo.set v mid) hi pos' h
            refine ⟨LTree.node v ((mid : ℝ) * gridStep) lt1 lt2, ?_⟩
            simp only [LTree.Valid]
            rw [← iboxToBox_lower lo hi v mid hmid.1.2.le, ← iboxToBox_upper lo hi v mid hmid.1.1.le]
            exact ⟨hlt1, hlt2⟩
        · simp only [hmid, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [hS] at h
        by_cases hO : (bs.get pos hpos == 79) = true
        · simp only [hO, ↓reduceIte] at h
          by_cases hOok : checkO lo hi = true
          · exact ⟨LTree.leaf .out, checkO_sound hOok⟩
          · simp only [hOok, Bool.false_eq_true] at h; cases h
        · simp only [hO] at h
          by_cases hC : (bs.get pos hpos == 67) = true
          · simp only [hC, ↓reduceIte] at h
            by_cases hCok : checkCExact lo hi = true
            · exact ⟨LTree.leaf .center, checkCExact_sound hCok⟩
            · simp only [hCok, Bool.false_eq_true] at h; cases h
          · simp only [hC] at h
            by_cases hW : (bs.get pos hpos == 87) = true
            · simp only [hW, ↓reduceIte] at h
              cases hp : parseWList bs (parseNat bs (pos + 1)).2 (parseNat bs (pos + 1)).1 with
              | none => rw [hp] at h; cases h
              | some res =>
                rw [hp] at h
                by_cases hWok : checkW lo hi res.1 = true
                · exact ⟨LTree.leaf (.weighted (res.1.map fun mw => (mw.1, (mw.2 : ℝ) / S_real))),
                         by simpa [LTree.Valid] using checkW_sound hWok⟩
                · simp only [hWok, Bool.false_eq_true] at h; cases h
            · simp only [hW] at h; cases h
    · simp only [hpos, ↓reduceDIte] at h; cases h

/-- Top-level certificate checker for `shell_015.cert`. -/
def checkShellBytes (bs : ByteArray) : Bool :=
  let p1 := skipToNextLine bs 0
  (walkCert bs p1 100 rootLo rootHi).isSome

def checkShellStr (s : String) : Bool :=
  checkShellBytes s.toUTF8

/-- **Main shell verifier soundness theorem (standard axioms only):**
    if `checkShellStr s = true`, then there exists a valid `LTree` over `shellBox (3 / 20)`
    for `n4LocalModel` from `rhoIn` to `3 / 20`. -/
theorem checkShellStr_valid (s : String) (h : checkShellStr s = true) :
    ∃ lt : LTree, lt.Valid n4LocalModel rhoIn (3 / 20) (shellBox (3 / 20)) := by
  unfold checkShellStr checkShellBytes at h
  dsimp only at h
  cases hw : walkCert s.toUTF8 (skipToNextLine s.toUTF8 0) 100 rootLo rootHi with
  | none => rw [hw] at h; cases h
  | some pos' =>
    rw [← iboxToBox_root]
    exact walkCert_valid s.toUTF8 100 _ rootLo rootHi pos' hw

end FourSqExact.ShellCheck
