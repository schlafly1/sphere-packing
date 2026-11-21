/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Far.Trig
import N5Far.Geo2
/-!
# Interval enclosures of the far-frame cells

* `V3I`: a box enclosure of a vector; `crossI`, `dotI`, `dotW` (dot with an integer witness).
* `FrameI`: enclosures of the frame (standard `Fm`: `cos t, sin t, cos ψ, sin ψ`; south `Ms`: `cos (t/2), sin (t/2),
  cos ψ, sin ψ`).
* `cellN F Φ`: enclosures of the three inner normals `fnorm t ψ (φ + β) k` of a cell (`β = ψ` in the south frame).
* `posN N w`: all three normals have a certified positive dot product with the witness `w`.
* `binIv L idx`: an enclosure of the spin bin `[idx, idx+1] · (2π/3) / 2^L`.
-/
namespace N5Far
open Real SphereTriangles Iv

lemma Iv.Mem.of_eq {I : Iv} {x y : ℝ} (h : I.Mem x) (e : x = y) : I.Mem y := e ▸ h

/-! ### constants -/


lemma s3_bounds : R s3L ≤ √3 ∧ √3 ≤ R (s3L + 1) := by
  have hS := S_pos
  have k1 : (s3L : ℝ) * s3L ≤ 3 * S * S := by exact_mod_cast (by norm_num [s3L, S] : s3L * s3L ≤ 3 * S * S)
  have k2 : (3 : ℝ) * S * S ≤ ((s3L + 1 : Int) : ℝ) * ((s3L + 1 : Int) : ℝ) := by
    exact_mod_cast (by norm_num [s3L, S] : 3 * S * S ≤ (s3L + 1) * (s3L + 1))
  have p1 : (0 : ℝ) ≤ s3L := by exact_mod_cast (by norm_num [s3L] : (0 : Int) ≤ s3L)
  have p2 : (0 : ℝ) ≤ ((s3L + 1 : Int) : ℝ) := by push_cast; linarith
  unfold R
  constructor
  · rw [Real.le_sqrt (div_nonneg p1 hS.le) (by norm_num), div_pow, div_le_iff₀ (by positivity)]; nlinarith
  · have : (3 : ℝ) ≤ (((s3L + 1 : Int) : ℝ) / S) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
    calc √3 ≤ √((((s3L + 1 : Int) : ℝ) / S) ^ 2) := Real.sqrt_le_sqrt this
      _ = _ := Real.sqrt_sq (div_nonneg p2 hS.le)

lemma mem_h3I : h3I.Mem (√3 / 2) := by
  have hm : (⟨s3L, s3L + 1⟩ : Iv).Mem √3 := ⟨s3_bounds.1, s3_bounds.2⟩
  have := mem_divInt hm (d := 2) (by norm_num)
  exact this.of_eq (by push_cast; ring)

lemma mem_halfI : halfI.Mem (1 / 2) := (mem_ofRat 1 2 (by norm_num)).of_eq (by push_cast; ring)

lemma mem_twoPi3 : twoPi3.Mem (2 * π / 3) := (mem_divInt (mem_smul 2 mem_piIv) (by norm_num)).of_eq (by push_cast; ring)

/-! ### vectors -/


def V3I.Mem (V : V3I) (v : Vec3) : Prop := V.x.Mem (v 0) ∧ V.y.Mem (v 1) ∧ V.z.Mem (v 2)


lemma mem_crossI {A B : V3I} {a b : Vec3} (ha : A.Mem a) (hb : B.Mem b) : (crossI A B).Mem (cross a b) := by
  obtain ⟨a0, a1, a2⟩ := ha; obtain ⟨b0, b1, b2⟩ := hb
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [cross, crossI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  · exact mem_sub (mem_mul a1 b2) (mem_mul a2 b1)
  · exact mem_sub (mem_mul a2 b0) (mem_mul a0 b2)
  · exact mem_sub (mem_mul a0 b1) (mem_mul a1 b0)


lemma mem_dotI {A B : V3I} {a b : Vec3} (ha : A.Mem a) (hb : B.Mem b) : (dotI A B).Mem (dot a b) :=
  mem_add (mem_add (mem_mul ha.1 hb.1) (mem_mul ha.2.1 hb.2.1)) (mem_mul ha.2.2 hb.2.2)


noncomputable def wv (w : W) : Vec3 := ![(w.1 : ℝ), (w.2.1 : ℝ), (w.2.2 : ℝ)]


lemma mem_dotW {A : V3I} {a : Vec3} (ha : A.Mem a) (w : W) : (dotW A w).Mem (dot a (wv w)) :=
  (mem_add (mem_add (mem_smul w.1 ha.1) (mem_smul w.2.1 ha.2.1)) (mem_smul w.2.2 ha.2.2)).of_eq
    (by simp only [dot, wv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]; ring)

/-! ### frames and cells -/



def FrameI.Mem (F : FrameI) (t ψ : ℝ) : Prop :=
  (if F.south then F.a.Mem (cos (t / 2)) ∧ F.b.Mem (sin (t / 2)) else F.a.Mem (cos t) ∧ F.b.Mem (sin t)) ∧
    F.c.Mem (cos ψ) ∧ F.d.Mem (sin ψ)

lemma mem_frameI (south : Bool) {T Ψ : Iv} {t ψ : ℝ} (ht : T.Mem t) (hψ : Ψ.Mem ψ) :
    (frameI south T Ψ).Mem t ψ := by
  have p := mem_sincosIv hψ
  cases south
  · have q := mem_sincosIv ht
    simp only [frameI, FrameI.Mem]; exact ⟨⟨q.2, q.1⟩, p.2, p.1⟩
  · have q := mem_sincosIv (mem_divInt ht (d := 2) (by norm_num))
    simp only [frameI, FrameI.Mem]; push_cast at q; exact ⟨⟨q.2, q.1⟩, p.2, p.1⟩

/-- the real frame map -/
noncomputable def realF (south : Bool) (t ψ : ℝ) (v : Vec3) : Vec3 := if south then Ms t ψ v else Fm t ψ v


lemma mem_two {I : Iv} {x : ℝ} (h : I.Mem x) : (smul 2 I).Mem (2 * x) := (mem_smul 2 h).of_eq (by push_cast; ring)

lemma mem_applyF {F : FrameI} {t ψ : ℝ} (hF : F.Mem t ψ) {V : V3I} {v : Vec3} (hv : V.Mem v) :
    (applyF F V).Mem (realF F.south t ψ v) := by
  obtain ⟨h1, hc, hd⟩ := hF
  obtain ⟨v0, v1, v2⟩ := hv
  unfold applyF realF
  cases hs : F.south
  · simp only [hs] at h1 ⊢
    obtain ⟨ha, hb⟩ := h1
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Fm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · exact mem_add (mem_sub (mem_mul (mem_mul hc ha) v0) (mem_mul hd v1)) (mem_mul (mem_mul hc hb) v2)
    · exact mem_add (mem_add (mem_mul (mem_mul hd ha) v0) (mem_mul hc v1)) (mem_mul (mem_mul hd hb) v2)
    · exact mem_add (mem_mul (mem_neg hb) v0) (mem_mul ha v2)
  · simp only [hs] at h1 ⊢
    obtain ⟨ha, hb⟩ := h1
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Ms, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · exact (mem_add (mem_add (mem_mul (mem_sub (mem_mul (mem_two (mem_sq ha)) (mem_sq hc)) mem_one) v0)
        (mem_mul (mem_neg (mem_mul (mem_mul (mem_two (mem_sq ha)) hd) hc)) v1))
        (mem_mul (mem_mul (mem_mul (mem_two hb) ha) hc) v2)).of_eq (by ring)
    · exact (mem_add (mem_add (mem_mul (mem_mul (mem_mul (mem_two (mem_sq ha)) hd) hc) v0)
        (mem_mul (mem_sub mem_one (mem_mul (mem_two (mem_sq ha)) (mem_sq hd))) v1))
        (mem_mul (mem_mul (mem_mul (mem_two hb) ha) hd) v2)).of_eq (by ring)
    · exact (mem_add (mem_add (mem_mul (mem_neg (mem_mul (mem_mul (mem_two hb) ha) hc)) v0)
        (mem_mul (mem_mul (mem_mul (mem_two hb) ha) hd) v1))
        (mem_mul (mem_sub (mem_two (mem_sq ha)) mem_one) v2)).of_eq (by ring)


lemma mem_pvI {A : Iv} {α : ℝ} (h : A.Mem α) : (pvI A).Mem (pv α) := by
  have q := mem_sincosIv h
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [pv, pvI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  · exact mem_mul mem_h3I q.2
  · exact mem_mul mem_h3I q.1
  · exact mem_halfI


/-- the far-frame spin offset `β` of a frame -/
def beta (south : Bool) (ψ : ℝ) : ℝ := if south then ψ else 0

lemma realF_pv (south : Bool) (t ψ φ : ℝ) (k : Fin 3) :
    realF south t ψ (pv (φ - 2 * π / 3 * (k : ℕ))) = fvert t ψ (φ + beta south ψ) k := by
  cases south
  · simp [realF, beta, fvert]
  · simp only [realF, beta, ite_true]; rw [← fvertS_eq]; rfl

lemma mem_cellV {F : FrameI} {t ψ : ℝ} (hF : F.Mem t ψ) {Φ : Iv} {φ : ℝ} (hφ : Φ.Mem φ) (k : Fin 3) :
    (cellV F Φ k).Mem (fvert t ψ (φ + beta F.south ψ) k) := by
  rw [← realF_pv]
  refine mem_applyF hF (mem_pvI ((mem_sub hφ (mem_smul (k : ℕ) mem_twoPi3)).of_eq ?_))
  push_cast; ring


def NMem (N : V3I × V3I × V3I) (t ψ φ : ℝ) : Prop :=
  N.1.Mem (fnorm t ψ φ 0) ∧ N.2.1.Mem (fnorm t ψ φ 1) ∧ N.2.2.Mem (fnorm t ψ φ 2)

lemma mem_cellN {F : FrameI} {t ψ : ℝ} (hF : F.Mem t ψ) {Φ : Iv} {φ : ℝ} (hφ : Φ.Mem φ) :
    NMem (cellN F Φ) t ψ (φ + beta F.south ψ) := by
  have v := fun k => mem_cellV hF hφ k
  exact ⟨mem_crossI (v 2) (v 1), mem_crossI (v 0) (v 2), mem_crossI (v 1) (v 0)⟩


lemma posN_sound {N : V3I × V3I × V3I} {t ψ φ : ℝ} (hN : NMem N t ψ φ) {w : W} (h : posN N w = true) :
    ∀ k, 0 < dot (fnorm t ψ φ k) (wv w) := by
  simp only [posN, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  intro k; fin_cases k
  · exact pos_of_mem (mem_dotW hN.1 w) h0
  · exact pos_of_mem (mem_dotW hN.2.1 w) h1
  · exact pos_of_mem (mem_dotW hN.2.2 w) h2

/-- **overlap lemma**: two covered cells whose normals all see the same witness positively contradict disjointness -/
theorem overlap {TA TB : SphericalTriangle} {tA ψA φA tB ψB φB : ℝ} (hA : Covered TA tA ψA φA)
    (hB : Covered TB tB ψB φB) {NA NB : V3I × V3I × V3I} (hNA : NMem NA tA ψA φA) (hNB : NMem NB tB ψB φB)
    {w : W} (h : (posN NA w && posN NB w) = true) : ¬ DisjointInteriors TA TB := by
  simp only [Bool.and_eq_true] at h
  exact not_disjoint (hA _ (posN_sound hNA h.1)) (hB _ (posN_sound hNB h.2))

/-! ### spin bins -/

/-- the spin bin `(L, idx)`: `φ ∈ [idx, idx + 1] · (2π/3) / 2^L` -/
def InBin (φ : ℝ) (b : Nat × Nat) : Prop :=
  2 * π / 3 * b.2 / 2 ^ b.1 ≤ φ ∧ φ ≤ 2 * π / 3 * (b.2 + 1) / 2 ^ b.1


lemma mem_binIv {φ : ℝ} {b : Nat × Nat} (h : InBin φ b) : (binIv b).Mem φ := by
  have hp : (0 : ℝ) < 2 * π / 3 := by positivity
  have hL : (0 : Int) < ((2 ^ b.1 : Nat) : Int) := by exact_mod_cast (by positivity : 0 < 2 ^ b.1)
  set u := φ / (2 * π / 3)
  have hu : (⟨(b.2 : Int) * S / ((2 ^ b.1 : Nat) : Int), cdiv (((b.2 : Int) + 1) * S) ((2 ^ b.1 : Nat) : Int)⟩ :
      Iv).Mem u := by
    obtain ⟨h1, h2⟩ := h
    have S0 := S_pos
    have L0 : (0 : ℝ) < (2 : ℝ) ^ b.1 := by positivity
    unfold Iv.Mem R
    constructor
    · refine le_trans (div_le_div_of_nonneg_right (ediv_le _ _ hL) S0.le) ?_
      push_cast
      rw [show (b.2 : ℝ) * S / 2 ^ b.1 / S = b.2 / 2 ^ b.1 by field_simp]
      rw [le_div_iff₀ hp]; calc (b.2 : ℝ) / 2 ^ b.1 * (2 * π / 3) = 2 * π / 3 * b.2 / 2 ^ b.1 := by ring
        _ ≤ φ := h1
    · refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdiv _ _ hL) S0.le)
      push_cast
      rw [show ((b.2 : ℝ) + 1) * S / 2 ^ b.1 / S = (b.2 + 1) / 2 ^ b.1 by field_simp]
      rw [div_le_iff₀ hp]; calc φ ≤ 2 * π / 3 * (b.2 + 1) / 2 ^ b.1 := h2
        _ = (b.2 + 1) / 2 ^ b.1 * (2 * π / 3) := by ring
  exact (mem_mul mem_twoPi3 hu).of_eq (by simp only [u]; field_simp)


lemma inBin_dom0 {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 2 * π / 3) : ∃ b ∈ dom0, InBin φ b := by
  have hp : (0 : ℝ) < 2 * π / 3 := by positivity
  set u := φ / (2 * π / 3) * 16 with hu
  have u0 : 0 ≤ u := by positivity
  have u1 : u ≤ 16 := by rw [hu, div_mul_eq_mul_div, div_le_iff₀ hp] at *; nlinarith
  set i := min (⌊u⌋₊) 15
  refine ⟨(4, i), List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩, ?_⟩
  have fl := Nat.floor_le u0
  have fl2 := Nat.lt_floor_add_one u
  unfold InBin; simp only
  have e16 : (2 : ℝ) ^ 4 = 16 := by norm_num
  rw [e16]
  have hφu : φ = 2 * π / 3 * u / 16 := by rw [hu]; field_simp
  rcases le_total (⌊u⌋₊) 15 with h | h
  · have hi : (i : ℝ) = ⌊u⌋₊ := by simp only [i, min_eq_left h]
    rw [hi, hφu]; constructor
    · gcongr
    · gcongr
  · have hi : (i : ℝ) = 15 := by simp only [i, min_eq_right h]; norm_num
    have : (15 : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast h
    rw [hi, hφu]; constructor
    · gcongr; linarith
    · gcongr; linarith


lemma inBin_refine {φ : ℝ} {b : Nat × Nat} (h : InBin φ b) : ∃ c ∈ refineB b, InBin φ c := by
  obtain ⟨h1, h2⟩ := h
  have L0 : (0 : ℝ) < (2 : ℝ) ^ b.1 := by positivity
  have mid : 2 * π / 3 * (2 * b.2 + 1 : ℕ) / 2 ^ (b.1 + 1) = 2 * π / 3 * (b.2 + 1 / 2) / 2 ^ b.1 := by
    rw [pow_succ]; push_cast; field_simp
  rcases le_total φ (2 * π / 3 * (b.2 + 1 / 2) / 2 ^ b.1) with h | h
  · refine ⟨(b.1 + 1, 2 * b.2), by simp [refineB], ?_, ?_⟩ <;> simp only
    · calc 2 * π / 3 * ((2 * b.2 : ℕ) : ℝ) / 2 ^ (b.1 + 1) = 2 * π / 3 * b.2 / 2 ^ b.1 := by
            rw [pow_succ]; push_cast; field_simp
        _ ≤ φ := h1
    · calc φ ≤ _ := h
        _ = 2 * π / 3 * (((2 * b.2 : ℕ) : ℝ) + 1) / 2 ^ (b.1 + 1) := by rw [pow_succ]; push_cast; field_simp
  · refine ⟨(b.1 + 1, 2 * b.2 + 1), by simp [refineB], ?_, ?_⟩ <;> simp only
    · rw [mid]; exact h
    · calc φ ≤ _ := h2
        _ = 2 * π / 3 * (((2 * b.2 + 1 : ℕ) : ℝ) + 1) / 2 ^ (b.1 + 1) := by
            rw [pow_succ]; push_cast; field_simp; ring

end N5Far
