/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5F64.Proof.Scalar
import N5F64.Proof.Nrm
import N5Far.Cell
/-!
# Interval enclosures of the far-frame cells (64-bit port of `N5Far.Cell`)

* `V3I.Mem`, `crossI`, `dotI`; `dotW` with a fixed-point witness, whose real vector is `wv w = R w` (`wv64`).
* frames, `applyF`, `pvI`, `cellV`/`cellN` (and the shared-evaluation `pvB` of `cdata`), `posN_sound`.
* bins: `InBin` agrees with `N5Far.InBin` (so `inBin_dom0`, `inBin_refine` are reused).
The real geometry (`fnorm`, `fvert`, `Fm`, `Ms`, `realF`, `beta`, `realF_pv`) is the production `N5Far` one.
-/
set_option autoImplicit false

namespace N5F64
open Real SphereTriangles Iv

lemma Iv.Mem.of_eq {I : Iv} {x y : ℝ} (h : I.Mem x) (e : x = y) : I.Mem y := e ▸ h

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

/-- the real direction of a fixed-point witness -/
noncomputable def wv (w : W) : Vec3 := ![R w.x, R w.y, R w.z]

lemma mem_dotW {A : V3I} {a : Vec3} (ha : A.Mem a) (w : W) : (dotW A w).Mem (dot a (wv w)) :=
  (mem_add (mem_add (mem_mulPt ha.1 w.x) (mem_mulPt ha.2.1 w.y)) (mem_mulPt ha.2.2 w.z)).of_eq
    (by simp only [dot, wv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons])

/-! ### frames and cells -/

def FrameI.Mem (F : FrameI) (t ψ : ℝ) : Prop :=
  (if F.south then F.a.Mem (cos (t / 2)) ∧ F.b.Mem (sin (t / 2)) else F.a.Mem (cos t) ∧ F.b.Mem (sin t)) ∧
    F.c.Mem (cos ψ) ∧ F.d.Mem (sin ψ)

lemma mem_half {T : Iv} {t : ℝ} (ht : T.Mem t) : (divInt T 2).Mem (t / 2) := by
  have := mem_divInt ht (d := 2) (by rw [two_toInt]; norm_num)
  rw [two_toInt] at this; exact this.of_eq (by push_cast; ring)

lemma mem_frameI (south : Bool) {T Ψ : Iv} {t ψ : ℝ} (ht : T.Mem t) (hψ : Ψ.Mem ψ) :
    (frameI south T Ψ).Mem t ψ := by
  have p := mem_sincosIv hψ
  cases south
  · have q := mem_sincosIv ht
    simp only [frameI, FrameI.Mem, Bool.false_eq_true, ite_false]; exact ⟨⟨q.2, q.1⟩, p.2, p.1⟩
  · have q := mem_sincosIv (mem_half ht)
    simp only [frameI, FrameI.Mem, ite_true]; exact ⟨⟨q.2, q.1⟩, p.2, p.1⟩

lemma mem_applyF {F : FrameI} {t ψ : ℝ} (hF : F.Mem t ψ) {V : V3I} {v : Vec3} (hv : V.Mem v) :
    (applyF F V).Mem (N5Far.realF F.south t ψ v) := by
  obtain ⟨h1, hc, hd⟩ := hF
  obtain ⟨v0, v1, v2⟩ := hv
  unfold applyF N5Far.realF
  cases hs : F.south
  · simp only [hs, Bool.false_eq_true, ite_false] at h1 ⊢
    obtain ⟨ha, hb⟩ := h1
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [N5Far.Fm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · exact mem_add (mem_sub (mem_mul (mem_mul hc ha) v0) (mem_mul hd v1)) (mem_mul (mem_mul hc hb) v2)
    · exact mem_add (mem_add (mem_mul (mem_mul hd ha) v0) (mem_mul hc v1)) (mem_mul (mem_mul hd hb) v2)
    · exact mem_add (mem_mul (mem_neg hb) v0) (mem_mul ha v2)
  · simp only [hs, ite_true] at h1 ⊢
    obtain ⟨ha, hb⟩ := h1
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [N5Far.Ms, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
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

lemma mem_pvI {A : Iv} {α : ℝ} (h : A.Mem α) : (pvI A).Mem (N5Far.pv α) := by
  have q := mem_sincosIv h
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [N5Far.pv, pvI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  · exact mem_mul mem_h3I q.2
  · exact mem_mul mem_h3I q.1
  · exact mem_halfI

lemma toInt_ofNat_small (k : Nat) (hk : k < 2 ^ 62) : (Int64.ofNat k).toInt = k := by
  rw [Int64.toInt_ofNat']; exact bmod64 (by omega) (by omega)

/-- the spin-shifted vertex direction `pv (φ - 2π/3 k)` -/
lemma mem_pvk {Φ : Iv} {φ : ℝ} (hφ : Φ.Mem φ) (k : Nat) (hk : k < 3) :
    (pvI (sub Φ (smul (Int64.ofNat k) twoPi3))).Mem (N5Far.pv (φ - 2 * π / 3 * k)) := by
  refine mem_pvI ((mem_sub hφ (mem_smul _ mem_twoPi3)).of_eq ?_)
  rw [toInt_ofNat_small k (by omega)]; push_cast; ring

lemma mem_cellV {F : FrameI} {t ψ : ℝ} (hF : F.Mem t ψ) {Φ : Iv} {φ : ℝ} (hφ : Φ.Mem φ) (k : Fin 3) :
    (cellV F Φ k).Mem (N5Far.fvert t ψ (φ + N5Far.beta F.south ψ) k) := by
  rw [← N5Far.realF_pv]
  exact mem_applyF hF (mem_pvk hφ k k.isLt)

def NMem (N : V3I × V3I × V3I) (t ψ φ : ℝ) : Prop :=
  N.1.Mem (N5Far.fnorm t ψ φ 0) ∧ N.2.1.Mem (N5Far.fnorm t ψ φ 1) ∧ N.2.2.Mem (N5Far.fnorm t ψ φ 2)

lemma mem_cellN {F : FrameI} {t ψ : ℝ} (hF : F.Mem t ψ) {Φ : Iv} {φ : ℝ} (hφ : Φ.Mem φ) :
    NMem (cellN F Φ) t ψ (φ + N5Far.beta F.south ψ) := by
  have v := fun k => mem_cellV hF hφ k
  exact ⟨mem_crossI (v 2) (v 1), mem_crossI (v 0) (v 2), mem_crossI (v 1) (v 0)⟩

/-- the three vertex directions of `pvB` (the shared-evaluation form used by `cdata`) -/
lemma mem_pvB {Φ : Iv} {φ : ℝ} (hφ : Φ.Mem φ) :
    (pvB Φ).1.Mem (N5Far.pv (φ - 2 * π / 3 * ((0 : Fin 3) : ℕ))) ∧
    (pvB Φ).2.1.Mem (N5Far.pv (φ - 2 * π / 3 * ((1 : Fin 3) : ℕ))) ∧
    (pvB Φ).2.2.Mem (N5Far.pv (φ - 2 * π / 3 * ((2 : Fin 3) : ℕ))) := by
  refine ⟨mem_pvk hφ 0 (by norm_num), mem_pvk hφ 1 (by norm_num), ?_⟩
  refine mem_pvI ((mem_sub hφ (mem_two mem_twoPi3)).of_eq ?_)
  simp only [Fin.val_two]; push_cast; ring

lemma posN_sound {N : V3I × V3I × V3I} {t ψ φ : ℝ} (hN : NMem N t ψ φ) {w : W} (h : posN N w = true) :
    ∀ k, 0 < dot (N5Far.fnorm t ψ φ k) (wv w) := by
  simp only [posN, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  intro k; fin_cases k
  · exact pos_of_mem (mem_dotW hN.1 w) h0
  · exact pos_of_mem (mem_dotW hN.2.1 w) h1
  · exact pos_of_mem (mem_dotW hN.2.2 w) h2

/-! ### bins -/

lemma inBin_iff {φ : ℝ} {b : Nat × Nat} : InBin φ b ↔ N5Far.InBin φ b := Iff.rfl

lemma dom0_eq : dom0 = N5Far.dom0 := rfl
lemma refineB_eq (b : Nat × Nat) : refineB b = N5Far.refineB b := rfl

lemma inBin_dom0 {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 2 * π / 3) : ∃ b ∈ dom0, InBin φ b :=
  N5Far.inBin_dom0 h0 h1

lemma inBin_refine {φ : ℝ} {b : Nat × Nat} (h : InBin φ b) : ∃ c ∈ refineB b, InBin φ c :=
  N5Far.inBin_refine h

end N5F64
