/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5F64.Proof.Cell
import N5Far.Ball
/-!
# The ball test (64-bit port of `N5Far.Ball`)

`okV V w D` with `w.ok` (`nrmOK`, `‖wv w‖ ≤ R nw`): if every true normal is within `δ` of the centre normal
enclosed by `V`, and `BH D δ` (`D` an upper bound of `δ`, **possibly `+∞`**), then the true normal sees `wv w`
positively. With `D` infinite the product `fmulU nw D` saturates and `okV` is false (`okV_scalar`), so an infinite
radius can only reject.

`cellOKd_sound`: the cell test on the shared-evaluation cell data `cdata` (the displacement bound is the
production real lemma `N5Far.disp`, the radius bound `bh_ballD`).
-/
set_option autoImplicit false

namespace N5F64
open Real SphereTriangles Iv

lemma en2_wv (w : W) : N5Far.en2 (wv w) = R w.x ^ 2 + R w.y ^ 2 + R w.z ^ 2 := by
  simp only [N5Far.en2, dot, wv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring

lemma nrm_wv_le {w : W} {n : Int64} (h : nrmOK w n = true) : N5Far.nrm (wv w) ≤ R n := by
  obtain ⟨h0, h1⟩ := nrmOK_real h
  exact N5Far.nrm_le_of h0 (by rw [en2_wv]; exact h1)

lemma bd_of_nrmOK {w : W} {n : Int64} (h : nrmOK w n = true) : Bd n := by
  obtain ⟨h0, h1, -⟩ := nrmOK_sound h
  unfold Bd; omega

lemma dot_sub' (a b c : Vec3) : dot (a - b) c = dot a c - dot b c := by
  simp only [dot, Pi.sub_apply]; ring

/-- **the ball test** -/
theorem okV_sound {V : V3I} {n x : Vec3} (hV : V.Mem n) {D : Int64} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : BH D δ)
    (hx : N5Far.nrm (x - n) ≤ δ) {w : WA} (hw : w.ok = true) (h : okV V w D = true) : 0 < dot x (wv w.w) := by
  have hw' : nrmOK w.w w.nw = true := hw
  have hd := mem_dotW hV w.w
  have hn := nrmOK_real hw'
  have hnw := nrm_wv_le hw'
  obtain ⟨hl, hlt⟩ := okV_scalar h hd.1 hn.1 hδ0 (bh_pt (bd_of_nrmOK hw')) hδ
  -- the centre normal: `dot n w ≥ R lo` (the lower end is finite since it is positive)
  have hlo : R (dotW V w.w).lo ≤ dot n (wv w.w) := by
    rcases hd.2.2.1 with c | c
    · exact absurd c (by omega)
    · exact c
  have hab := N5Far.abs_dot_le (x - n) (wv w.w)
  have e : dot x (wv w.w) = dot n (wv w.w) + dot (x - n) (wv w.w) := by rw [dot_sub']; ring
  have h1 : N5Far.nrm (x - n) * N5Far.nrm (wv w.w) ≤ δ * R w.nw :=
    mul_le_mul hx hnw (N5Far.nrm_nonneg _) hδ0
  have h2 := neg_abs_le (dot (x - n) (wv w.w))
  rw [e]
  linarith

/-! ### the cell data -/

lemma fdata_F (s : Bool) (mt mp : Int64) : (fdata s mt mp).F = frameI s (pt mt) (pt mp) := by
  cases s <;> simp only [fdata, frameI, Bool.false_eq_true, ite_false, ite_true]

lemma cdata_D (s : Bool) (T Ψ Φ : Iv) : (cdata s T Ψ Φ).D = ballD s T Ψ Φ := by
  cases s <;> simp only [cdata, cdataF, fdata, ballD, kapI, Bool.false_eq_true, ite_false, ite_true]

lemma cdata_r (s : Bool) (T Ψ Φ : Iv) : (cdata s T Ψ Φ).r = qRad T Ψ Φ := rfl

/-- the centre normals of `cdata` -/
lemma mem_cdataN (s : Bool) (T Ψ Φ : Iv) :
    NMem (cdata s T Ψ Φ).N (R (midr T).1) (R (midr Ψ).1) (R (midr Φ).1 + N5Far.beta s (R (midr Ψ).1)) := by
  have hF := mem_frameI s (mem_pt (midr T).1) (mem_pt (midr Ψ).1)
  rw [← fdata_F] at hF
  have hs : (fdata s (midr T).1 (midr Ψ).1).F.south = s := by rw [fdata_F]; cases s <;> rfl
  obtain ⟨p0, p1, p2⟩ := mem_pvB (mem_pt (midr Φ).1)
  have v0 := mem_applyF hF p0; have v1 := mem_applyF hF p1; have v2 := mem_applyF hF p2
  rw [hs, N5Far.realF_pv] at v0 v1 v2
  exact ⟨mem_crossI v2 v1, mem_crossI v0 v2, mem_crossI v1 v0⟩

/-- **soundness of the cell test** on the shared cell data -/
theorem cellOKd_sound {s : Bool} {T Ψ Φ : Iv} {t ψ φ : ℝ} (ht : T.Mem t) (hψ : Ψ.Mem ψ) (hφ : Φ.Mem φ)
    {w : WA} (h : cellOKd (cdata s T Ψ Φ) w = true) :
    ∀ k, 0 < dot (N5Far.fnorm t ψ (φ + N5Far.beta s ψ) k) (wv w.w) := by
  have hN := mem_cdataN s T Ψ Φ
  have hB := bh_ballD s ht hψ hφ
  rw [← cdata_D] at hB
  have hδ0 : 0 ≤ 127 / 128 * (|t - R (midr T).1| + (if s then 2 * |cos (R (midr T).1 / 2)| else 1) *
      |ψ - R (midr Ψ).1|) + 3 / 4 * |φ - R (midr Φ).1| := by split_ifs <;> positivity
  have hD := fun k => N5Far.disp s t (R (midr T).1) ψ (R (midr Ψ).1) φ (R (midr Φ).1) k
  simp only [cellOKd, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hw, h0⟩, h1⟩, h2⟩ := h
  intro k; fin_cases k
  · exact okV_sound hN.1 hδ0 hB (hD 0) hw h0
  · exact okV_sound hN.2.1 hδ0 hB (hD 1) hw h1
  · exact okV_sound hN.2.2 hδ0 hB (hD 2) hw h2

end N5F64
