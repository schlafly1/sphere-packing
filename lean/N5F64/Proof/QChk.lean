/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5F64.Proof.Ball
import N5Far.QChk
/-!
# Soundness of the second-order (`q`) witness test (64-bit port of `N5Far.QChk`)

`qOKd (cdata s T Ψ Φ) rT Q` certifies that for every configuration `x` of the cell `T × Ψ × Φ` and every offset
`e` of the other cell with `BH rT_j |e_j|`, the three normals at `x` see the moving witness `yv Q d e` positively.

**Infinite radii.** All radii (`midr`, `rhoI`, `ballD`, the other cell's `rT`) are only *upper bounds that may be
`+∞`* (`BH`). Every subtrahend of the final test is a saturating product/sum of them (`fmulU`, `sumHi`), so an
infinite radius makes the subtrahend `≥ B` and the strict test `sumHi [...] < lo` false (`sum3_lt` only fires on
a finite, passing test): an infinite radius can only reject. The norm bounds are re-checked here (`normsOK`).
The real expansion (`witness_real`, `q2_fnorm`) is the production one.
-/
set_option autoImplicit false

namespace N5F64
open Real SphereTriangles Iv

noncomputable section

/-- the moving witness as a real vector -/
def yv (Q : QW) (dt dp df et ep ef : ℝ) : Vec3 :=
  wv Q.w0 + dt • wv Q.uA.t + dp • wv Q.uA.p + df • wv Q.uA.f + et • wv Q.uB.t + ep • wv Q.uB.p + ef • wv Q.uB.f

lemma yv_swap (Q : QW) (dt dp df et ep ef : ℝ) : yv Q.swap et ep ef dt dp df = yv Q dt dp df et ep ef := by
  unfold yv QW.swap; apply N5Far.vext <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

lemma mem_zero' : (pt 0).Mem 0 := (mem_pt 0).of_eq (R_zero' (by decide))

lemma mem_ezI : ezI.Mem N5Far.ez := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [ezI, N5Far.ez, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · exact mem_zero'
  · exact mem_zero'
  · exact (mem_pt S).of_eq R_S

lemma mem_addV {A B : V3I} {a b : Vec3} (ha : A.Mem a) (hb : B.Mem b) : (addV A B).Mem (a + b) :=
  ⟨mem_add ha.1 hb.1, mem_add ha.2.1 hb.2.1, mem_add ha.2.2 hb.2.2⟩

/-- the frame data of `fdata` -/
lemma mem_fdata (s : Bool) (mt mp : Int64) :
    (fdata s mt mp).At.Mem (N5Far.Rz (R mp) N5Far.ey) ∧
    (fdata s mt mp).C.Mem (N5Far.Rz (R mp) (N5Far.Ry (R mt) N5Far.ez)) ∧
    (fdata s mt mp).Ap.Mem (N5Far.LpV s (R mt) (R mp)) := by
  have mt' := mem_sincosIv (mem_pt mt); have mp' := mem_sincosIv (mem_pt mp)
  have hC : (fdata s mt mp).C.Mem (N5Far.Rz (R mp) (N5Far.Ry (R mt) N5Far.ez)) := by
    refine ⟨?_, ?_, ?_⟩
    · exact (mem_mul mt'.1 mp'.2).of_eq (by vsimp; try ring)
    · exact (mem_mul mt'.1 mp'.1).of_eq (by vsimp; try ring)
    · exact mt'.2.of_eq (by vsimp; try ring)
  refine ⟨⟨?_, ?_, ?_⟩, hC, ?_⟩
  · exact (mem_neg mp'.1).of_eq (by vsimp; try ring)
  · exact mp'.2.of_eq (by vsimp; try ring)
  · exact mem_zero'.of_eq (by vsimp; try ring)
  · cases s
    · simp only [N5Far.LpV, Bool.false_eq_true, ite_false]; exact mem_ezI
    · simp only [N5Far.LpV, ite_true]; exact mem_addV mem_ezI hC

/-- `-(|g| |d|) ≤ d g` -/
lemma lin_one (d g : ℝ) : -(|g| * |d|) ≤ d * g := by
  rw [mul_comm, ← abs_mul]; exact neg_abs_le _

/-- one normal -/
theorem qNorm_sound {L1 L2 L3 : V3I} {N : V3I} {r rT : I3} {Q : QW} {rho D : Int64}
    {at_ ap af n0 n : Vec3}
    (hAt : L1.Mem (cross at_ n0)) (hAp : L2.Mem (cross ap n0)) (hAf : L3.Mem (cross af n0))
    (hN : N.Mem n0)
    {dt dp df et ep ef : ℝ} (hdt : BH r.t |dt|) (hdp : BH r.p |dp|) (hdf : BH r.f |df|)
    (het : BH rT.t |et|) (hep : BH rT.p |ep|) (hef : BH rT.f |ef|)
    {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : BH rho ρ) (hδ0 : 0 ≤ δ) (hδ : BH D δ)
    (hR : N5Far.nrm (n - n0 - dp • cross ap n0 - dt • cross at_ n0 - df • cross af n0) ≤ ρ)
    (hD : N5Far.nrm (n - n0) ≤ δ) (hn : Q.normsOK = true)
    (h : qNormL (L1, L2, L3) r rT Q rho D N = true) : 0 < dot n (yv Q dt dp df et ep ef) := by
  simp only [QW.normsOK, Bool.and_eq_true] at hn
  obtain ⟨⟨⟨⟨⟨⟨n0', n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩ := hn
  have WR := N5Far.witness_real n n0 (cross at_ n0) (cross ap n0) (cross af n0) (wv Q.w0) (wv Q.uA.t)
    (wv Q.uA.p) (wv Q.uA.f) (wv Q.uB.t) (wv Q.uB.p) (wv Q.uB.f) dt dp df et ep ef ρ δ hR hD
  unfold yv
  refine lt_of_lt_of_le ?_ WR
  simp only [qNormL, decide_eq_true_eq] at h
  -- the linear terms
  have m1 := mem_add (mem_dotW hN Q.uA.t) (mem_dotW hAt Q.w0)
  have m2 := mem_add (mem_dotW hN Q.uA.p) (mem_dotW hAp Q.w0)
  have m3 := mem_add (mem_dotW hN Q.uA.f) (mem_dotW hAf Q.w0)
  have m4 := mem_dotW hN Q.uB.t; have m5 := mem_dotW hN Q.uB.p; have m6 := mem_dotW hN Q.uB.f
  have L := bh_sumHi_cons (bh_fmulU (abs_nonneg _) (abs_nonneg _) (bh_iabs m1) hdt)
    (bh_sumHi_cons (bh_fmulU (abs_nonneg _) (abs_nonneg _) (bh_iabs m2) hdp)
    (bh_sumHi_cons (bh_fmulU (abs_nonneg _) (abs_nonneg _) (bh_iabs m3) hdf)
    (bh_sumHi_cons (bh_fmulU (abs_nonneg _) (abs_nonneg _) (bh_iabs m4) het)
    (bh_sumHi_cons (bh_fmulU (abs_nonneg _) (abs_nonneg _) (bh_iabs m5) hep)
    (bh_sumHi_cons (bh_fmulU (abs_nonneg _) (abs_nonneg _) (bh_iabs m6) hef) bh_sumHi_nil)))))
  -- the witness norm times the remainder
  have w0 := nrmOK_real n0'
  have hW := bh_fmulU w0.1 hρ0 (bh_pt (bd_of_nrmOK n0')) hρ
  -- the moving-part norms
  have bn := fun {w : W} {k : Int64} (h : nrmOK w k = true) => bh_pt (bd_of_nrmOK h)
  have pn := fun {w : W} {k : Int64} (h : nrmOK w k = true) => (nrmOK_real h).1
  have U := bh_sumHi_cons (bh_fmulU (pn n1) (abs_nonneg _) (bn n1) hdt)
    (bh_sumHi_cons (bh_fmulU (pn n2) (abs_nonneg _) (bn n2) hdp)
    (bh_sumHi_cons (bh_fmulU (pn n3) (abs_nonneg _) (bn n3) hdf)
    (bh_sumHi_cons (bh_fmulU (pn n4) (abs_nonneg _) (bn n4) het)
    (bh_sumHi_cons (bh_fmulU (pn n5) (abs_nonneg _) (bn n5) hep)
    (bh_sumHi_cons (bh_fmulU (pn n6) (abs_nonneg _) (bn n6) hef) bh_sumHi_nil)))))
  have U0 : 0 ≤ R Q.nA.t * |dt| + (R Q.nA.p * |dp| + (R Q.nA.f * |df| + (R Q.nB.t * |et| +
      (R Q.nB.p * |ep| + (R Q.nB.f * |ef| + 0))))) := by
    have := pn n1; have := pn n2; have := pn n3; have := pn n4; have := pn n5; have := pn n6; positivity
  have UD := bh_fmulU U0 hδ0 U hδ
  have hlt := sum3_lt L hW UD (mem_dotW hN Q.w0).1 h
  -- the centre value is finite since the test passed
  have hlo : R (dotW N Q.w0).lo ≤ dot n0 (wv Q.w0) := by
    refine (mem_dotW hN Q.w0).2.2.1.resolve_left (fun hl => ?_)
    have : R (dotW N Q.w0).lo < 0 := R_neg (by omega)
    have := mul_nonneg w0.1 hρ0; have := mul_nonneg U0 hδ0
    have : 0 ≤ |dot n0 (wv Q.uA.t) + dot (cross at_ n0) (wv Q.w0)| * |dt| +
      (|dot n0 (wv Q.uA.p) + dot (cross ap n0) (wv Q.w0)| * |dp| +
      (|dot n0 (wv Q.uA.f) + dot (cross af n0) (wv Q.w0)| * |df| + (|dot n0 (wv Q.uB.t)| * |et| +
      (|dot n0 (wv Q.uB.p)| * |ep| + (|dot n0 (wv Q.uB.f)| * |ef| + 0))))) := by positivity
    linarith
  have g1 := lin_one dt (dot n0 (wv Q.uA.t) + dot (cross at_ n0) (wv Q.w0))
  have g2 := lin_one dp (dot n0 (wv Q.uA.p) + dot (cross ap n0) (wv Q.w0))
  have g3 := lin_one df (dot n0 (wv Q.uA.f) + dot (cross af n0) (wv Q.w0))
  have g4 := lin_one et (dot n0 (wv Q.uB.t)); have g5 := lin_one ep (dot n0 (wv Q.uB.p))
  have g6 := lin_one ef (dot n0 (wv Q.uB.f))
  have tw : N5Far.nrm (wv Q.w0) * ρ ≤ R Q.nw * ρ := mul_le_mul_of_nonneg_right (nrm_wv_le n0') hρ0
  have nu := fun (d : ℝ) {w : W} {k : Int64} (h : nrmOK w k = true) =>
    (mul_comm (R k) |d|) ▸ mul_le_mul_of_nonneg_left (nrm_wv_le h) (abs_nonneg d)
  have u1 := nu dt n1; have u2 := nu dp n2; have u3 := nu df n3
  have u4 := nu et n4; have u5 := nu ep n5; have u6 := nu ef n6
  have tU : (|dt| * N5Far.nrm (wv Q.uA.t) + |dp| * N5Far.nrm (wv Q.uA.p) + |df| * N5Far.nrm (wv Q.uA.f) +
      |et| * N5Far.nrm (wv Q.uB.t) + |ep| * N5Far.nrm (wv Q.uB.p) + |ef| * N5Far.nrm (wv Q.uB.f)) * δ ≤
      (R Q.nA.t * |dt| + (R Q.nA.p * |dp| + (R Q.nA.f * |df| + (R Q.nB.t * |et| +
      (R Q.nB.p * |ep| + (R Q.nB.f * |ef| + 0)))))) * δ :=
    mul_le_mul_of_nonneg_right (by linarith) hδ0
  linarith

end

/-! ### the cell test on the shared cell data -/

lemma cdata_L (s : Bool) (T Ψ Φ : Iv) :
    (cdata s T Ψ Φ).L.get =
      ((crossI (fdata s (midr T).1 (midr Ψ).1).At (cdata s T Ψ Φ).N.1,
        crossI (fdata s (midr T).1 (midr Ψ).1).Ap (cdata s T Ψ Φ).N.1,
        crossI (fdata s (midr T).1 (midr Ψ).1).C (cdata s T Ψ Φ).N.1),
       (crossI (fdata s (midr T).1 (midr Ψ).1).At (cdata s T Ψ Φ).N.2.1,
        crossI (fdata s (midr T).1 (midr Ψ).1).Ap (cdata s T Ψ Φ).N.2.1,
        crossI (fdata s (midr T).1 (midr Ψ).1).C (cdata s T Ψ Φ).N.2.1),
       (crossI (fdata s (midr T).1 (midr Ψ).1).At (cdata s T Ψ Φ).N.2.2,
        crossI (fdata s (midr T).1 (midr Ψ).1).Ap (cdata s T Ψ Φ).N.2.2,
        crossI (fdata s (midr T).1 (midr Ψ).1).C (cdata s T Ψ Φ).N.2.2)) := rfl

lemma cdata_rho (s : Bool) (T Ψ Φ : Iv) : (cdata s T Ψ Φ).rho = rhoI s (midr T).1 (qRad T Ψ Φ) := by
  cases s <;> simp only [cdata, cdataF, fdata, rhoI, kapI, rhoS, Bool.false_eq_true, ite_false, ite_true]

lemma rhoR_eq : rhoR = N5Far.rhoR := rfl

/-- **soundness of the `q` test** (one cell, every offset of the other cell within its possibly infinite radii) -/
theorem qOKd_sound {s : Bool} {T Ψ Φ : Iv} {t ψ φ : ℝ} (ht : T.Mem t) (hψ : Ψ.Mem ψ) (hφ : Φ.Mem φ) {rT : I3}
    {Q : QW} (h : qOKd (cdata s T Ψ Φ) rT Q = true) {et ep ef : ℝ} (het : BH rT.t |et|) (hep : BH rT.p |ep|)
    (hef : BH rT.f |ef|) :
    ∀ k, 0 < dot (N5Far.fnorm t ψ (φ + N5Far.beta s ψ) k)
      (yv Q (t - R (midr T).1) (ψ - R (midr Ψ).1) (φ - R (midr Φ).1) et ep ef) := by
  have hN := mem_cdataN s T Ψ Φ
  obtain ⟨hAt, hC, hAp⟩ := mem_fdata s (midr T).1 (midr Ψ).1
  have dt : BH (qRad T Ψ Φ).t |t - R (midr T).1| := bh_midr ht
  have dp : BH (qRad T Ψ Φ).p |ψ - R (midr Ψ).1| := bh_midr hψ
  have df : BH (qRad T Ψ Φ).f |φ - R (midr Φ).1| := bh_midr hφ
  have hρ := bh_rhoI s (midr T).1 (r := qRad T Ψ Φ) (abs_nonneg _) dp (abs_nonneg _) dt (abs_nonneg _) df
  have hρ0 : 0 ≤ 127 / 128 * rhoR s (R (midr T).1) |ψ - R (midr Ψ).1| |t - R (midr T).1| |φ - R (midr Φ).1| :=
    mul_nonneg (by norm_num) (N5Far.rhoR_nonneg s _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _))
  have hR := fun k => N5Far.q2_fnorm s t ψ φ (R (midr T).1) (R (midr Ψ).1) (R (midr Φ).1) k
  rw [← rhoR_eq] at hR
  have hB := bh_ballD s ht hψ hφ
  have hδ0 : 0 ≤ 127 / 128 * (|t - R (midr T).1| + (if s then 2 * |cos (R (midr T).1 / 2)| else 1) *
      |ψ - R (midr Ψ).1|) + 3 / 4 * |φ - R (midr Φ).1| := by split_ifs <;> positivity
  have hD := fun k => N5Far.disp s t (R (midr T).1) ψ (R (midr Ψ).1) φ (R (midr Φ).1) k
  simp only [qOKd, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hn, q0⟩, q1⟩, q2⟩ := h
  rw [cdata_L, cdata_r, cdata_rho, cdata_D] at q0 q1 q2
  intro k; fin_cases k
  · have X := qNorm_sound (mem_crossI hAt hN.1) (mem_crossI hAp hN.1) (mem_crossI hC hN.1) hN.1 dt dp df het hep hef
      hρ0 hρ hδ0 hB (hR 0) (hD 0) hn
    exact X q0
  · exact qNorm_sound (mem_crossI hAt hN.2.1) (mem_crossI hAp hN.2.1) (mem_crossI hC hN.2.1) hN.2.1 dt dp df
      het hep hef hρ0 hρ hδ0 hB (hR 1) (hD 1) hn q1
  · exact qNorm_sound (mem_crossI hAt hN.2.2) (mem_crossI hAp hN.2.2) (mem_crossI hC hN.2.2) hN.2.2 dt dp df
      het hep hef hρ0 hρ hδ0 hB (hR 2) (hD 2) hn q2

/-- **pair lemma**: a `q` witness passing both cell tests gives one direction seen positively by all six
normals -/
theorem qPair_sound {sA sB : Bool} {TA ΨA ΦA TB ΨB ΦB : Iv} {tA ψA φA tB ψB φB : ℝ}
    (htA : TA.Mem tA) (hψA : ΨA.Mem ψA) (hφA : ΦA.Mem φA) (htB : TB.Mem tB) (hψB : ΨB.Mem ψB) (hφB : ΦB.Mem φB)
    {Q : QW} (hA : qOKd (cdata sA TA ΨA ΦA) (cdata sB TB ΨB ΦB).r Q = true)
    (hB : qOKd (cdata sB TB ΨB ΦB) (cdata sA TA ΨA ΦA).r Q.swap = true) :
    ∃ y, (∀ k, 0 < dot (N5Far.fnorm tA ψA (φA + N5Far.beta sA ψA) k) y) ∧
      (∀ k, 0 < dot (N5Far.fnorm tB ψB (φB + N5Far.beta sB ψB) k) y) := by
  refine ⟨_, qOKd_sound htA hψA hφA hA (bh_midr htB) (bh_midr hψB) (bh_midr hφB), ?_⟩
  have := qOKd_sound htB hψB hφB hB (bh_midr htA) (bh_midr hψA) (bh_midr hφA)
  rwa [yv_swap] at this

end N5F64
