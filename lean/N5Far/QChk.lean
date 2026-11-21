/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Far.Q2
/-!
# Soundness of the second-order (`q`) witness test `qOK`

`qOK s T Ψ Φ rT Q` certifies: for every configuration `x` of the own cell `A = T × Ψ × Φ` (frame `s`) and every
offset `e` of the other cell with `|e_j| ≤ rT_j`, all three normals of `A` at `x` see the moving witness
`y = w₀ + Σ_j d_j u^A_j + Σ_j e_j u^B_j` (`d = x − x₀`) positively. The proof combines the second-order expansion
(`q2_std`, `q2_south`), the Lipschitz ball (`disp`), and Cauchy–Schwarz.
-/
namespace N5Far
open Real SphereTriangles Iv

noncomputable section

/-- the moving witness as a real vector -/
def yv (Q : QW) (dt dp df et ep ef : ℝ) : Vec3 :=
  wv Q.w0 + dt • wv Q.uA.t + dp • wv Q.uA.p + df • wv Q.uA.f + et • wv Q.uB.t + ep • wv Q.uB.p + ef • wv Q.uB.f

lemma yv_swap (Q : QW) (dt dp df et ep ef : ℝ) : yv Q.swap et ep ef dt dp df = yv Q dt dp df et ep ef := by
  unfold yv QW.swap; apply vext <;> vsimp <;> ring

lemma term_bound (d : ℝ) (M u : Vec3) {D : ℝ} (hD : nrm M ≤ D) : -(|d| * nrm u * D) ≤ d * dot M u := by
  have h1 := abs_dot_le M u
  have h2 : |d * dot M u| ≤ |d| * nrm u * D := by
    rw [abs_mul]
    calc |d| * |dot M u| ≤ |d| * (nrm M * nrm u) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |d| * (D * nrm u) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD (nrm_nonneg _)) (abs_nonneg _)
      _ = |d| * nrm u * D := by ring
  linarith [neg_abs_le (d * dot M u)]

lemma witness_real (n N0 Lt Lp Lf w0 ut up uf vt vp vf : Vec3) (dt dp df et ep ef ρ D : ℝ)
    (hR : nrm (n - N0 - dp • Lp - dt • Lt - df • Lf) ≤ ρ) (hD : nrm (n - N0) ≤ D) :
    dot N0 w0 + dt * (dot N0 ut + dot Lt w0) + dp * (dot N0 up + dot Lp w0) + df * (dot N0 uf + dot Lf w0) +
      et * dot N0 vt + ep * dot N0 vp + ef * dot N0 vf - nrm w0 * ρ -
      (|dt| * nrm ut + |dp| * nrm up + |df| * nrm uf + |et| * nrm vt + |ep| * nrm vp + |ef| * nrm vf) * D ≤
    dot n (w0 + dt • ut + dp • up + df • uf + et • vt + ep • vp + ef • vf) := by
  set Rm := n - N0 - dp • Lp - dt • Lt - df • Lf with hRm
  set M := n - N0 with hM
  have key : dot n (w0 + dt • ut + dp • up + df • uf + et • vt + ep • vp + ef • vf) =
      dot N0 w0 + dt * (dot N0 ut + dot Lt w0) + dp * (dot N0 up + dot Lp w0) + df * (dot N0 uf + dot Lf w0) +
      et * dot N0 vt + ep * dot N0 vp + ef * dot N0 vf + dot Rm w0 +
      (dt * dot M ut + dp * dot M up + df * dot M uf + et * dot M vt + ep * dot M vp + ef * dot M vf) := by
    rw [hRm, hM]; vsimp; ring
  rw [key]
  have b0 : -(nrm w0 * ρ) ≤ dot Rm w0 := by
    have := abs_dot_le Rm w0
    have := mul_le_mul_of_nonneg_right hR (nrm_nonneg w0)
    linarith [neg_abs_le (dot Rm w0)]
  have := term_bound dt M ut hD; have := term_bound dp M up hD; have := term_bound df M uf hD
  have := term_bound et M vt hD; have := term_bound ep M vp hD; have := term_bound ef M vf hD
  nlinarith

/-! ### the expansion in `fnorm` form -/

def LpV (s : Bool) (t0 ψ0 : ℝ) : Vec3 := if s then ez + Rz ψ0 (Ry t0 ez) else ez

def rhoR (s : Bool) (t0 a b c : ℝ) : ℝ :=
  if s then 37 / 64 * (b ^ 2 + c ^ 2) + b * c + 2 * a * b + 2 * |cos (t0 / 2)| * a * c +
      (37 / 64 * |sin t0| + (1 + cos t0) * (1 + 2 / 3 * a)) * a ^ 2
  else 37 / 64 * (a ^ 2 + b ^ 2 + c ^ 2) + a * b + a * c + b * c

lemma rhoR_nonneg (s : Bool) (t0 : ℝ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ rhoR s t0 a b c := by
  have hc1 : 0 ≤ 1 + cos t0 := by linarith [neg_one_le_cos t0]
  unfold rhoR; split_ifs <;> positivity

theorem q2_fnorm (s : Bool) (t ψ φ t0 ψ0 φ0 : ℝ) (k : Fin 3) :
    nrm (fnorm t ψ (φ + beta s ψ) k - fnorm t0 ψ0 (φ0 + beta s ψ0) k
      - (ψ - ψ0) • cross (LpV s t0 ψ0) (fnorm t0 ψ0 (φ0 + beta s ψ0) k)
      - (t - t0) • cross (Rz ψ0 ey) (fnorm t0 ψ0 (φ0 + beta s ψ0) k)
      - (φ - φ0) • cross (Rz ψ0 (Ry t0 ez)) (fnorm t0 ψ0 (φ0 + beta s ψ0) k)) ≤
      127 / 128 * rhoR s t0 |ψ - ψ0| |t - t0| |φ - φ0| := by
  have hn := nrm_n0 k
  have hr := rhoR_nonneg s t0 (abs_nonneg (ψ - ψ0)) (abs_nonneg (t - t0)) (abs_nonneg (φ - φ0))
  cases s
  · simp only [beta, Bool.false_eq_true, ite_false, add_zero, LpV]
    rw [fnorm_eq, fnorm_eq]
    have := q2_std (ψ - ψ0) (t - t0) (φ - φ0) ψ0 t0 φ0 (n0 k)
    simp only [add_sub_cancel] at this
    refine this.trans ?_
    unfold rhoR; simp only [Bool.false_eq_true, ite_false, sq_abs]
    have h2 : 0 ≤ 37 / 64 * ((ψ - ψ0) ^ 2 + (t - t0) ^ 2 + (φ - φ0) ^ 2) + |ψ - ψ0| * |t - t0| +
        |ψ - ψ0| * |φ - φ0| + |t - t0| * |φ - φ0| := by unfold rhoR at hr; simpa [sq_abs] using hr
    linarith [mul_le_mul_of_nonneg_left hn h2]
  · simp only [beta, ite_true, LpV]
    rw [fnorm_eq, fnorm_eq, add_comm φ ψ, add_comm φ0 ψ0, ← Rz_Rz ψ φ, ← Rz_Rz ψ0 φ0]
    have := q2_south (ψ - ψ0) (t - t0) (φ - φ0) ψ0 t0 φ0 (n0 k)
    simp only [add_sub_cancel] at this
    refine this.trans ?_
    unfold rhoR; simp only [ite_true, sq_abs]
    have h2 : 0 ≤ 37 / 64 * ((t - t0) ^ 2 + (φ - φ0) ^ 2) + |t - t0| * |φ - φ0| + 2 * |ψ - ψ0| * |t - t0| +
        2 * |cos (t0 / 2)| * |ψ - ψ0| * |φ - φ0| +
        (37 / 64 * |sin t0| + (1 + cos t0) * (1 + 2 / 3 * |ψ - ψ0|)) * (ψ - ψ0) ^ 2 := by
      unfold rhoR at hr; simpa [sq_abs] using hr
    linarith [mul_le_mul_of_nonneg_left hn h2]

/-! ### the integer remainder bound -/

lemma rhoR_mono (s : Bool) (t0 : ℝ) {a b c A B C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : a ≤ A) (hB : b ≤ B) (hC : c ≤ C) : rhoR s t0 a b c ≤ rhoR s t0 A B C := by
  have hc1 : 0 ≤ 1 + cos t0 := by linarith [neg_one_le_cos t0]
  have := ha.trans hA; have := hb.trans hB; have := hc.trans hC
  unfold rhoR; split_ifs
  · gcongr
  · gcongr

lemma rhoI_sound (s : Bool) (mt : Int) (r : I3) (hp : 0 ≤ r.p) (ht : 0 ≤ r.t) (hf : 0 ≤ r.f) {a b c : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ R r.p) (hb0 : 0 ≤ b) (hb : b ≤ R r.t) (hc0 : 0 ≤ c) (hc : c ≤ R r.f) :
    127 / 128 * rhoR s (R mt) a b c ≤ R (rhoI s mt r) := by
  have hS := S_pos
  have hS0 : (S : ℝ) ≠ 0 := hS.ne'
  have pp : (0 : ℝ) ≤ r.p := by exact_mod_cast hp
  have tt : (0 : ℝ) ≤ r.t := by exact_mod_cast ht
  have ff : (0 : ℝ) ≤ r.f := by exact_mod_cast hf
  refine le_trans (mul_le_mul_of_nonneg_left (rhoR_mono s (R mt) ha0 hb0 hc0 ha hb hc) (by norm_num)) ?_
  have h128 : (0 : Int) < 128 * S := by have := S_posZ; omega
  cases s
  · simp only [rhoR, rhoI, rhoS, Bool.false_eq_true, ite_false]
    set X : Int := cdiv (37 * (r.p * r.p + r.t * r.t + r.f * r.f)) 64 + r.p * r.t + r.p * r.f + r.t * r.f
    have hX : 37 * ((r.p : ℝ) * r.p + r.t * r.t + r.f * r.f) / 64 + r.p * r.t + r.p * r.f + r.t * r.f ≤ X := by
      have := le_cdiv (37 * (r.p * r.p + r.t * r.t + r.f * r.f)) 64 (by norm_num)
      simp only [X]; push_cast at this ⊢; (try linarith)
    have hR := le_cdiv (127 * X) (128 * S) h128
    calc 127 / 128 * (37 / 64 * (R r.p ^ 2 + R r.t ^ 2 + R r.f ^ 2) + R r.p * R r.t + R r.p * R r.f + R r.t * R r.f)
        = 127 * (37 * ((r.p : ℝ) * r.p + r.t * r.t + r.f * r.f) / 64 + r.p * r.t + r.p * r.f + r.t * r.f) /
            (128 * S) / S := by unfold R; field_simp
      _ ≤ 127 * (X : ℝ) / (128 * S) / S := by gcongr
      _ ≤ R (cdiv (127 * X) (128 * S)) := by
          unfold R; apply div_le_div_of_nonneg_right _ hS.le; push_cast at hR ⊢; exact hR
  · simp only [rhoR, rhoI, rhoS, ite_true]
    set sc := sincosIv (pt mt)
    have msc := mem_sincosIv (mem_pt mt)
    have hSN : |sin (R mt)| ≤ R (iabs sc.1) := iabs_sound msc.1
    have hC1 : 1 + cos (R mt) ≤ R (S + sc.2.hi) := by rw [R_add, R_S]; linarith [msc.2.2]
    have hK : 2 * |cos (R mt / 2)| ≤ R (kapI true mt) := by have := kap_sound true mt; simpa using this
    have c1 : 0 ≤ 1 + cos (R mt) := by linarith [neg_one_le_cos (R mt)]
    set SN := iabs sc.1; set C1 := S + sc.2.hi; set K := kapI true mt
    set Y : Int := cdiv (37 * (r.t * r.t + r.f * r.f)) 64 + r.t * r.f + 2 * r.p * r.t + cdiv (K * r.p * r.f) S +
      cdiv (37 * SN * r.p * r.p) (64 * S) + cdiv (C1 * r.p * r.p) S + cdiv (2 * C1 * r.p * r.p * r.p) (3 * S * S)
    have l1 := le_cdiv (37 * (r.t * r.t + r.f * r.f)) 64 (by norm_num)
    have l2 := le_cdiv (K * r.p * r.f) S S_posZ
    have l3 := le_cdiv (37 * SN * r.p * r.p) (64 * S) (by have := S_posZ; omega)
    have l4 := le_cdiv (C1 * r.p * r.p) S S_posZ
    have l5 := le_cdiv (2 * C1 * r.p * r.p * r.p) (3 * S * S) (by have := S_posZ; positivity)
    push_cast at l1 l2 l3 l4 l5
    have hY : 37 * ((r.t : ℝ) * r.t + r.f * r.f) / 64 + r.t * r.f + 2 * r.p * r.t + K * r.p * r.f / S +
        37 * SN * r.p * r.p / (64 * S) + C1 * r.p * r.p / S + 2 * C1 * r.p * r.p * r.p / (3 * S * S) ≤ Y := by
      simp only [Y]; push_cast; (try linarith)
    have hR := le_cdiv (127 * Y) (128 * S) h128
    have eK : R K = (K : ℝ) / S := rfl
    have eSN : R SN = (SN : ℝ) / S := rfl
    have eC1 : R C1 = (C1 : ℝ) / S := rfl
    have step : 37 / 64 * (R r.t ^ 2 + R r.f ^ 2) + R r.t * R r.f + 2 * R r.p * R r.t +
        2 * |cos (R mt / 2)| * R r.p * R r.f +
        (37 / 64 * |sin (R mt)| + (1 + cos (R mt)) * (1 + 2 / 3 * R r.p)) * R r.p ^ 2 ≤
        37 / 64 * (R r.t ^ 2 + R r.f ^ 2) + R r.t * R r.f + 2 * R r.p * R r.t + R K * R r.p * R r.f +
        (37 / 64 * R SN + R C1 * (1 + 2 / 3 * R r.p)) * R r.p ^ 2 := by
      have P0 : 0 ≤ R r.p := by unfold R; positivity
      have F0 : 0 ≤ R r.f := by unfold R; positivity
      gcongr
    refine le_trans (mul_le_mul_of_nonneg_left step (by norm_num)) ?_
    calc 127 / 128 * (37 / 64 * (R r.t ^ 2 + R r.f ^ 2) + R r.t * R r.f + 2 * R r.p * R r.t + R K * R r.p * R r.f +
        (37 / 64 * R SN + R C1 * (1 + 2 / 3 * R r.p)) * R r.p ^ 2)
        = 127 * (37 * ((r.t : ℝ) * r.t + r.f * r.f) / 64 + r.t * r.f + 2 * r.p * r.t + K * r.p * r.f / S +
          37 * SN * r.p * r.p / (64 * S) + C1 * r.p * r.p / S + 2 * C1 * r.p * r.p * r.p / (3 * S * S)) /
            (128 * S) / S := by rw [eK, eSN, eC1]; unfold R; field_simp; (try ring)
      _ ≤ 127 * (Y : ℝ) / (128 * S) / S := by gcongr
      _ ≤ R (cdiv (127 * Y) (128 * S)) := by
          unfold R; apply div_le_div_of_nonneg_right _ hS.le; push_cast at hR ⊢; exact hR

/-! ### memberships of the axis enclosures -/

lemma mem_zero' : (pt 0).Mem 0 := (mem_pt 0).of_eq R_zero

lemma mem_ezI : ezI.Mem ez := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [ezI, ez, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  · exact mem_zero'
  · exact mem_zero'
  · exact (mem_pt S).of_eq R_S

lemma mem_addV {A B : V3I} {a b : Vec3} (ha : A.Mem a) (hb : B.Mem b) : (addV A B).Mem (a + b) :=
  ⟨mem_add ha.1 hb.1, mem_add ha.2.1 hb.2.1, mem_add ha.2.2 hb.2.2⟩

lemma mem_qAt {Ψ : Iv} {ψ : ℝ} (h : Ψ.Mem ψ) : (qAt Ψ).Mem (Rz ψ ey) := by
  have m := mem_sincosIv h
  refine ⟨?_, ?_, ?_⟩
  · exact (mem_neg m.1).of_eq (by vsimp; try ring)
  · exact m.2.of_eq (by vsimp; try ring)
  · exact mem_zero'.of_eq (by vsimp; try ring)

lemma mem_qCen {T Ψ : Iv} {t ψ : ℝ} (ht : T.Mem t) (hψ : Ψ.Mem ψ) : (qCen T Ψ).Mem (Rz ψ (Ry t ez)) := by
  have mt := mem_sincosIv ht; have mψ := mem_sincosIv hψ
  refine ⟨?_, ?_, ?_⟩
  · exact (mem_mul mt.1 mψ.2).of_eq (by vsimp; try ring)
  · exact (mem_mul mt.1 mψ.1).of_eq (by vsimp; try ring)
  · exact mt.2.of_eq (by vsimp; try ring)

/-! ### one normal -/

lemma lin_term (d g : ℝ) (G r : Int) (hg : |g| ≤ R G) (hd : |d| ≤ R r) : -R (cdiv (G * r) S) ≤ d * g := by
  have h1 : R G * R r ≤ R (cdiv (G * r) S) := by
    rw [R_mul_R]; exact R_cdiv_S _
  have h2 : |d| * |g| ≤ R r * R G := mul_le_mul hd hg (abs_nonneg _) ((abs_nonneg d).trans hd)
  have h3 : -(|d| * |g|) ≤ d * g := by rw [← abs_mul]; exact neg_abs_le _
  nlinarith

lemma R_mulI (n r : Int) : R (n * r) = (n : ℝ) * R r := by unfold R; push_cast; ring

lemma nu_term (d : ℝ) (u : Vec3) (n r : Int) (hu : nrm u ≤ n) (hd : |d| ≤ R r) : |d| * nrm u ≤ R (n * r) := by
  rw [R_mulI, mul_comm (n : ℝ)]
  exact mul_le_mul hd hu (nrm_nonneg _) ((abs_nonneg d).trans hd)

theorem qNorm_sound {At Ap Af N : V3I} {r rT : I3} {Q : QW} {rho D : Int} {at_ ap af n0 n : Vec3}
    (hAt : At.Mem at_) (hAp : Ap.Mem ap) (hAf : Af.Mem af) (hN : N.Mem n0)
    {dt dp df et ep ef : ℝ} (hdt : |dt| ≤ R r.t) (hdp : |dp| ≤ R r.p) (hdf : |df| ≤ R r.f)
    (het : |et| ≤ R rT.t) (hep : |ep| ≤ R rT.p) (hef : |ef| ≤ R rT.f)
    (hR : nrm (n - n0 - dp • cross ap n0 - dt • cross at_ n0 - df • cross af n0) ≤ R rho)
    (hD : nrm (n - n0) ≤ R D)
    (hw : nrm (wv Q.w0) ≤ Q.nw) (h1 : nrm (wv Q.uA.t) ≤ Q.nA.t) (h2 : nrm (wv Q.uA.p) ≤ Q.nA.p)
    (h3 : nrm (wv Q.uA.f) ≤ Q.nA.f) (h4 : nrm (wv Q.uB.t) ≤ Q.nB.t) (h5 : nrm (wv Q.uB.p) ≤ Q.nB.p)
    (h6 : nrm (wv Q.uB.f) ≤ Q.nB.f)
    (h : qNorm At Ap Af r rT Q rho D N = true) : 0 < dot n (yv Q dt dp df et ep ef) := by
  have WR := witness_real n n0 (cross at_ n0) (cross ap n0) (cross af n0) (wv Q.w0) (wv Q.uA.t) (wv Q.uA.p)
    (wv Q.uA.f) (wv Q.uB.t) (wv Q.uB.p) (wv Q.uB.f) dt dp df et ep ef (R rho) (R D) hR hD
  unfold yv
  refine lt_of_lt_of_le ?_ WR
  simp only [qNorm, qNormL, decide_eq_true_eq] at h
  have hl := (mem_dotW hN Q.w0).1
  have g1 := lin_term dt _ _ _ (iabs_sound (mem_add (mem_dotW hN Q.uA.t) (mem_dotW (mem_crossI hAt hN) Q.w0))) hdt
  have g2 := lin_term dp _ _ _ (iabs_sound (mem_add (mem_dotW hN Q.uA.p) (mem_dotW (mem_crossI hAp hN) Q.w0))) hdp
  have g3 := lin_term df _ _ _ (iabs_sound (mem_add (mem_dotW hN Q.uA.f) (mem_dotW (mem_crossI hAf hN) Q.w0))) hdf
  have g4 := lin_term et _ _ _ (iabs_sound (mem_dotW hN Q.uB.t)) het
  have g5 := lin_term ep _ _ _ (iabs_sound (mem_dotW hN Q.uB.p)) hep
  have g6 := lin_term ef _ _ _ (iabs_sound (mem_dotW hN Q.uB.f)) hef
  have rho0 : 0 ≤ R rho := (nrm_nonneg _).trans hR
  have D0 : 0 ≤ R D := (nrm_nonneg _).trans hD
  have tw : nrm (wv Q.w0) * R rho ≤ R (Q.nw * rho) := by
    rw [R_mulI]; exact mul_le_mul_of_nonneg_right hw rho0
  have u1 := nu_term dt _ _ _ h1 hdt; have u2 := nu_term dp _ _ _ h2 hdp; have u3 := nu_term df _ _ _ h3 hdf
  have u4 := nu_term et _ _ _ h4 het; have u5 := nu_term ep _ _ _ h5 hep; have u6 := nu_term ef _ _ _ h6 hef
  set U : Int := Q.nA.t * r.t + Q.nA.p * r.p + Q.nA.f * r.f + Q.nB.t * rT.t + Q.nB.p * rT.p + Q.nB.f * rT.f
    with hU
  have hUR : |dt| * nrm (wv Q.uA.t) + |dp| * nrm (wv Q.uA.p) + |df| * nrm (wv Q.uA.f) + |et| * nrm (wv Q.uB.t) +
      |ep| * nrm (wv Q.uB.p) + |ef| * nrm (wv Q.uB.f) ≤ R U := by
    simp only [hU, R_add]; linarith
  have tU : (|dt| * nrm (wv Q.uA.t) + |dp| * nrm (wv Q.uA.p) + |df| * nrm (wv Q.uA.f) + |et| * nrm (wv Q.uB.t) +
      |ep| * nrm (wv Q.uB.p) + |ef| * nrm (wv Q.uB.f)) * R D ≤ R (cdiv (U * D) S) := by
    refine le_trans (mul_le_mul_of_nonneg_right hUR D0) ?_
    rw [R_mul_R]; exact R_cdiv_S _
  have hpos := R_lt_R h
  rw [R_zero] at hpos
  simp only [R_sub, R_add] at hpos
  linarith

/-! ### the cell test -/

lemma nrmOK_sound {w : W} {n : Int} (h : nrmOK w n = true) : nrm (wv w) ≤ n := by
  simp only [nrmOK, Bool.and_eq_true, decide_eq_true_eq] at h
  apply nrm_le_of (by exact_mod_cast h.1)
  rw [en2_wv]; exact_mod_cast (by nlinarith [h.2] : wn2 w ≤ n ^ 2)

theorem qOK_sound {s : Bool} {T Ψ Φ : Iv} {t ψ φ : ℝ} (ht : T.Mem t) (hψ : Ψ.Mem ψ) (hφ : Φ.Mem φ) {rT : I3}
    {Q : QW} (h : qOK s T Ψ Φ rT Q = true) {et ep ef : ℝ} (het : |et| ≤ R rT.t) (hep : |ep| ≤ R rT.p)
    (hef : |ef| ≤ R rT.f) :
    ∀ k, 0 < dot (fnorm t ψ (φ + beta s ψ) k)
      (yv Q (t - R (midr T).1) (ψ - R (midr Ψ).1) (φ - R (midr Φ).1) et ep ef) := by
  obtain ⟨dt, rt0⟩ := midr_sound ht
  obtain ⟨dp, rp0⟩ := midr_sound hψ
  obtain ⟨df, rf0⟩ := midr_sound hφ
  have hN := mem_cellN (mem_frameI s (mem_pt (midr T).1) (mem_pt (midr Ψ).1)) (mem_pt (midr Φ).1)
  rw [frameI_south'] at hN
  have hAt := mem_qAt (mem_pt (midr Ψ).1)
  have hC := mem_qCen (mem_pt (midr T).1) (mem_pt (midr Ψ).1)
  have hAp : (if s then addV ezI (qCen (pt (midr T).1) (pt (midr Ψ).1)) else ezI).Mem
      (LpV s (R (midr T).1) (R (midr Ψ).1)) := by
    cases s
    · simp only [LpV, Bool.false_eq_true, ite_false]; exact mem_ezI
    · simp only [LpV, ite_true]; exact mem_addV mem_ezI hC
  have hR : ∀ k, nrm (fnorm t ψ (φ + beta s ψ) k - fnorm (R (midr T).1) (R (midr Ψ).1)
      (R (midr Φ).1 + beta s (R (midr Ψ).1)) k
      - (ψ - R (midr Ψ).1) • cross (LpV s (R (midr T).1) (R (midr Ψ).1))
          (fnorm (R (midr T).1) (R (midr Ψ).1) (R (midr Φ).1 + beta s (R (midr Ψ).1)) k)
      - (t - R (midr T).1) • cross (Rz (R (midr Ψ).1) ey)
          (fnorm (R (midr T).1) (R (midr Ψ).1) (R (midr Φ).1 + beta s (R (midr Ψ).1)) k)
      - (φ - R (midr Φ).1) • cross (Rz (R (midr Ψ).1) (Ry (R (midr T).1) ez))
          (fnorm (R (midr T).1) (R (midr Ψ).1) (R (midr Φ).1 + beta s (R (midr Ψ).1)) k)) ≤
      R (rhoI s (midr T).1 (qRad T Ψ Φ)) := fun k =>
    (q2_fnorm s t ψ φ _ _ _ k).trans
      (rhoI_sound s (midr T).1 (qRad T Ψ Φ) rp0 rt0 rf0 (abs_nonneg _) dp (abs_nonneg _) dt (abs_nonneg _) df)
  have hD : ∀ k, nrm (fnorm t ψ (φ + beta s ψ) k -
      fnorm (R (midr T).1) (R (midr Ψ).1) (R (midr Φ).1 + beta s (R (midr Ψ).1)) k) ≤ R (ballD s T Ψ Φ) :=
    fun k => (disp s _ _ _ _ _ _ k).trans (ballD_sound s ht hψ hφ)
  simp only [qOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨n0, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, q0⟩, q1⟩, q2⟩ := h
  have w0 := nrmOK_sound n0; have w1 := nrmOK_sound n1; have w2 := nrmOK_sound n2; have w3 := nrmOK_sound n3
  have w4 := nrmOK_sound n4; have w5 := nrmOK_sound n5; have w6 := nrmOK_sound n6
  intro k; fin_cases k
  · exact qNorm_sound hAt hAp hC hN.1 dt dp df het hep hef (hR 0) (hD 0) w0 w1 w2 w3 w4 w5 w6 q0
  · exact qNorm_sound hAt hAp hC hN.2.1 dt dp df het hep hef (hR 1) (hD 1) w0 w1 w2 w3 w4 w5 w6 q1
  · exact qNorm_sound hAt hAp hC hN.2.2 dt dp df het hep hef (hR 2) (hD 2) w0 w1 w2 w3 w4 w5 w6 q2

/-- **pair lemma**: a `q` witness that passes both cell tests gives one common direction `y` seen positively by all
six normals -/
theorem qPair_sound {sA sB : Bool} {TA ΨA ΦA TB ΨB ΦB : Iv} {tA ψA φA tB ψB φB : ℝ}
    (htA : TA.Mem tA) (hψA : ΨA.Mem ψA) (hφA : ΦA.Mem φA) (htB : TB.Mem tB) (hψB : ΨB.Mem ψB) (hφB : ΦB.Mem φB)
    {Q : QW} (hA : qOK sA TA ΨA ΦA (qRad TB ΨB ΦB) Q = true) (hB : qOK sB TB ΨB ΦB (qRad TA ΨA ΦA) Q.swap = true) :
    ∃ y, (∀ k, 0 < dot (fnorm tA ψA (φA + beta sA ψA) k) y) ∧ (∀ k, 0 < dot (fnorm tB ψB (φB + beta sB ψB) k) y) := by
  obtain ⟨dtA, -⟩ := midr_sound htA; obtain ⟨dpA, -⟩ := midr_sound hψA; obtain ⟨dfA, -⟩ := midr_sound hφA
  obtain ⟨dtB, -⟩ := midr_sound htB; obtain ⟨dpB, -⟩ := midr_sound hψB; obtain ⟨dfB, -⟩ := midr_sound hφB
  refine ⟨_, qOK_sound htA hψA hφA hA dtB dpB dfB, ?_⟩
  have := qOK_sound htB hψB hφB hB dtA dpA dfA
  rwa [yv_swap] at this

end
end N5Far
