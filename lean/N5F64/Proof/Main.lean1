/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5F64.Proof.Tree
import N5Far.Main
/-!
# The far search claim from an accepted 64-bit certificate tree (port of `N5Far.Main`)

* `rootBox = N5Far.rootBox.map ofIv80`: its membership is `N5Far.mem_rootBox` pushed through `mem_ofIv80`.
* `inCollar` (`colJ`, in `Int` on the stored ends) and `killOK` (order, pairdist, pin, far1): soundness. A test
  that compares an infinite end can never pass (`lt_of_hi_lt_lo`, `lo_lt_of_mem` take care of `±∞`).
* **`farSearchClaimRoot_of_chk`**: `N5F64.chk T = true → FarSearchClaimRoot`.
The claim, `Adm`, `InCollar`, `xsOf`, `triOf`, `geo_of_adm`, `spin_of_adm` are the production ones.
-/
set_option autoImplicit false

namespace N5F64
open Real SphereTriangles Iv N5Pilot.AC

/-! ### centres -/

lemma mem_cenI {T Ψ : Iv} {t ψ : ℝ} (ht : T.Mem t) (hψ : Ψ.Mem ψ) : (cenI T Ψ).Mem (Far.cen t ψ) := by
  have a := mem_sincosM ht; have b := mem_sincosM hψ
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Far.cen, cenI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  · exact mem_mul a.1 b.2
  · exact mem_mul a.1 b.1
  · exact a.2

lemma mem_centreI {box : Box} {xf : Fin 8 → ℝ} (hb : BoxMem box (N5Far.xsOf xf)) {n : Nat} (hn : n ≤ 4) :
    (centreI box n).Mem (Far.centre xf (N5Far.fi n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp only [centreI, ite_true]
    exact ⟨mem_zero'.of_eq rfl, mem_zero'.of_eq rfl, mem_one.of_eq rfl⟩
  · simp only [centreI, Nat.pos_iff_ne_zero.1 hpos, ite_false]
    rw [N5Far.centre_eq xf n hpos hn]
    exact mem_cenI (hb _ (by omega)) (hb _ (by omega))

/-! ### the box-level tests -/

lemma toInt_eq_R (a : Int64) : (a.toInt : ℝ) = R a * 2 ^ 56 := by unfold R; field_simp

lemma pi_consts : 0 < piIv.lo.toInt ∧ piIv.lo.toInt ≤ piIv.hi.toInt ∧ piIv.hi.toInt < 2 ^ 58 := by decide

lemma pi_bounds : R piIv.lo ≤ π ∧ π ≤ R piIv.hi := by
  obtain ⟨-, -, l, h⟩ := mem_piIv
  have := pi_consts
  exact ⟨l.resolve_left (by omega), h.resolve_left (by omega)⟩

lemma colJ_sound {box : Box} {j : Nat} {q : Int} (hq : 6 ≤ q) (hq' : q ≤ 270) (h : colJ box j q = true) {x : ℝ}
    (hx : (getB box j).Mem x) : |x - degA q| ≤ degA 6 := by
  simp only [colJ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨-, -, lx, hx'⟩ := hx
  obtain ⟨p0, p01, p1⟩ := pi_consts
  obtain ⟨pl, ph⟩ := pi_bounds
  -- both ends are finite
  have lo0 : 0 ≤ (getB box j).lo.toInt := by
    have : 0 ≤ (q - 6) * piIv.hi.toInt := mul_nonneg (by omega) (by omega)
    omega
  have hi1 : (getB box j).hi.toInt < Bz := by
    have : (q + 6) * piIv.lo.toInt ≤ 276 * 2 ^ 58 :=
      Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  have rl := lx.resolve_left (by omega)
  have rh := hx'.resolve_left (by omega)
  have r1 : ((q : ℝ) - 6) * R piIv.hi ≤ 180 * R (getB box j).lo := by
    have := (Int.cast_le (R := ℝ)).2 h1
    push_cast at this; rw [toInt_eq_R, toInt_eq_R] at this; nlinarith
  have r2 : 180 * R (getB box j).hi ≤ ((q : ℝ) + 6) * R piIv.lo := by
    have := (Int.cast_le (R := ℝ)).2 h2
    push_cast at this; rw [toInt_eq_R, toInt_eq_R] at this; nlinarith
  have q6 : (0 : ℝ) ≤ (q : ℝ) - 6 := sub_nonneg.2 (by exact_mod_cast hq)
  have a1 : ((q : ℝ) - 6) * π ≤ ((q : ℝ) - 6) * R piIv.hi := mul_le_mul_of_nonneg_left ph q6
  have a2 : ((q : ℝ) + 6) * R piIv.lo ≤ ((q : ℝ) + 6) * π := mul_le_mul_of_nonneg_left pl (by linarith)
  unfold degA; rw [abs_le]; constructor <;> push_cast <;> linarith

lemma S7_toInt : (S / 7).toInt = 10293942005418276 := by decide

lemma killOK_sound {P : FiveTrianglePacking (-1 / 8)} {σ : Fin 5 → Fin 5} {xf : Fin 8 → ℝ}
    (hA : N5Far.Adm P σ xf) {box : Box} (hb : BoxMem box (N5Far.xsOf xf)) {r a b : Nat}
    (h : killOK box r a b = true) : False := by
  obtain ⟨hσ, -, hcs, hN, hD, -⟩ := hA
  have u := Far.centre_unit xf
  match r, h with
  | 1, h =>
    simp only [killOK, Bool.or_eq_true, decide_eq_true_eq] at h
    have m0 : (getB box 0).Mem (xf 0) := hb 0 (by norm_num)
    have m2 : (getB box 2).Mem (xf 2) := hb 2 (by norm_num)
    have m4 : (getB box 4).Mem (xf 4) := hb 4 (by norm_num)
    have m6 : (getB box 6).Mem (xf 6) := hb 6 (by norm_num)
    have m3 : (getB box 3).Mem (xf 3) := hb 3 (by norm_num)
    have m5 : (getB box 5).Mem (xf 5) := hb 5 (by norm_num)
    have t12 := hN.t12; have t13 := hN.t13; have t24 := hN.t24; have t34 := hN.t34; have p23 := hN.psi23
    rcases h with (((h | h) | h) | h) | h
    · have := lt_of_hi_lt_lo m2 m0 h; linarith
    · have := lt_of_hi_lt_lo m4 m0 h; linarith
    · have := lt_of_hi_lt_lo m6 m2 h; linarith
    · have := lt_of_hi_lt_lo m6 m4 h; linarith
    · have := lt_of_hi_lt_lo m5 m3 h; linarith
  | 2, h =>
    simp only [killOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hab, hb4⟩, hlt⟩ := h
    have d := mem_dotI (mem_centreI hb (n := a) (by omega)) (mem_centreI hb (n := b) hb4)
    have sep := centre_sep P σ xf hσ hcs (N5Far.natCast_fin5_ne (a := a) (b := b) (by omega) hb4 (by omega))
    rw [lt_iff, S7_toInt] at hlt
    have hR : 1 / 7 < R (dotI (centreI box a) (centreI box b)).lo := by
      unfold R; rw [lt_div_iff₀ (by positivity)]
      have : ((2 : ℝ) ^ 56) < 7 * ((dotI (centreI box a) (centreI box b)).lo.toInt : ℝ) := by
        exact_mod_cast (show (2 : Int) ^ 56 < 7 * (dotI (centreI box a) (centreI box b)).lo.toInt by omega)
      linarith
    have := d.2.2.1.resolve_left (by omega)
    linarith
  | 3, h =>
    simp only [killOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hab, hb4⟩, hlt⟩ := h
    have d := mem_dotI (mem_centreI hb (n := a) (by omega)) (mem_centreI hb (n := b) hb4)
    have pin : xf 0 ≤ Real.arccos (dot (Far.centre xf (N5Far.fi a)) (Far.centre xf (N5Far.fi b))) :=
      hN.pin _ _ (N5Far.natCast_fin5_ne (a := a) (b := b) (by omega) hb4 (by omega))
    have m0 : (getB box 0).Mem (xf 0) := hb 0 (by norm_num)
    have c0 := (mem_sincosM m0).2
    set dd := dot (Far.centre xf (N5Far.fi a)) (Far.centre xf (N5Far.fi b))
    obtain ⟨dm1, dp1⟩ := Far.dot_mem (u _) (u _)
    have hc : cos (Real.arccos dd) ≤ cos (xf 0) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hD.1.1 (Real.arccos_le_pi _) pin
    rw [Real.cos_arccos dm1 dp1] at hc
    have := lt_of_hi_lt_lo c0 d hlt
    linarith
  | 4, h =>
    simp only [killOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hb2, hb4⟩, hlt⟩ := h
    have d := mem_dotI (mem_centreI hb (n := 1) (by norm_num)) (mem_centreI hb (n := b) hb4)
    have far := hN.far1 (N5Far.fi b)
    have m6 : (getB box 6).Mem (xf 6) := hb 6 (by norm_num)
    have c6 := (mem_sincosM m6).2
    set dd := dot (Far.centre xf (N5Far.fi 1)) (Far.centre xf (N5Far.fi b))
    obtain ⟨dm1, dp1⟩ := Far.dot_mem (u _) (u _)
    have far' : Real.arccos dd ≤ xf 6 := far
    have hc : cos (xf 6) ≤ cos (Real.arccos dd) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hD.2.2.2.1.2 far'
    rw [Real.cos_arccos dm1 dp1] at hc
    have := lt_of_hi_lt_lo d c6 hlt
    linarith
  | 0, h => simp [killOK] at h
  | n + 5, h => simp [killOK] at h

/-! ### the root box -/

lemma getB_rootBox (j : Nat) (hj : j < 8) : getB rootBox j = ofIv80 (N5Far.getB N5Far.rootBox j) := by
  interval_cases j <;> rfl

set_option maxRecDepth 100000 in
lemma rootBox_small (j : Nat) (hj : j < 8) :
    (-2 ^ 85 ≤ (N5Far.getB N5Far.rootBox j).lo ∧ (N5Far.getB N5Far.rootBox j).lo ≤ 2 ^ 85) ∧
    (-2 ^ 85 ≤ (N5Far.getB N5Far.rootBox j).hi ∧ (N5Far.getB N5Far.rootBox j).hi ≤ 2 ^ 85) := by
  interval_cases j <;> decide

lemma mem_rootBox {P : FiveTrianglePacking (-1 / 8)} {σ : Fin 5 → Fin 5} {xf : Fin 8 → ℝ}
    (hA : N5Far.Adm P σ xf) : BoxMem rootBox (N5Far.xsOf xf) := by
  intro j hj
  rw [getB_rootBox j hj]
  obtain ⟨hl, hh⟩ := rootBox_small j hj
  exact mem_ofIv80 (N5Far.mem_rootBox hA j hj) hl hh

lemma collar_of_box {xf : Fin 8 → ℝ} {box : Box} (hb : BoxMem box (N5Far.xsOf xf)) (h : inCollar box = true) :
    N5Far.InCollar xf := by
  simp only [inCollar, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := h
  intro j hj
  fin_cases j
  · exact colJ_sound (by norm_num) (by norm_num) c0 (hb 0 (by norm_num))
  · exact colJ_sound (by norm_num) (by norm_num) c1 (hb 1 (by norm_num))
  · exact colJ_sound (by norm_num) (by norm_num) c2 (hb 2 (by norm_num))
  · exact colJ_sound (by norm_num) (by norm_num) c3 (hb 3 (by norm_num))
  · exact colJ_sound (by norm_num) (by norm_num) c4 (hb 4 (by norm_num))
  · exact colJ_sound (by norm_num) (by norm_num) c5 (hb 5 (by norm_num))
  · exact colJ_sound (by norm_num) (by norm_num) c6 (hb 6 (by norm_num))
  · simp at hj

/-- **Main theorem (64-bit checker)**: an accepted tree proves the far search's claim. -/
theorem farSearchClaimRoot_of_chk (T : Tree) (h : chk T = true) : FarSearchClaimRoot := by
  refine N5Far.claim_of_adm fun P σ xf hA => ?_
  obtain ⟨φs, hs, hr⟩ := N5Far.spin_of_adm hA false
  exact chk_sound (N5Far.geo_of_adm hA) (N5Far.spin_of_adm hA) (fun box hb hc => collar_of_box hb hc)
    (fun box r a b hb hk => killOK_sound hA hb hk) T false rootBox dom0s φs h (mem_rootBox hA) hs
    (domOK_dom0s hr)

end N5F64
