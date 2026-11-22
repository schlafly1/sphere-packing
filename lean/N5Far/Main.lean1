/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Far.Tree
import N5Pilot.AC.Root
/-!
# The far search claim from an accepted certificate tree

* `Adm P σ xf`: the hypotheses of `FarSearchClaimRoot`, verbatim; `InCollar xf`: its conclusion.
* `rootBox`: a fixed-point box containing every admissible `xf` (`mem_rootBox`; the endpoints `2r`, `π − r`, `π/2`,
  `π/3`, `π`, `2π` are rounded outward, `2r` and `r` via certified cosines checked by the kernel).
* `inCollar`, `killOK`: the collar test and the spin-free kills (order, pairdist, pin, far1), with soundness lemmas.
* **`farSearchClaimRoot_of_chk`**: if `chk T = true` then `FarSearchClaimRoot`.
* The N = 5 conclusion composes this with `N5Pilot.AC.n5_from_far_root`; the proof that uses it is
  `N5Native.FullR1.n5` (through `N5F64.farSearchClaimRoot_of_chk`).
-/
namespace N5Far
open Real SphereTriangles Iv N5Pilot.AC

/-! ### the claim, unpacked -/

/-- the hypotheses of `FarSearchClaimRoot` -/
def Adm (P : FiveTrianglePacking (-1 / 8)) (σ : Fin 5 → Fin 5) (xf : Fin 8 → ℝ) : Prop :=
  Function.Injective σ ∧
    (∃ k : Fin 3, ∀ p : Fin 3, (P.triangles (σ 0)).v (p + k) = toVec (N5Pilot.Geom.vtx 0 p)) ∧
    (∀ i : Fin 5, vsumT (P.triangles (σ i)) = (3 / 2 : ℝ) • Qmap (Far.centre xf i)) ∧
    Far.Normalized xf ∧ Far.FarDom xf ∧ 0 ≤ xf 1 ∧ xf 1 ≤ π / 3 ∧ xf 0 ≤ π / 2 ∧
    (2 * rIn ≤ xf 0 ∧ 2 * rIn ≤ xf 2 ∧ 2 * rIn ≤ xf 4 ∧ 2 * rIn ≤ xf 6) ∧
    xf 2 ≤ π - rIn ∧ xf 4 ≤ π - rIn

/-- the conclusion of `FarSearchClaimRoot` -/
def InCollar (xf : Fin 8 → ℝ) : Prop := ∀ j : Fin 8, (j : ℕ) < 7 → |xf j - cSym j| ≤ degA 6

theorem claim_of_adm (h : ∀ P σ xf, Adm P σ xf → InCollar xf) : FarSearchClaimRoot :=
  fun P σ xf a b c d e f g h' i j k => h P σ xf ⟨a, b, c, d, e, f, g, h', i, j, k⟩

noncomputable def xsOf (xf : Fin 8 → ℝ) : Nat → ℝ := fun j => if h : j < 8 then xf ⟨j, h⟩ else 0

/-- `n mod 5` as an element of `Fin 5` -/
def fi (n : Nat) : Fin 5 := ⟨n % 5, Nat.mod_lt _ (by norm_num)⟩

noncomputable def triOf (P : FiveTrianglePacking (-1 / 8)) (σ : Fin 5 → Fin 5) : Nat → SphericalTriangle :=
  fun n => P.triangles (σ (fi n))

/-! ### centres -/


lemma mem_cenI {T Ψ : Iv} {t ψ : ℝ} (ht : T.Mem t) (hψ : Ψ.Mem ψ) : (cenI T Ψ).Mem (Far.cen t ψ) := by
  have a := mem_sincosM ht; have b := mem_sincosM hψ
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Far.cen, cenI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  · exact mem_mul a.1 b.2
  · exact mem_mul a.1 b.1
  · exact a.2


lemma centre_eq (xf : Fin 8 → ℝ) (n : Nat) (h1 : 1 ≤ n) (h4 : n ≤ 4) :
    Far.centre xf (fi n) = Far.cen (xsOf xf (2 * n - 2)) (xsOf xf (2 * n - 1)) := by
  interval_cases n <;> rfl

lemma mem_centreI {box : Box} {xf : Fin 8 → ℝ} (hb : BoxMem box (xsOf xf)) {n : Nat} (hn : n ≤ 4) :
    (centreI box n).Mem (Far.centre xf (fi n)) := by
  have h0 : (pt 0).Mem 0 := (mem_pt 0).of_eq R_zero
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp only [centreI, ite_true]
    exact ⟨h0.of_eq rfl, h0.of_eq rfl, mem_one.of_eq rfl⟩
  · simp only [centreI, Nat.pos_iff_ne_zero.1 hpos, ite_false]
    rw [centre_eq xf n hpos hn]
    exact mem_cenI (hb _ (by omega)) (hb _ (by omega))

/-! ### the box-level tests -/



lemma colJ_sound {box : Box} {j : Nat} {q : Int} (hq : 6 ≤ q) (h : colJ box j q = true) {x : ℝ}
    (hx : (getB box j).Mem x) : |x - degA q| ≤ degA 6 := by
  simp only [colJ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have p := mem_piIv
  have r1 := R_le_R h1; have r2 := R_le_R h2
  have e : ∀ (a b : Int), R (a * b) = (a : ℝ) * R b := fun a b => by unfold R; push_cast; ring
  rw [e, e] at r1 r2
  have q6 : (0 : ℝ) ≤ (q : ℝ) - 6 := sub_nonneg.2 (by exact_mod_cast hq)
  have hx1 := hx.1; have hx2 := hx.2
  have a1 : ((q : ℝ) - 6) * π ≤ ((q - 6 : Int) : ℝ) * R piIv.hi := by
    push_cast; exact mul_le_mul_of_nonneg_left p.2 q6
  have a2 : ((q + 6 : Int) : ℝ) * R piIv.lo ≤ ((q : ℝ) + 6) * π := by
    push_cast; exact mul_le_mul_of_nonneg_left p.1 (by linarith)
  push_cast at r1 r2 a1 a2
  unfold degA; rw [abs_le]; constructor <;> linarith


lemma xsOf_eq (xf : Fin 8 → ℝ) (j : Fin 8) : xsOf xf j = xf j := by simp [xsOf]

lemma natCast_fin5_ne {a b : Nat} (ha : a ≤ 4) (hb : b ≤ 4) (h : a ≠ b) : fi a ≠ fi b := by
  intro e; apply h
  have := congrArg Fin.val e
  simp only [fi] at this
  omega

lemma killOK_sound {P : FiveTrianglePacking (-1 / 8)} {σ : Fin 5 → Fin 5} {xf : Fin 8 → ℝ} (hA : Adm P σ xf)
    {box : Box} (hb : BoxMem box (xsOf xf)) {r a b : Nat} (h : killOK box r a b = true) : False := by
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
    · have := R_lt_R h; linarith [m0.1, m2.2]
    · have := R_lt_R h; linarith [m0.1, m4.2]
    · have := R_lt_R h; linarith [m2.1, m6.2]
    · have := R_lt_R h; linarith [m4.1, m6.2]
    · have := R_lt_R h; linarith [m3.1, m5.2]
  | 2, h =>
    simp only [killOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hab, hb4⟩, hlt⟩ := h
    have d := mem_dotI (mem_centreI hb (n := a) (by omega)) (mem_centreI hb (n := b) hb4)
    have sep := centre_sep P σ xf hσ hcs (natCast_fin5_ne (a := a) (b := b) (by omega) hb4 (by omega))
    have := R_lt_R hlt
    rw [R_S, show R (7 * _) = 7 * R _ by unfold R; push_cast; ring] at this
    linarith [d.1]
  | 3, h =>
    simp only [killOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hab, hb4⟩, hlt⟩ := h
    have d := mem_dotI (mem_centreI hb (n := a) (by omega)) (mem_centreI hb (n := b) hb4)
    have pin : xf 0 ≤ Real.arccos (dot (Far.centre xf (fi a)) (Far.centre xf (fi b))) :=
      hN.pin _ _ (natCast_fin5_ne (a := a) (b := b) (by omega) hb4 (by omega))
    have m0 : (getB box 0).Mem (xf 0) := hb 0 (by norm_num)
    have c0 := (mem_sincosM m0).2
    set dd := dot (Far.centre xf (fi a)) (Far.centre xf (fi b))
    obtain ⟨dm1, dp1⟩ := Far.dot_mem (u _) (u _)
    have hc : cos (Real.arccos dd) ≤ cos (xf 0) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hD.1.1 (Real.arccos_le_pi _) pin
    rw [Real.cos_arccos dm1 dp1] at hc
    have := R_lt_R hlt
    linarith [d.1, c0.2]
  | 4, h =>
    simp only [killOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hb2, hb4⟩, hlt⟩ := h
    have d := mem_dotI (mem_centreI hb (n := 1) (by norm_num)) (mem_centreI hb (n := b) hb4)
    have far := hN.far1 (fi b)
    have m6 : (getB box 6).Mem (xf 6) := hb 6 (by norm_num)
    have c6 := (mem_sincosM m6).2
    set dd := dot (Far.centre xf (fi 1)) (Far.centre xf (fi b))
    obtain ⟨dm1, dp1⟩ := Far.dot_mem (u _) (u _)
    have far' : Real.arccos dd ≤ xf 6 := far
    have hc : cos (xf 6) ≤ cos (Real.arccos dd) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hD.2.2.2.1.2 far'
    rw [Real.cos_arccos dm1 dp1] at hc
    have := R_lt_R hlt
    linarith [d.2, c6.1]
  | 0, h => simp [killOK] at h
  | n + 5, h => simp [killOK] at h

/-! ### the root box -/



set_option maxRecDepth 100000 in
theorem L2r_cos : S ≤ 7 * (sincosPt L2r).2.lo := by decide +kernel
set_option maxRecDepth 100000 in
theorem Lr_cos : 0 ≤ (sincosPt Lr).2.lo ∧ 4 * S * S ≤ 7 * ((sincosPt Lr).2.lo * (sincosPt Lr).2.lo) := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem root_consts : 0 ≤ L2r ∧ L2r ≤ piIv.lo ∧ 0 ≤ Lr ∧ Lr ≤ piIv.lo ∧ piIv.hi ≤ 2 * (piIv.hi / 2 + 1) ∧
    piIv.hi ≤ 3 * (piIv.hi / 3 + 1) := by decide +kernel

lemma arccos_ge {a c : ℝ} (h0 : 0 ≤ a) (hπ : a ≤ π) (h : c ≤ cos a) : a ≤ Real.arccos c := by
  calc a = Real.arccos (cos a) := (Real.arccos_cos h0 hπ).symm
    _ ≤ Real.arccos c := Real.arccos_le_arccos h

lemma L2r_le : R L2r ≤ 2 * rIn := by
  obtain ⟨a, b, -, -, -, -⟩ := root_consts
  have p := mem_piIv
  have c := (mem_sincosPt L2r).2
  have k := R_le_R L2r_cos
  rw [R_S, show R (7 * _) = 7 * R _ by unfold R; push_cast; ring] at k
  rw [two_rIn]
  refine arccos_ge ?_ ((R_le_R b).trans p.1) (by linarith [c.1])
  rw [← R_zero]; exact R_le_R a

lemma le_R_of_sq (z : Int) (k0 : 0 ≤ z) (k1 : 4 * S * S ≤ 7 * (z * z)) : 2 / Real.sqrt 7 ≤ R z := by
  have k0' : 0 ≤ R z := by rw [← R_zero]; exact R_le_R k0
  have k1' : 4 / 7 ≤ R z ^ 2 := by
    have hS := S_pos
    have k : (4 : ℝ) * S * S ≤ 7 * ((z : ℝ) * z) := by exact_mod_cast k1
    unfold R; rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
  by_contra hcon; push Not at hcon
  have : R z ^ 2 < (2 / Real.sqrt 7) ^ 2 := pow_lt_pow_left₀ hcon k0' (by norm_num)
  rw [k7_sq] at this; linarith

lemma Lr_le : R Lr ≤ rIn := by
  obtain ⟨-, -, a, b, -, -⟩ := root_consts
  have p := mem_piIv
  have c := (mem_sincosPt Lr).2
  obtain ⟨k0, k1⟩ := Lr_cos
  have hk := le_R_of_sq _ k0 k1
  unfold rIn
  exact arccos_ge (by rw [← R_zero]; exact R_le_R a) ((R_le_R b).trans p.1) (hk.trans c.1)

lemma mem_rootBox {P : FiveTrianglePacking (-1 / 8)} {σ : Fin 5 → Fin 5} {xf : Fin 8 → ℝ} (hA : Adm P σ xf) :
    BoxMem rootBox (xsOf xf) := by
  obtain ⟨-, -, -, -, hD, p0, p1, t1, ⟨l0, l2, l4, l6⟩, t2, t4⟩ := hA
  obtain ⟨-, -, -, -, b2, b3⟩ := root_consts
  obtain ⟨⟨d0, d0'⟩, ⟨d2, d2'⟩, ⟨d4, d4'⟩, ⟨d6, d6'⟩, ⟨d3, d3'⟩, ⟨d5, d5'⟩, ⟨d7, d7'⟩⟩ := hD
  have p := mem_piIv
  have a := L2r_le; have r := Lr_le
  have e2 : ∀ (k : Int) (x : Int), R (k * x) = (k : ℝ) * R x := fun k x => by unfold R; push_cast; ring
  have b2' := R_le_R b2; have b3' := R_le_R b3
  rw [e2] at b2' b3'; push_cast at b2' b3'
  have hi23 : π - rIn ≤ R (piIv.hi - Lr) := by rw [R_sub]; linarith [p.2]
  have hpi2 : 2 * π ≤ R (2 * piIv.hi) := by rw [e2]; push_cast; linarith [p.2]
  have z : R 0 = 0 := R_zero
  have h1hi : π / 2 ≤ R (piIv.hi / 2 + 1) := by linarith [p.2]
  have p1hi : π / 3 ≤ R (piIv.hi / 3 + 1) := by linarith [p.2]
  intro j hj
  interval_cases j
  · show (⟨L2r, piIv.hi / 2 + 1⟩ : Iv).Mem (xf 0); exact ⟨a.trans l0, t1.trans h1hi⟩
  · show (⟨0, piIv.hi / 3 + 1⟩ : Iv).Mem (xf 1); exact ⟨z ▸ p0, p1.trans p1hi⟩
  · show (⟨L2r, piIv.hi - Lr⟩ : Iv).Mem (xf 2); exact ⟨a.trans l2, t2.trans hi23⟩
  · show (⟨0, 2 * piIv.hi⟩ : Iv).Mem (xf 3); exact ⟨z ▸ d3, by linarith⟩
  · show (⟨L2r, piIv.hi - Lr⟩ : Iv).Mem (xf 4); exact ⟨a.trans l4, t4.trans hi23⟩
  · show (⟨0, 2 * piIv.hi⟩ : Iv).Mem (xf 5); exact ⟨z ▸ d5, by linarith⟩
  · show (⟨L2r, piIv.hi⟩ : Iv).Mem (xf 6); exact ⟨a.trans l6, d6'.trans p.2⟩
  · show (⟨0, 2 * piIv.hi⟩ : Iv).Mem (xf 7); exact ⟨z ▸ d7, by linarith⟩

/-! ### assembling the hypotheses of `chk_sound` -/

lemma geo_of_adm {P : FiveTrianglePacking (-1 / 8)} {σ : Fin 5 → Fin 5} {xf : Fin 8 → ℝ} (hA : Adm P σ xf) :
    Geo (triOf P σ) where
  t0 := gauge_covered _ hA.2.1
  disj := fun a b ha hb hab => P.pairwise_disjoint _ _ (fun e => natCast_fin5_ne ha hb hab (hA.1 e))

lemma spin_of_adm {P : FiveTrianglePacking (-1 / 8)} {σ : Fin 5 → Fin 5} {xf : Fin 8 → ℝ} (hA : Adm P σ xf)
    (s : Bool) : ∃ φs, SpinOK s (triOf P σ) (xsOf xf) φs ∧ ∀ i, 1 ≤ i → i ≤ 4 → 0 ≤ φs i ∧ φs i ≤ 2 * π / 3 := by
  have ex : ∀ i : Nat, ∃ φ : ℝ, 1 ≤ i → i ≤ 4 → 0 ≤ φ ∧ φ ≤ 2 * π / 3 ∧
      Covered (triOf P σ i) (xsOf xf (2 * i - 2)) (xsOf xf (2 * i - 1))
        (φ + beta (s && i == 4) (xsOf xf (2 * i - 1))) := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ 4
    · have hc := hA.2.2.1 (fi i)
      rw [centre_eq xf i hi.1 hi.2] at hc
      obtain ⟨φ, h0, h1, hcov⟩ := tri_param _ (P.equilateral _) _ _ (beta (s && i == 4) (xsOf xf (2 * i - 1))) hc
      exact ⟨φ, fun _ _ => ⟨h0, h1, hcov⟩⟩
    · exact ⟨0, fun a b => (hi ⟨a, b⟩).elim⟩
  choose φs hφs using ex
  exact ⟨φs, fun i a b => (hφs i a b).2.2, fun i a b => ⟨(hφs i a b).1, (hφs i a b).2.1⟩⟩

lemma collar_of_box {xf : Fin 8 → ℝ} {box : Box} (hb : BoxMem box (xsOf xf)) (h : inCollar box = true) :
    InCollar xf := by
  simp only [inCollar, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := h
  intro j hj
  fin_cases j
  · exact colJ_sound (by norm_num) c0 (hb 0 (by norm_num))
  · exact colJ_sound (by norm_num) c1 (hb 1 (by norm_num))
  · exact colJ_sound (by norm_num) c2 (hb 2 (by norm_num))
  · exact colJ_sound (by norm_num) c3 (hb 3 (by norm_num))
  · exact colJ_sound (by norm_num) c4 (hb 4 (by norm_num))
  · exact colJ_sound (by norm_num) c5 (hb 5 (by norm_num))
  · exact colJ_sound (by norm_num) c6 (hb 6 (by norm_num))
  · simp at hj


/-- **Theorem (2) + (3) composed**: an accepted tree proves the far search's claim. -/
theorem farSearchClaimRoot_of_chk (T : Tree) (h : chk T = true) : FarSearchClaimRoot := by
  refine claim_of_adm fun P σ xf hA => ?_
  obtain ⟨φs, hs, hr⟩ := spin_of_adm hA false
  exact chk_sound (geo_of_adm hA) (spin_of_adm hA) (fun box hb hc => collar_of_box hb hc)
    (fun box r a b hb hk => killOK_sound hA hb hk) T false rootBox dom0s φs h (mem_rootBox hA) hs (domOK_dom0s hr)

/- The N = 5 conclusion from the far-search claim is `N5Pilot.AC.n5_from_far_root` (the local chain, about
800 modules of generated certificates, library `N5Pilot`); `N5Native/Final.lean` applies it. -/

end N5Far

