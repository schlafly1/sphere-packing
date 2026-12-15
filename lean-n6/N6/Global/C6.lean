/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
a5 (C6): every family row is within eps = 2^-36 (per component) of an exact copy of q*(6).
Data (scripts/c6gen.py → N6/Global/C6Data.lean): rational enclosures wBox of w(a, b) = frameD3 aᵀ frameD3 b e_z
and the row table c6Tab (a, refl, m, b_1..b_5). Checks (realfp's 128-bit dyadic evaluator, native_decide):
w_ok (wBox encloses w over the Krawczyk box bsT of starParam) and c6_ok (every row centre minus
S^refl Rz(-2πm/3) w(a, b_k) lies in (-eps, eps) for w in its box, and a, b_1..b_5 is a permutation).
-/
import N6.Global.Glue
import N6.Global.C6Data
import N6.Local.Body
import N6.Center.Kraw128
import N6.Wedge.Local
import RealFPMathlib.I128Dyadic

namespace N6.Global.C6

open Real SphereTriangles Matrix Interval64 Interval64.KF Interval64.Spec RealFP RealFP.Grid RealFP.N6.P6
  N6.LocalW Interval128.Dy

set_option linter.concreteInstances false

/-! ### Expressions -/

def ezE : V3 := [.rat 0, .rat 0, .rat 1]
def trM (M : M3) : M3 := (List.range 3).map fun r => (List.range 3).map fun c => g3 (row M c) r
def wV (a b : Nat) : V3 := mv (trM (RD3.getD a [])) (mv (RD3.getD b []) ezE)
def bs18 : List (ℚ × ℚ) := List.replicate 15 (0, 0) ++ N6.Center.bsT
def wb (a b i : Nat) : ℚ × ℚ :=
  let p := wBoxN.getD ((6 * a + b) * 3 + i) (0, 0)
  ((p.1 : ℚ) / 10 ^ 30, (p.2 : ℚ) / 10 ^ 30)

def wOK : Bool := (List.range 6).all fun a => (List.range 6).all fun b => (List.range 3).all fun i =>
  checkQ (g3 (wV a b) i) (gGe (wb a b i).1) .leaf (boxes bs18) &&
    checkQ (g3 (wV a b) i) (gLe (wb a b i).2) .leaf (boxes bs18)

theorem w_ok : wOK = true := by native_decide

def I3E : M3 := [[.rat 1, .rat 0, .rat 0], [.rat 0, .rat 1, .rat 0], [.rat 0, .rat 0, .rat 1]]
def rotm (m : Nat) : M3 := if m = 0 then I3E else if m = 1 then R240 else R120
def smir (refl : Bool) (v : V3) : V3 := if refl then [g3 v 0, eNeg (g3 v 1), g3 v 2] else v
def wvar : V3 := [.var 0, .var 1, .var 2]
def uC (refl : Bool) (m : Nat) : V3 := smir refl (mv (rotm m) wvar)
def sphE (t p : ℚ) : V3 :=
  [.mul (.sin (.rat t)) (.cos (.rat p)), .mul (.sin (.rat t)) (.sin (.rat p)), .cos (.rat t)]
def rq (X : KI) : ℚ := (bitsToRat? (toI X).lo.toBits).getD 0
def eps : ℚ := 1 / 2 ^ 36

def rowE (row : List KI) (refl : Bool) (m k i : Nat) : IExpr :=
  .sub (g3 (sphE (rq (row.getD (2 * k) ⟨0, 0⟩)) (rq (row.getD (2 * k + 1) ⟨0, 0⟩))) i) (g3 (uC refl m) i)

def rowOK (row : List KI) (tr : List Nat) : Bool :=
  match tr with
  | [a, rf, m, b1, b2, b3, b4, b5] =>
    rf < 2 && m < 3 && [a, b1, b2, b3, b4, b5].all (· < 6) && decide [a, b1, b2, b3, b4, b5].Nodup &&
    (List.range 5).all fun k => (List.range 3).all fun i =>
      let bx := (List.range 3).map fun j => wb a ([b1, b2, b3, b4, b5].getD k 0) j
      checkQ (rowE row (rf == 1) m k i) (gLt eps) .leaf (boxes bx) &&
        checkQ (rowE row (rf == 1) m k i) (gGt (-eps)) .leaf (boxes bx)
  | _ => false

def tabA : Array (List Nat) := (c6Tab.splitOn "\n").toArray.map fun l => l.toList.map fun ch => ch.toNat - 48

def c6OK : Bool := rows.size == 4320 && tabA.size == 4320 &&
  (List.range 4320).all fun r => rowOK (rows.getD r []) (tabA.getD r [])

theorem c6_ok : c6OK = true := by native_decide

/-! ### Soundness: the w enclosures -/

theorem dM_trM (xs : List ℝ) (M : M3) : dM xs (trM M) = (dM xs M)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem dv_ezE (xs : List ℝ) : dv xs ezE = ez := by
  ext i; fin_cases i <;> simp [dv, ezE, g3, ez]

noncomputable def xs18 : List ℝ := List.replicate 15 0 ++ [starParam.1, starParam.2.1, starParam.2.2]

theorem xs18_par : (θx xs18, tx xs18, φx xs18) = starParam := by
  simp [θx, tx, φx, xs18]

theorem xs18_in : InBoxes xs18 bs18 := by
  unfold xs18 bs18 InBoxes
  refine List.rel_append ?_ N6.Center.starParam_bsT
  simp [List.replicate_succ]

/-- w(a, b) = frameD3 aᵀ frameD3 b e_z. -/
noncomputable def wR (a b : Fin 6) : Vec3 := (frameD3 a)ᵀ *ᵥ (frameD3 b *ᵥ ez)

theorem dv_wV (a b : Fin 6) : dv xs18 (wV a b) = wR a b := by
  rw [wV, dv_mv, dM_trM, dv_mv, dv_ezE, dM_RD3 xs18 xs18_par, dM_RD3 xs18 xs18_par, wR]

theorem g3_dv (xs : List ℝ) (v : V3) (i : Fin 3) : (g3 v i).denote xs = dv xs v i := by
  fin_cases i <;> rfl

theorem w_mem (a b : Fin 6) (i : Fin 3) : ((wb a b i).1 : ℝ) ≤ wR a b i ∧ wR a b i ≤ ((wb a b i).2 : ℝ) := by
  have h := w_ok
  simp only [wOK, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h a a.2 b b.2 i i.2
  have e : (g3 (wV a b) i).denote xs18 = wR a b i := by rw [g3_dv, dv_wV]
  exact ⟨e ▸ I128Q.prove_ge _ _ _ _ h1 xs18 xs18_in, e ▸ I128Q.prove_le _ _ _ _ h2 xs18 xs18_in⟩

/-! ### Soundness: the rows -/

theorem dv_wvar (w : Vec3) : dv [w 0, w 1, w 2] wvar = w := by
  ext i; fin_cases i <;> simp [dv, wvar, g3, IExpr.denote]

theorem dM_I3E (xs : List ℝ) : dM xs I3E = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dM, I3E, g3, LocalW.row]

/-- Rz(-2πm/3). -/
noncomputable def rotR (m : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := rotZ (-(2 * π / 3) * m)

/-- S^refl, S = diag(1, -1, 1). -/
noncomputable def mirR (refl : Bool) : Matrix (Fin 3) (Fin 3) ℝ := if refl then mirM else 1

theorem dM_rotm (xs : List ℝ) {m : ℕ} (hm : m < 3) : dM xs (rotm m) = rotR m := by
  interval_cases m
  · simp [rotm, dM_I3E, rotR, rotZ_zero]
  · rw [rotm, if_neg (by decide), if_pos rfl, dM_R240, rotR,
      show 4 * π / 3 = -(2 * π / 3) * ((1 : ℕ) : ℝ) + ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring, rotZ_periodic]
  · rw [rotm, if_neg (by decide), if_neg (by decide), dM_R120, rotR,
      ← rotZ_periodic (-(2 * π / 3) * ((2 : ℕ) : ℝ)) 1]
    congr 1; push_cast; ring

theorem dv_smir (xs : List ℝ) (refl : Bool) (v : V3) : dv xs (smir refl v) = mirR refl *ᵥ dv xs v := by
  cases refl
  · simp [smir, mirR]
  · ext i; fin_cases i <;> simp [smir, mirR, dv, g3, mirM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem dv_uC (w : Vec3) (refl : Bool) {m : ℕ} (hm : m < 3) :
    dv [w 0, w 1, w 2] (uC refl m) = mirR refl *ᵥ (rotR m *ᵥ w) := by
  rw [uC, dv_smir, dv_mv, dM_rotm _ hm, dv_wvar]

theorem dv_sphE (xs : List ℝ) (t p : ℚ) : dv xs (sphE t p) = sph t p := by
  ext i; fin_cases i <;> simp [dv, sphE, g3, sph, IExpr.denote]

theorem rowE_d (xs : List ℝ) (row : List KI) (refl : Bool) (m k : ℕ) (i : Fin 3) :
    (rowE row refl m k i).denote xs =
      sph (rv (row.getD (2 * k) ⟨0, 0⟩)) (rv (row.getD (2 * k + 1) ⟨0, 0⟩)) i - dv xs (uC refl m) i := by
  simp only [rowE, IExpr.denote, g3_dv, dv_sphE]; rfl

theorem rowOK_sound {row : List KI} {tr : List ℕ} (h : rowOK row tr = true) :
    ∃ (a rf m : ℕ) (bs : List ℕ), bs.length = 5 ∧ rf < 2 ∧ m < 3 ∧ (∀ x ∈ a :: bs, x < 6) ∧
      (a :: bs).Nodup ∧ ∀ k < 5, ∀ i : Fin 3, ∀ w : Vec3,
        (∀ j : Fin 3, ((wb a (bs.getD k 0) j).1 : ℝ) ≤ w j ∧ w j ≤ ((wb a (bs.getD k 0) j).2 : ℝ)) →
        |(rowE row (rf == 1) m k i).denote [w 0, w 1, w 2]| < (eps : ℝ) := by
  unfold rowOK at h
  split at h
  · rename_i a rf m b1 b2 b3 b4 b5
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨⟨hrf, hm⟩, hall⟩, hnd⟩, hk⟩ := h
    refine ⟨a, rf, m, [b1, b2, b3, b4, b5], rfl, by simpa using hrf, by simpa using hm,
      fun x hx => by simpa using hall x hx, hnd, fun k hk5 i w hw => ?_⟩
    obtain ⟨c1, c2⟩ := hk k hk5 i i.2
    generalize [b1, b2, b3, b4, b5].getD k 0 = bb at hw c1 c2
    have hb : InBoxes [w 0, w 1, w 2]
        ((List.range 3).map fun j => wb a bb j) := by
      have h0 := hw 0; have h1 := hw 1; have h2 := hw 2
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
      simp [InBoxes, List.range_succ, h0, h1, h2]
    exact abs_lt.2 ⟨by simpa using I128Q.prove_gt _ _ _ _ c2 _ hb, I128Q.prove_lt _ _ _ _ c1 _ hb⟩
  · simp at h

/-! ### C6 per row -/

/-- The copy isometry S^refl Rz(-2πm/3) frameD3 aᵀ: copy (a, refl, m) in the normalized gauge. -/
noncomputable def copyM (a : Fin 6) (refl : Bool) (m : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  mirR refl * rotR m * (frameD3 a)ᵀ

theorem copy_eq (a b : Fin 6) (refl : Bool) (m : ℕ) :
    copyM a refl m *ᵥ (frameD3 b *ᵥ ez) = mirR refl *ᵥ (rotR m *ᵥ wR a b) := by
  simp only [copyM, wR, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **C6**: each family row is within eps (per component) of the centres of an exact copy of q*(6). -/
theorem c6_row {r : ℕ} {row : List KI} (hr : rows[r]? = some row) :
    ∃ (a : Fin 6) (refl : Bool) (m : ℕ) (σ : Equiv.Perm (Fin 6)), m < 3 ∧ σ 0 = a ∧
      ∀ (k : Fin 5) (i : Fin 3), |sph (rv (row.getD (2 * k) ⟨0, 0⟩)) (rv (row.getD (2 * k + 1) ⟨0, 0⟩)) i -
        (copyM a refl m *ᵥ (frameD3 (σ k.succ) *ᵥ ez)) i| < (eps : ℝ) := by
  have h := c6_ok
  simp only [c6OK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hs, -⟩, hall⟩ := h
  obtain ⟨hlt, hrow⟩ := Array.getElem?_eq_some_iff.1 hr
  have h1 := hall r (hs ▸ hlt)
  rw [Array.getD_eq_getD_getElem?, hr, Option.getD_some] at h1
  obtain ⟨a, rf, m, bs, hl, -, hm, h6, hnd, hk⟩ := rowOK_sound h1
  have hlen : (a :: bs).length = 6 := by simp [hl]
  let f : Fin 6 → Fin 6 := fun j => ⟨(a :: bs).getD j 0,
    h6 _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)⟩
  have hinj : Function.Injective f := by
    intro i j hij
    simp only [f, Fin.mk.injEq] at hij
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hij)
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  refine ⟨⟨a, h6 a (by simp)⟩, rf == 1, m, σ, hm, rfl, fun k i => ?_⟩
  have hb : ((σ k.succ : Fin 6) : ℕ) = bs.getD k 0 := by
    simp [σ, f]
  have hw : ∀ j : Fin 3, ((wb a (bs.getD k 0) j).1 : ℝ) ≤ wR ⟨a, h6 a (by simp)⟩ (σ k.succ) j ∧
      wR ⟨a, h6 a (by simp)⟩ (σ k.succ) j ≤ ((wb a (bs.getD k 0) j).2 : ℝ) := fun j => by
    have := w_mem ⟨a, h6 a (by simp)⟩ (σ k.succ) j
    rw [hb] at this; exact this
  have := hk k k.2 i _ hw
  rw [rowE_d, dv_uC _ _ hm] at this
  rw [copy_eq]; exact this

/-! ### The 2.5° bound -/

/-- The 2.5° collar constant of the campaign (= RealFP.N6.NDFull.c25). -/
def c25' : ℚ := (bitsToRat? (0x3feff833f9e64369 : UInt64)).getD 0

def eCos : IExpr := .cos (.mul (.rat (1 / 72)) .pi)

theorem cos25_chk : checkQ eCos (gLe (c25' - 3 * eps)) .leaf (boxes []) = true := by native_decide

theorem cos25_le : cos (deg 2.5) ≤ (c25' : ℝ) - 3 * eps := by
  have h := I128Q.prove_le eCos [] _ .leaf cos25_chk [] (by simp [InBoxes])
  have e : eCos.denote [] = cos (deg 2.5) := by
    simp only [eCos, IExpr.denote, deg]; congr 1; push_cast; ring
  rw [e] at h; exact_mod_cast h

theorem getD_map_rv (row : List KI) (n : ℕ) (hn : n < row.length) :
    (row.map rv).getD n 0 = rv (row.getD n ⟨0, 0⟩) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hn), List.getD_eq_getElem _ _ hn, List.getElem_map]

theorem dot_aux (c ρ u : ℝ) (hc : |c| ≤ 1) : c * ρ - |ρ - u| ≤ c * u := by
  have h1 : c * (ρ - u) ≤ |c| * |ρ - u| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : |c| * |ρ - u| ≤ |ρ - u| := mul_le_of_le_one_left (abs_nonneg _) hc
  nlinarith

theorem isRot_frameD3' (k : Fin 6) : IsRot (frameD3 k) := N6.Wedge.RD3_eq k ▸ N6.Flex.isRot_RD3 k

theorem mirR_ez (refl : Bool) : mirR refl *ᵥ ez = ez := by
  cases refl
  · simp [mirR]
  · ext i; fin_cases i <;> simp [mirR, mirM, ez, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **a5**: given the campaign claim H at the 2.5° collar, every packing at c_t normalizes to a box0 point x
congruent to the packing and an exact copy (a, refl, m, σ) of q*(6) whose k-th centre is within 2.5° of the
packing's centre k, for all six k (k = 0: exactly, both at e_z). -/
theorem a5_near {T : XTab} (hq : T.qs = RealFP.N6.PairTab.qs) (hh : T.hdr = hdr6)
    (H : ∀ xs, KMem (box0Bits6.map fun p => (⟨p.1, p.2⟩ : KI)) xs →
      XHolds (n6Prob { collar := c25' }) [T] xs)
    (P : TrianglePacking 6 N6.Tab.cT) :
    ∃ x, Box0R N6.Tab.cT x ∧ CongruentToVerts P (fun k p => poseM x k *ᵥ triC N6.Tab.cT p) ∧
      ∃ (a : Fin 6) (refl : Bool) (m : ℕ) (σ : Equiv.Perm (Fin 6)), m < 3 ∧ σ 0 = a ∧
        ∀ k : Fin 6, cos (deg 2.5) ≤ dot (centreN x k) (copyM a refl m *ᵥ (frameD3 (σ k) *ᵥ ez)) := by
  obtain ⟨x, hB, hC, r, row, hr, hl, hk⟩ :=
    global_rows (g := { collar := c25' }) (by show (0 : ℚ) < 1 / 2 ^ 1100; positivity) hq hh H P
  obtain ⟨a, refl, m, σ, hm, h0, hrow⟩ := c6_row hr
  refine ⟨x, hB, hC, a, refl, m, σ, hm, h0, fun k => ?_⟩
  have hc := cos25_le
  refine Fin.cases ?_ (fun j => ?_) k
  · have e1 : centreN x 0 = ez := by simp [centreN, poseM]
    have e2 : copyM a refl m *ᵥ (frameD3 (σ 0) *ᵥ ez) = ez := by
      rw [h0, copyM]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, (isRot_frameD3' a).1, Matrix.mul_one]
      rw [← Matrix.mulVec_mulVec, rotR, N6.Tab.rotZ_ez, mirR_ez]
    rw [e1, e2, show dot ez ez = 1 by simp [dot, ez]]
    exact cos_le_one _
  · have h1 : (c25' : ℝ) ≤ _ := hk j
    rw [getD_map_rv _ _ (by omega), getD_map_rv _ _ (by omega)] at h1
    have h2 := hrow j
    set ρ := sph (rv (row.getD (2 * j) ⟨0, 0⟩)) (rv (row.getD (2 * j + 1) ⟨0, 0⟩))
    set u := copyM a refl m *ᵥ (frameD3 (σ j.succ) *ᵥ ez)
    have hcn := centreN_succ x j
    set cc := centreN x j.succ
    have b0 : |cc 0| ≤ 1 := by
      rw [hcn]; simp only [Matrix.cons_val_zero]; rw [abs_mul]
      exact mul_le_one₀ (abs_sin_le_one _) (abs_nonneg _) (abs_cos_le_one _)
    have b1 : |cc 1| ≤ 1 := by
      rw [hcn]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [abs_mul]
      exact mul_le_one₀ (abs_sin_le_one _) (abs_nonneg _) (abs_sin_le_one _)
    have b2 : |cc 2| ≤ 1 := by
      rw [hcn]; simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact abs_cos_le_one _
    have d0 := dot_aux _ (ρ 0) (u 0) b0
    have d1 := dot_aux _ (ρ 1) (u 1) b1
    have d2 := dot_aux _ (ρ 2) (u 2) b2
    have e0 := h2 0; have e1 := h2 1; have e2 := h2 2
    simp only [dot] at h1 ⊢
    linarith

end N6.Global.C6
