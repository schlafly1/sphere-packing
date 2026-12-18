/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.GlobalAtoms
import FourSqExact.Rodrigues
import FourSqExact.LocalModel

/-! # Four squares, exact optimality: pair-table geometry and ZYZ decomposition

Geometric reduction of the pair-table certificate (`n4global_check.c`, modes `table` and atom `t p`):

* **Table cell soundness (`tableSound_of_witness`, `tableSound_of_cell_trees`):** `bptS k s` is the boundary point
  `(1 − s) v_k + s v_{k+1}` of the canonical square at radius `R_d` (`s ∈ [0, 1]`; C `wit()` tests `s = s8 / 8`).
  Every `bptS k s` lies in the closed cone of its square (`bptS_closed`), so a strictly positive `insideAt` value
  in the other square's frame forces an interior overlap (`tableWitness_overlap`).  Recursive 3D box splitting
  (`TabBoxTree`, matching C `recert()`) reduces `TableSound T` to leaf witness checks.
* **ZYZ decomposition and `mod π/2` symmetry (`zyz_decomp`, `tabHolds_of_zyz`):** for any `G = F_iᵀ F_j ∈ SO(3)`
  with `G₂₂ = cos w` (`w ∈ (0, π)`) and angles `be, bp` matching C `atan2(G₁₂, G₀₂)`, `atan2(G₂₁, G₂₀)`,
  `mRz (−be) · G = mRy w · mRz (−bp + π)`.  Shifting `−be` and `−bp` by integer multiples of `π/2` into certified
  table cells `(ii, jj)` with `w ≤ T.TL ii jj` yields `TabHolds T x i j`. -/

namespace FourSqExact

open Real SphereTriangles SquaresN3 FourSquares Matrix

/-! ### Boundary-point witness soundness for `TableSound` -/

/-- Boundary point `(1 − s) v_k + s v_{k+1}` on edge `k` of the canonical square at radius `R_d`. -/
noncomputable def bptS (k : Fin 4) (s : ℝ) : Vec3 :=
  ![sin Rd * ((1 - s) * qcos k + s * qcos (k + 1)),
    sin Rd * ((1 - s) * qsin k + s * qsin (k + 1)),
    cos Rd]

lemma bptS_eq_convex (k : Fin 4) (s : ℝ) :
    bptS k s = fun j => (1 - s) * bpt k false j + s * bpt (k + 1) false j := by
  funext j; fin_cases j <;> simp [bptS, bpt] <;> ring

lemma bptS_closed (F : Rot) (k : Fin 4) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (m : Fin 4) :
    0 ≤ dot ((frameSquare F).normal (sOf Rd) (tOf Rd) m) (F.app (bptS k s)) := by
  have h1 := bpt_closed F k false m
  have h2 := bpt_closed F (k + 1) false m
  have hlin : F.app (bptS k s) = fun j => (1 - s) * F.app (bpt k false) j + s * F.app (bpt (k + 1) false) j := by
    rw [bptS_eq_convex]; exact map_lin2 F.dot_app (1 - s) s _ _
  have hd : dot ((frameSquare F).normal (sOf Rd) (tOf Rd) m) (F.app (bptS k s)) =
      (1 - s) * dot ((frameSquare F).normal (sOf Rd) (tOf Rd) m) (F.app (bpt k false)) +
      s * dot ((frameSquare F).normal (sOf Rd) (tOf Rd) m) (F.app (bpt (k + 1) false)) := by
    rw [hlin]; unfold dot; ring
  rw [hd]
  have := mul_nonneg (sub_nonneg.2 hs1) h1
  have := mul_nonneg hs0 h2
  linarith

/-- Pointwise overlap witness of `n4global_check.c` (`wit()`): a boundary point `bptS k s` of square `A = Rz(a)`
    (`d = false`) or `B = Ry(w) Rz(b)` (`d = true`) has `insideAt > 0` in the other square's frame. -/
def TableWitness (a b w : ℝ) : Prop :=
  ∃ (d : Bool) (k : Fin 4) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
    if d then 0 < insideAt (rotZ a) (((rotY w).comp (rotZ b)).app (bptS k s))
    else 0 < insideAt ((rotY w).comp (rotZ b)) ((rotZ a).app (bptS k s))

lemma tableWitness_overlap {a b w : ℝ} (hw : TableWitness a b w) :
    ∃ y, y ∈ (frameSquare (rotZ a)).interior (sOf Rd) (tOf Rd) ∧
      y ∈ (frameSquare ((rotY w).comp (rotZ b))).interior (sOf Rd) (tOf Rd) := by
  obtain ⟨d, k, s, hs0, hs1, h⟩ := hw
  have hs := sOf_pos Rd_pos Rd_lt_half_pi
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact overlap_of_boundary hs (bptS_closed (rotZ a) k hs0 hs1)
      (mem_interior_of_inside h)
  · simp only [↓reduceIte] at h
    obtain ⟨y, hy1, hy2⟩ := overlap_of_boundary hs (bptS_closed ((rotY w).comp (rotZ b)) k hs0 hs1)
      (mem_interior_of_inside h)
    exact ⟨y, hy2, hy1⟩

/-- **Table cell soundness (pointwise witness form).** -/
theorem tableSound_of_witness {T : TabData}
    (h : ∀ i j, i < T.TN → j < T.TN → ∀ a b w,
      (T.cell i).1 ≤ a → a ≤ (T.cell i).2 → (T.cell j).1 ≤ b → b ≤ (T.cell j).2 →
      2 * rOf Rd ≤ w → w ≤ T.TL i j → TableWitness a b w) :
    TableSound T :=
  fun i j hi hj a b w ha1 ha2 hb1 hb2 hw1 hw2 =>
    tableWitness_overlap (h i j hi hj a b w ha1 ha2 hb1 hb2 hw1 hw2)

/-- 3D box `[alo, ahi] × [blo, bhi] × [wlo, whi]` for recursive table cell certification (C `recert()`). -/
structure TabBox where
  alo : ℝ
  ahi : ℝ
  blo : ℝ
  bhi : ℝ
  wlo : ℝ
  whi : ℝ

def TabBox.Mem (B : TabBox) (a b w : ℝ) : Prop :=
  B.alo ≤ a ∧ a ≤ B.ahi ∧ B.blo ≤ b ∧ b ≤ B.bhi ∧ B.wlo ≤ w ∧ w ≤ B.whi

/-- Recursive split tree matching `recert()` in `n4global_check.c`. -/
inductive TabBoxTree
  | leaf (d : Bool) (k : Fin 4) (s : ℝ)
  | splitA (m : ℝ) (l r : TabBoxTree)
  | splitB (m : ℝ) (l r : TabBoxTree)
  | splitW (m : ℝ) (l r : TabBoxTree)

def TabBoxTree.Valid : TabBoxTree → TabBox → Prop
  | .leaf d k s, B => 0 ≤ s ∧ s ≤ 1 ∧ ∀ a b w, B.Mem a b w →
      if d then 0 < insideAt (rotZ a) (((rotY w).comp (rotZ b)).app (bptS k s))
      else 0 < insideAt ((rotY w).comp (rotZ b)) ((rotZ a).app (bptS k s))
  | .splitA m l r, B => l.Valid { B with ahi := m } ∧ r.Valid { B with alo := m }
  | .splitB m l r, B => l.Valid { B with bhi := m } ∧ r.Valid { B with blo := m }
  | .splitW m l r, B => l.Valid { B with whi := m } ∧ r.Valid { B with wlo := m }

theorem TabBoxTree.sound : ∀ (t : TabBoxTree) (B : TabBox), t.Valid B →
    ∀ a b w, B.Mem a b w → TableWitness a b w
  | .leaf d k s, _, ⟨hs0, hs1, h⟩, a, b, w, hm => ⟨d, k, s, hs0, hs1, h a b w hm⟩
  | .splitA m l r, B, ⟨hl, hr⟩, a, b, w, ⟨ha1, ha2, hb1, hb2, hw1, hw2⟩ => by
      rcases le_total a m with h | h
      · exact l.sound _ hl a b w ⟨ha1, h, hb1, hb2, hw1, hw2⟩
      · exact r.sound _ hr a b w ⟨h, ha2, hb1, hb2, hw1, hw2⟩
  | .splitB m l r, B, ⟨hl, hr⟩, a, b, w, ⟨ha1, ha2, hb1, hb2, hw1, hw2⟩ => by
      rcases le_total b m with h | h
      · exact l.sound _ hl a b w ⟨ha1, ha2, hb1, h, hw1, hw2⟩
      · exact r.sound _ hr a b w ⟨ha1, ha2, h, hb2, hw1, hw2⟩
  | .splitW m l r, B, ⟨hl, hr⟩, a, b, w, ⟨ha1, ha2, hb1, hb2, hw1, hw2⟩ => by
      rcases le_total w m with h | h
      · exact l.sound _ hl a b w ⟨ha1, ha2, hb1, hb2, hw1, h⟩
      · exact r.sound _ hr a b w ⟨ha1, ha2, hb1, hb2, h, hw2⟩

/-- **Table cell soundness from per-cell recursive split trees** (matches `n4global_check table`). -/
theorem tableSound_of_cell_trees {T : TabData}
    (h : ∀ i j, i < T.TN → j < T.TN → 2 * rOf Rd ≤ T.TL i j →
      ∃ t : TabBoxTree, t.Valid ⟨(T.cell i).1, (T.cell i).2, (T.cell j).1, (T.cell j).2, 2 * rOf Rd, T.TL i j⟩) :
    TableSound T := by
  apply tableSound_of_witness
  intro i j hi hj a b w ha1 ha2 hb1 hb2 hw1 hw2
  obtain ⟨t, ht⟩ := h i j hi hj (hw1.trans hw2)
  exact t.sound _ ht a b w ⟨ha1, ha2, hb1, hb2, hw1, hw2⟩

/-! ### ZYZ decomposition and `mod π/2` square symmetry -/

lemma mRz_add (a b : ℝ) : mRz (a + b) = mRz a * mRz b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mRz, Matrix.mul_apply, Fin.sum_univ_three, cos_add, sin_add] <;> ring

lemma mRz_neg (a : ℝ) : mRz (-a) = (mRz a)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mRz, cos_neg, sin_neg]

lemma mRz_int_quarter (n : ℤ) : ∃ k : Fin 4, mRz (n * (π / 2)) = mRzq k := by
  have hdiv : n = 4 * (n / 4) + n % 4 := by omega
  have hmod0 : 0 ≤ n % 4 := Int.emod_nonneg n (by norm_num)
  have hmod4 : n % 4 < 4 := Int.emod_lt_of_pos n (by norm_num)
  have harg : (n : ℝ) * (π / 2) = ((n % 4 : ℤ) : ℝ) * (π / 2) + ((n / 4 : ℤ) : ℝ) * (2 * π) := by
    have : (n : ℝ) = 4 * ((n / 4 : ℤ) : ℝ) + ((n % 4 : ℤ) : ℝ) := by exact_mod_cast hdiv
    rw [this]; ring
  have hcos : cos ((n : ℝ) * (π / 2)) = cos (((n % 4 : ℤ) : ℝ) * (π / 2)) := by
    rw [harg, cos_add_int_mul_two_pi]
  have hsin : sin ((n : ℝ) * (π / 2)) = sin (((n % 4 : ℤ) : ℝ) * (π / 2)) := by
    rw [harg, sin_add_int_mul_two_pi]
  have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hcases with h | h | h | h
  · refine ⟨0, ?_⟩
    rw [h] at hcos hsin; simp only [Int.cast_zero, zero_mul, cos_zero, sin_zero] at hcos hsin
    ext i j; fin_cases i <;> fin_cases j <;> simp [mRz, mRzq, qcos, qsin, hcos, hsin]
  · refine ⟨1, ?_⟩
    rw [h] at hcos hsin; simp only [Int.cast_one, one_mul, cos_pi_div_two, sin_pi_div_two] at hcos hsin
    ext i j; fin_cases i <;> fin_cases j <;> simp [mRz, mRzq, qcos, qsin, hcos, hsin]
  · refine ⟨2, ?_⟩
    rw [h] at hcos hsin
    have h2 : ((2 : ℤ) : ℝ) * (π / 2) = π := by norm_num; ring
    rw [h2, cos_pi] at hcos; rw [h2, sin_pi] at hsin
    ext i j; fin_cases i <;> fin_cases j <;> simp [mRz, mRzq, qcos, qsin, hcos, hsin]
  · refine ⟨3, ?_⟩
    rw [h] at hcos hsin
    have h3 : ((3 : ℤ) : ℝ) * (π / 2) = π / 2 + π := by norm_num; ring
    rw [h3, cos_add_pi, cos_pi_div_two] at hcos; rw [h3, sin_add_pi, sin_pi_div_two] at hsin
    ext i j; fin_cases i <;> fin_cases j <;> simp [mRz, mRzq, qcos, qsin, hcos, hsin]

/-- **ZYZ decomposition in `SO(3)`** matching C `n4global_check.c` (atom `t p`):
    if `G ∈ SO(3)` has `G₂₂ = cos w` (`sin w > 0`), `(G₀₂, G₁₂) = sin w (cos be, sin be)`, and
    `(G₂₀, G₂₁) = sin w (cos bp, sin bp)`, then `mRz (−be) · G = mRy w · mRz (−bp + π)`. -/
theorem zyz_decomp {G : M3} (hG : SO3 G) {w be bp : ℝ} (hsin : 0 < sin w)
    (h22 : G 2 2 = cos w) (h02 : G 0 2 = cos be * sin w) (h12 : G 1 2 = sin be * sin w)
    (h20 : G 2 0 = cos bp * sin w) (h21 : G 2 1 = sin bp * sin w) :
    mRz (-be) * G = mRy w * mRz (-bp + π) := by
  set H : M3 := mRz be * mRy w * mRz (-bp + π)
  have hH : SO3 H := ((so3_mRz be).mul (so3_mRy w)).mul (so3_mRz (-bp + π))
  have hcol2 : ∀ i : Fin 3, H i 2 = G i 2 := by
    intro i; fin_cases i <;>
      simp [H, mRz, mRy, h02, h12, h22]
  have hrow2 : ∀ j : Fin 3, H 2 j = G 2 j := by
    intro j; fin_cases j <;>
      simp [H, mRz, mRy, cos_add_pi, sin_add_pi, cos_neg, sin_neg, h20, h21, h22] <;> ring
  set K : M3 := Hᵀ * G
  have hK : SO3 K := hH.tr.mul hG
  have hKcol2 : ∀ i : Fin 3, K i 2 = (1 : M3) i 2 := by
    intro i
    have h1 : (Hᵀ * H) i 2 = (1 : M3) i 2 := congrFun (congrFun hH.1 i) 2
    rw [← h1]
    simp only [K, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three, hcol2]
  have hK02 : K 0 2 = 0 := by simpa using hKcol2 0
  have hK12 : K 1 2 = 0 := by simpa using hKcol2 1
  have hK22 : K 2 2 = 1 := by simpa using hKcol2 2
  have hKrow2 : K 2 0 = 0 ∧ K 2 1 = 0 := by
    have h22' : (K * Kᵀ) 2 2 = 1 := by simpa using congrFun (congrFun hK.1.mul_tr 2) 2
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three, hK22] at h22'
    have h0 := mul_self_nonneg (K 2 0); have h1 := mul_self_nonneg (K 2 1)
    constructor <;> nlinarith
  have hadj := adjugate_eq_transpose hK
  have hK11 : K 1 1 = K 0 0 := by
    have := congrFun (congrFun hadj 0) 0
    simp [adjugate_fin_three, hK12, hK22, hKrow2.2] at this; exact this
  have hK10 : K 1 0 = -K 0 1 := by
    have := congrFun (congrFun hadj 0) 1
    simp [adjugate_fin_three, hK02, hK22, hKrow2.2] at this; linarith
  have hHK : H * K = G := by rw [show K = Hᵀ * G from rfl, ← Matrix.mul_assoc, hH.1.mul_tr, Matrix.one_mul]
  have heq0 : G 2 0 * (K 0 0 - 1) - G 2 1 * K 0 1 = 0 := by
    have := congrFun (congrFun hHK 2) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hrow2, hK10, hKrow2.1] at this; linarith
  have heq1 : G 2 0 * K 0 1 + G 2 1 * (K 0 0 - 1) = 0 := by
    have := congrFun (congrFun hHK 2) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hrow2, hK11, hKrow2.2] at this; linarith
  have hsum_pos : 0 < G 2 0 ^ 2 + G 2 1 ^ 2 := by
    rw [h20, h21]
    have : (cos bp * sin w) ^ 2 + (sin bp * sin w) ^ 2 = sin w ^ 2 := by
      linear_combination sin w ^ 2 * sin_sq_add_cos_sq bp
    rw [this]; positivity
  have hK00_01 : (K 0 0 - 1) ^ 2 + K 0 1 ^ 2 = 0 := by
    have hprod : (G 2 0 ^ 2 + G 2 1 ^ 2) * ((K 0 0 - 1) ^ 2 + K 0 1 ^ 2) = 0 := by
      linear_combination (G 2 0 * (K 0 0 - 1) - G 2 1 * K 0 1) * heq0 +
        (G 2 0 * K 0 1 + G 2 1 * (K 0 0 - 1)) * heq1
    exact (mul_eq_zero.1 hprod).resolve_left hsum_pos.ne'
  have hK00 : K 0 0 = 1 := by nlinarith [sq_nonneg (K 0 0 - 1), sq_nonneg (K 0 1)]
  have hK01 : K 0 1 = 0 := by nlinarith [sq_nonneg (K 0 0 - 1), sq_nonneg (K 0 1)]
  have hK1 : K = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hK00, hK01, hK02, hK10, hK11, hK12, hKrow2.1, hKrow2.2, hK22]
  have hGH : G = H := by rw [← hHK, hK1, Matrix.mul_one]
  rw [hGH]
  simp only [H, ← Matrix.mul_assoc]
  rw [← mRz_add, neg_add_cancel, show mRz 0 = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [mRz], Matrix.one_mul]

lemma rotZ_mulVec (a : ℝ) (v : Vec3) : (rotZ a).app v = (mRz a).mulVec v := by
  funext i; fin_cases i <;> simp [rotZ, mRz, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ring

lemma rotY_rotZ_mulVec (w b : ℝ) (v : Vec3) : ((rotY w).comp (rotZ b)).app v = (mRy w * mRz b).mulVec v := by
  funext i; fin_cases i <;>
    simp [Rot.comp, rotY, rotZ, mRy, mRz, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- If `L * F = F' * mRzq k` (where `F` and `F'` are the matrices of `R, R' : Rot`), then `L` sends
    `frameSquare R` to `frameSquare R'`. -/
lemma sameSquare_frame_quarter {L F F' : M3} {R R' : Rot} {k : Fin 4}
    (hR : ∀ v, R.app v = F.mulVec v) (hR' : ∀ v, R'.app v = F'.mulVec v)
    (heq : L * F = F' * mRzq k) :
    SameSquare L.mulVec (frameSquare R) (frameSquare R') := by
  have hmv : ∀ v, L.mulVec (R.app v) = R'.app ((mRzq k).mulVec v) := by
    intro v; rw [hR, hR', Matrix.mulVec_mulVec, heq, ← Matrix.mulVec_mulVec]
  have hz : (rotZ (π / 4)).app ez = ez := by funext j; fin_cases j <;> simp [rotZ, ez]
  have hx : (rotZ (π / 4)).app ex = ![√2 / 2, √2 / 2, 0] := by
    funext j; fin_cases j <;> simp [rotZ, ex, cos_pi_div_four, sin_pi_div_four]
  have hy : (rotZ (π / 4)).app ey = ![-(√2 / 2), √2 / 2, 0] := by
    funext j; fin_cases j <;> simp [rotZ, ey, cos_pi_div_four, sin_pi_div_four]
  have hneg : ∀ v : Vec3, R'.app (fun j => -v j) = fun j => -R'.app v j := by
    intro v; rw [hR', hR']; funext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hc : (frameSquare R').c = L.mulVec (frameSquare R).c := by
    change R'.app ((rotZ (π / 4)).app ez) = L.mulVec (R.app ((rotZ (π / 4)).app ez))
    rw [hz, hmv, show (mRzq k).mulVec ez = ez by
      funext j; fin_cases k <;> fin_cases j <;> simp [mRzq, qcos, qsin, ez, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
  have he1 : L.mulVec (frameSquare R).e₁ = R'.app ((mRzq k).mulVec ![√2 / 2, √2 / 2, 0]) := by
    change L.mulVec (R.app ((rotZ (π / 4)).app ex)) = _; rw [hx, hmv]
  have he2 : L.mulVec (frameSquare R).e₂ = R'.app ((mRzq k).mulVec ![-(√2 / 2), √2 / 2, 0]) := by
    change L.mulVec (R.app ((rotZ (π / 4)).app ey)) = _; rw [hy, hmv]
  have hfe1 : (frameSquare R').e₁ = R'.app ![√2 / 2, √2 / 2, 0] := by
    change R'.app ((rotZ (π / 4)).app ex) = _; rw [hx]
  have hfe2 : (frameSquare R').e₂ = R'.app ![-(√2 / 2), √2 / 2, 0] := by
    change R'.app ((rotZ (π / 4)).app ey) = _; rw [hy]
  match k with
  | 0 =>
    refine ⟨hc, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl ⟨?_, ?_⟩⟩
    · rw [hfe1, he1, show (mRzq 0).mulVec ![√2 / 2, √2 / 2, 0] = ![√2 / 2, √2 / 2, 0] by
        funext j; fin_cases j <;> simp [mRzq, qcos, qsin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]; funext j; simp
    · rw [hfe2, he2, show (mRzq 0).mulVec ![-(√2 / 2), √2 / 2, 0] = ![-(√2 / 2), √2 / 2, 0] by
        funext j; fin_cases j <;> simp [mRzq, qcos, qsin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]; funext j; simp
  | 1 =>
    refine ⟨hc, -1, 1, Or.inr rfl, Or.inl rfl, Or.inr ⟨?_, ?_⟩⟩
    · rw [hfe1, he2, show (mRzq 1).mulVec ![-(√2 / 2), √2 / 2, 0] = fun j => -(![√2 / 2, √2 / 2, 0] : Vec3) j by
        funext j; fin_cases j <;> simp [mRzq, qcos, qsin, Matrix.mulVec, dotProduct, Fin.sum_univ_three], hneg]; funext j; simp
    · rw [hfe2, he1, show (mRzq 1).mulVec ![√2 / 2, √2 / 2, 0] = ![-(√2 / 2), √2 / 2, 0] by
        funext j; fin_cases j <;> simp [mRzq, qcos, qsin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]; funext j; simp
  | 2 =>
    refine ⟨hc, -1, -1, Or.inr rfl, Or.inr rfl, Or.inl ⟨?_, ?_⟩⟩
    · rw [hfe1, he1, show (mRzq 2).mulVec ![√2 / 2, √2 / 2, 0] = fun j => -(![√2 / 2, √2 / 2, 0] : Vec3) j by
        funext j; fin_cases j <;> simp [mRzq, qcos, qsin, Matrix.mulVec, dotProduct, Fin.sum_univ_three], hneg]; funext j; simp
    · rw [hfe2, he2, show (mRzq 2).mulVec ![-(√2 / 2), √2 / 2, 0] = fun j => -(![-(√2 / 2), √2 / 2, 0] : Vec3) j by
        funext j; fin_cases j <;> simp [mRzq, qcos, qsin, Matrix.mulVec, dotProduct, Fin.sum_univ_three], hneg]; funext j; simp
  | 3 =>
    refine ⟨hc, 1, -1, Or.inl rfl, Or.inr rfl, Or.inr ⟨?_, ?_⟩⟩
    · rw [hfe1, he2, show (mRzq 3).mulVec ![-(√2 / 2), √2 / 2, 0] = ![√2 / 2, √2 / 2, 0] by
        funext j; fin_cases j <;> simp [mRzq, qcos, qsin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]; funext j; simp
    · rw [hfe2, he1, show (mRzq 3).mulVec ![√2 / 2, √2 / 2, 0] = fun j => -(![-(√2 / 2), √2 / 2, 0] : Vec3) j by
        funext j; fin_cases j <;> simp [mRzq, qcos, qsin, Matrix.mulVec, dotProduct, Fin.sum_univ_three], hneg]; funext j; simp

/-- **Tab atom geometric reduction** (matches `n4global_check.c` atom `t p`):
    from `G = F_iᵀ F_j`, `w ∈ [0, π]` with `sin w > 0`, angles `be, bp` of `G`, and integer quarter-turn shifts
    landing `a = −be − na·(π/2)` in cell `ii` and `b = −bp − nb·(π/2)` in cell `jj` with `w ≤ T.TL ii jj`,
    conclude `TabHolds T x i j`. -/
theorem tabHolds_of_zyz {T : TabData} {x : Fin 9 → ℝ} {i j : Fin 4}
    {w be bp : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ π) (hsin : 0 < sin w)
    (h22 : ((searchMat x i)ᵀ * searchMat x j) 2 2 = cos w)
    (h02 : ((searchMat x i)ᵀ * searchMat x j) 0 2 = cos be * sin w)
    (h12 : ((searchMat x i)ᵀ * searchMat x j) 1 2 = sin be * sin w)
    (h20 : ((searchMat x i)ᵀ * searchMat x j) 2 0 = cos bp * sin w)
    (h21 : ((searchMat x i)ᵀ * searchMat x j) 2 1 = sin bp * sin w)
    (na nb : ℤ) (ii jj : ℕ) (hii : ii < T.TN) (hjj : jj < T.TN)
    (ha1 : (T.cell ii).1 ≤ -be - na * (π / 2)) (ha2 : -be - na * (π / 2) ≤ (T.cell ii).2)
    (hb1 : (T.cell jj).1 ≤ -bp - nb * (π / 2)) (hb2 : -bp - nb * (π / 2) ≤ (T.cell jj).2)
    (hwL : w ≤ T.TL ii jj) :
    TabHolds T x i j := by
  set G := (searchMat x i)ᵀ * searchMat x j
  have hG : SO3 G := (so3_searchMat x i).tr.mul (so3_searchMat x j)
  have hzyz := zyz_decomp hG hsin h22 h02 h12 h20 h21
  set a := -be - na * (π / 2)
  set b := -bp - nb * (π / 2)
  obtain ⟨ka, hka⟩ := mRz_int_quarter na
  obtain ⟨kb, hkb⟩ := mRz_int_quarter (nb + 2)
  set L : M3 := mRz (-be) * (searchMat x i)ᵀ
  have hL : Orth L := (orth_mRz (-be)).mul (orth_searchMat x i).tr
  have hLi : L * searchMat x i = mRz a * mRzq ka := by
    calc L * searchMat x i = mRz (-be) * ((searchMat x i)ᵀ * searchMat x i) := by simp [L, Matrix.mul_assoc]
      _ = mRz (-be) := by rw [orth_searchMat x i, Matrix.mul_one]
      _ = mRz (a + na * (π / 2)) := by congr 1; ring
      _ = mRz a * mRzq ka := by rw [mRz_add, hka]
  have hLj : L * searchMat x j = (mRy w * mRz b) * mRzq kb := by
    calc L * searchMat x j = mRz (-be) * G := by simp [L, G, Matrix.mul_assoc]
      _ = mRy w * mRz (-bp + π) := hzyz
      _ = mRy w * mRz (b + ((nb + 2 : ℤ) : ℝ) * (π / 2)) := by congr 2; push_cast; ring
      _ = (mRy w * mRz b) * mRzq kb := by rw [mRz_add, hkb, Matrix.mul_assoc]
  refine ⟨L.mulVec, dot_mulVec hL, a, b, w, ii, jj, hii, hjj, ha1, ha2, hb1, hb2, hw0, hw1, hwL, ?_, ?_⟩
  · exact sameSquare_frame_quarter (searchMat_mulVec x i) (rotZ_mulVec a) hLi
  · exact sameSquare_frame_quarter (searchMat_mulVec x j) (rotY_rotZ_mulVec w b) hLj

end FourSqExact
