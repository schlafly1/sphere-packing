/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
a4 Obligation A and the witness-atom geometry. The pair triangles PA a = Rz(a)·tri(c_t) and
PB b z = Ry(z)·Rz(b + π)·tri(c_t) at the exact edge cosine c_t = edgeCosOfAngle θ_t. The atoms use
the binary64 vertices tF, within 2^-49 per component of the exact ones (ObANum); every dot product
of the atoms then moves by at most 10·2^-48, far below the atom threshold 2^-40.
-/
import N6.Tab.Pair
import N6.Tab.ObANum
import N6.Global.Cap
import N6.Star

namespace N6.Tab

open Real SphereTriangles Matrix Interval64 Interval64.KF RealFP N6.Global

set_option linter.concreteInstances false

/-! ### Generic vector estimates -/

theorem dot_self_nonneg' (x : Vec3) : 0 ≤ dot x x := by
  simp only [dot]; nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]

theorem cs_sq (x y : Vec3) : dot x y ^ 2 ≤ dot x x * dot y y := by
  have := lagrange x y; have := dot_self_nonneg' (cross x y); linarith

theorem abs_dot_le {x y : Vec3} {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx : dot x x ≤ X ^ 2) (hy : dot y y ≤ Y ^ 2) : |dot x y| ≤ X * Y := by
  have h1 := cs_sq x y
  have h2 : dot x x * dot y y ≤ (X * Y) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul hx hy (dot_self_nonneg' _) (by positivity)
  have hXY : 0 ≤ X * Y := mul_nonneg hX hY
  rw [abs_le]; constructor <;> nlinarith

theorem dot_add_self (p q : Vec3) : dot (p + q) (p + q) = dot p p + 2 * dot p q + dot q q := by
  simp only [dot, Pi.add_apply]; ring

theorem nsum {p q : Vec3} {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hp : dot p p ≤ P ^ 2)
    (hq : dot q q ≤ Q ^ 2) : dot (p + q) (p + q) ≤ (P + Q) ^ 2 := by
  have := abs_le.1 (abs_dot_le hP hQ hp hq)
  rw [dot_add_self]; nlinarith

theorem dot_neg_self (q : Vec3) : dot (-q) (-q) = dot q q := by
  simp only [dot, Pi.neg_apply]; ring

theorem nsub {p q : Vec3} {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hp : dot p p ≤ P ^ 2)
    (hq : dot q q ≤ Q ^ 2) : dot (p - q) (p - q) ≤ (P + Q) ^ 2 := by
  rw [sub_eq_add_neg]; exact nsum hP hQ hp (by rw [dot_neg_self]; exact hq)

theorem ncross {u v : Vec3} {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hu : dot u u ≤ U ^ 2)
    (hv : dot v v ≤ V ^ 2) : dot (cross u v) (cross u v) ≤ (U * V) ^ 2 := by
  have := lagrange u v
  have h2 : dot u u * dot v v ≤ (U * V) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul hu hv (dot_self_nonneg' _) (by positivity)
  nlinarith [sq_nonneg (dot u v)]

theorem nrot {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsRot M) {x : Vec3} {X : ℝ}
    (hx : dot x x ≤ X ^ 2) : dot (M *ᵥ x) (M *ᵥ x) ≤ X ^ 2 := by
  rw [hM.dot]; exact hx

theorem dot_err {M M' : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsRot M) (hM' : IsRot M')
    {x x' y y' : Vec3} {X Dx Y Dy : ℝ} (hX : 0 ≤ X) (hDx : 0 ≤ Dx) (hY : 0 ≤ Y) (hDy : 0 ≤ Dy)
    (hx : dot x x ≤ X ^ 2) (hdx : dot (x - x') (x - x') ≤ Dx ^ 2) (hy : dot y' y' ≤ Y ^ 2)
    (hdy : dot (y - y') (y - y') ≤ Dy ^ 2) :
    |dot (M *ᵥ x) (M' *ᵥ y) - dot (M *ᵥ x') (M' *ᵥ y')| ≤ X * Dy + Dx * Y := by
  have e : dot (M *ᵥ x) (M' *ᵥ y) - dot (M *ᵥ x') (M' *ᵥ y') =
      dot (M *ᵥ x) (M' *ᵥ (y - y')) + dot (M *ᵥ (x - x')) (M' *ᵥ y') := by
    simp only [Matrix.mulVec_sub, dot, Pi.sub_apply]; ring
  rw [e]
  have h1 := abs_dot_le hX hDy (nrot hM hx) (nrot hM' hdy)
  have h2 := abs_dot_le hDx hY (nrot hM hdx) (nrot hM' hy)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem prod_err {a b a' b' ea eb A B : ℝ} (ha : |a - a'| ≤ ea) (hb : |b - b'| ≤ eb)
    (hA : |a'| ≤ A) (hB : |b'| ≤ B) : |a * b - a' * b'| ≤ ea * (B + eb) + A * eb := by
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [e]
  have hb' : |b| ≤ B + eb := by
    have := abs_sub_abs_le_abs_sub b b'; linarith
  calc _ ≤ |(a - a') * b| + |a' * (b - b')| := abs_add_le _ _
    _ = |a - a'| * |b| + |a'| * |b - b'| := by rw [abs_mul, abs_mul]
    _ ≤ ea * (B + eb) + A * eb :=
        add_le_add (mul_le_mul ha hb' (abs_nonneg _) ((abs_nonneg _).trans ha))
          (mul_le_mul hA hb (abs_nonneg _) ((abs_nonneg _).trans hA))

/-! ### The exact constants at θ_t -/

/-- c_t = edgeCosOfAngle θ_t. -/
noncomputable def cT : ℝ := edgeCosOfAngle thetaT

theorem eC_den : ObA.eC.denote [] = cT := by
  simp [ObA.eC, IExpr.denote, cT, edgeCosOfAngle, thetaT_eq, ObA.th]

theorem eS_den : ObA.eS.denote [] = Real.sqrt ((1 - cT) * 2 / 3) := by
  rw [show ObA.eS = .sqrt (.mul (.sub (.rat 1) ObA.eC) (.rat (2 / 3))) from rfl]
  simp only [IExpr.denote, eC_den]; push_cast; ring_nf

theorem eCr_den : ObA.eCr.denote [] = Real.sqrt (1 - Real.sqrt ((1 - cT) * 2 / 3) ^ 2) := by
  rw [show ObA.eCr = .sqrt (.sub (.rat 1) (.mul ObA.eS ObA.eS)) from rfl]
  simp only [IExpr.denote, eS_den]; push_cast; ring_nf

theorem eH_den : ObA.eH.denote [] = Real.sqrt 3 / 2 * Real.sqrt ((1 - cT) * 2 / 3) := by
  rw [show ObA.eH = .mul (.div (.sqrt (.rat 3)) (.rat 2)) ObA.eS from rfl]
  simp only [IExpr.denote, eS_den]; push_cast; ring_nf

theorem mem0 (e : IExpr) : e.denote [] ∈ (evalI [] e).toSet := eval_sound List.Forall₂.nil e

theorem cT_bounds : -1 / 10 ≤ cT ∧ cT ≤ -9 / 100 := by
  have h1 := ge_of_mem_loGe (mem0 ObA.eC) ObA.eC_lo
  have h2 := le_of_mem_hiLe (mem0 ObA.eC) ObA.eC_hi
  rw [eC_den] at h1 h2; push_cast at h1 h2; exact ⟨h1, h2⟩

theorem hcT : -1 / 2 < cT ∧ cT < 1 := by
  obtain ⟨h1, h2⟩ := cT_bounds; constructor <;> linarith

theorem bnd {e : IExpr} {x f : ℝ} {q : ℚ} (hd : e.denote [] = x) (hf : f = (q : ℝ))
    (hl : (evalI [] e).loGe (q - ObA.u) = true) (hh : (evalI [] e).hiLe (q + ObA.u) = true) :
    |f - x| ≤ 1 / 2 ^ 49 := by
  have h1 := ge_of_mem_loGe (mem0 e) hl
  have h2 := le_of_mem_hiLe (mem0 e) hh
  rw [hd] at h1 h2; rw [hf, abs_le]; simp only [ObA.u] at h1 h2; push_cast at h1 h2
  constructor <;> linarith

/-- The exact reference vertices. -/
noncomputable def tE : Fin 3 → Vec3 := triC cT

/-- The exact edge normals tE m × tE (m+1). -/
noncomputable def nE (m : Fin 3) : Vec3 := cross (tE m) (tE (m + 1))

/-- δ = 2^-48. -/
noncomputable def δ : ℝ := 1 / 2 ^ 48

theorem δ_pos : 0 < δ := by unfold δ; positivity

theorem F1 (m : Fin 3) : dot (tE m) (tE m) ≤ 1 ^ 2 := by
  rw [tE, triC_gram hcT.1.le hcT.2.le]; simp

theorem F2 (m : Fin 3) : dot (tF m - tE m) (tF m - tE m) ≤ δ ^ 2 := by
  have hs := bnd (f := (sF : ℝ)) eS_den rfl ObA.eS_lo ObA.eS_hi
  have hc := bnd (f := (cF : ℝ)) eCr_den rfl ObA.eCr_lo ObA.eCr_hi
  have hh := bnd (f := (hF : ℝ)) eH_den rfl ObA.eH_lo ObA.eH_hi
  have q := fun (d : ℝ) (hd : |d| ≤ 1 / 2 ^ 49) => (sq_le_sq' (abs_le.1 hd).1 (abs_le.1 hd).2)
  have qs := q _ hs; have qc := q _ hc; have qh := q _ hh
  have e : tE = ![![Real.sqrt ((1 - cT) * 2 / 3), 0, Real.sqrt (1 - Real.sqrt ((1 - cT) * 2 / 3) ^ 2)],
      ![-Real.sqrt ((1 - cT) * 2 / 3) / 2, Real.sqrt 3 / 2 * Real.sqrt ((1 - cT) * 2 / 3),
        Real.sqrt (1 - Real.sqrt ((1 - cT) * 2 / 3) ^ 2)],
      ![-Real.sqrt ((1 - cT) * 2 / 3) / 2, -(Real.sqrt 3 / 2 * Real.sqrt ((1 - cT) * 2 / 3)),
        Real.sqrt (1 - Real.sqrt ((1 - cT) * 2 / 3) ^ 2)]] := rfl
  rw [e]
  generalize Real.sqrt 3 / 2 * Real.sqrt ((1 - cT) * 2 / 3) = H at qh ⊢
  generalize Real.sqrt (1 - Real.sqrt ((1 - cT) * 2 / 3) ^ 2) = C at qc ⊢
  generalize Real.sqrt ((1 - cT) * 2 / 3) = S at qs ⊢
  unfold δ
  fin_cases m <;> simp [dot, tF] <;> nlinarith [qs, qc, qh]

theorem F3 (m : Fin 3) : dot (tF m) (tF m) ≤ (1 + δ) ^ 2 := by
  have := nsum zero_le_one δ_pos.le (F1 m) (F2 m)
  simpa using this

theorem F4 (m : Fin 3) : dot (nE m) (nE m) ≤ 1 ^ 2 := by
  have := ncross zero_le_one zero_le_one (F1 m) (F1 (m + 1)); rw [one_mul] at this; exact this

theorem nF_sub (m : Fin 3) : nF m - nE m =
    cross (tF m - tE m) (tF (m + 1)) + cross (tE m) (tF (m + 1) - tE (m + 1)) := by
  ext i; fin_cases i <;> simp [nF, nE, cross] <;> ring

theorem F5 (m : Fin 3) : dot (nF m - nE m) (nF m - nE m) ≤ (3 * δ) ^ 2 := by
  rw [nF_sub]
  have h1 := ncross δ_pos.le (by linarith [δ_pos]) (F2 m) (F3 (m + 1))
  have h2 := ncross zero_le_one δ_pos.le (F1 m) (F2 (m + 1))
  have := nsum (by have := δ_pos; positivity) (by have := δ_pos; positivity) h1 h2
  refine this.trans (pow_le_pow_left₀ (by have := δ_pos; positivity) ?_ 2)
  have hd : δ ≤ 1 := by unfold δ; norm_num
  have h0 := δ_pos
  nlinarith

theorem F6 (m : Fin 3) : dot (nF m) (nF m) ≤ 2 ^ 2 := by
  have := nsum zero_le_one (by linarith [δ_pos]) (F4 m) (F5 m)
  simp only [add_sub_cancel] at this
  refine this.trans (pow_le_pow_left₀ (by have := δ_pos; positivity) ?_ 2)
  have hd : δ ≤ 1 / 3 := by unfold δ; norm_num
  linarith

/-- A dot product of the atoms moves by at most 5δ. -/
theorem err1 {M M' : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsRot M) (hM' : IsRot M') (m q : Fin 3) :
    |dot (M *ᵥ nF m) (M' *ᵥ tF q) - dot (M *ᵥ nE m) (M' *ᵥ tE q)| ≤ 5 * δ := by
  have := dot_err hM hM' (by norm_num) (by linarith [δ_pos]) zero_le_one δ_pos.le (F6 m) (F5 m)
    (F1 q) (F2 q)
  linarith

/-- The same against an edge vector tF i - tF k: at most 10δ. -/
theorem err2 {M M' : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsRot M) (hM' : IsRot M') (m i k : Fin 3) :
    |dot (M *ᵥ nF m) (M' *ᵥ (tF i - tF k)) - dot (M *ᵥ nE m) (M' *ᵥ (tE i - tE k))| ≤ 10 * δ := by
  have hd : dot ((tF i - tF k) - (tE i - tE k)) ((tF i - tF k) - (tE i - tE k)) ≤ (δ + δ) ^ 2 := by
    rw [show (tF i - tF k) - (tE i - tE k) = (tF i - tE i) - (tF k - tE k) by abel]
    exact nsub δ_pos.le δ_pos.le (F2 i) (F2 k)
  have hy : dot (tE i - tE k) (tE i - tE k) ≤ (1 + 1) ^ 2 := nsub zero_le_one zero_le_one (F1 i) (F1 k)
  have := dot_err hM hM' (by norm_num) (by linarith [δ_pos]) (by norm_num)
    (by linarith [δ_pos]) (F6 m) (F5 m) hy hd
  linarith

theorem mag1 {M M' : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsRot M) (hM' : IsRot M') (m q : Fin 3) :
    |dot (M *ᵥ nE m) (M' *ᵥ tE q)| ≤ 1 := by
  have := abs_dot_le zero_le_one zero_le_one (nrot hM (F4 m)) (nrot hM' (F1 q)); simpa using this

theorem mag2 {M M' : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsRot M) (hM' : IsRot M') (m i k : Fin 3) :
    |dot (M *ᵥ nE m) (M' *ᵥ (tE i - tE k))| ≤ 2 := by
  have hy : dot (tE i - tE k) (tE i - tE k) ≤ (1 + 1) ^ 2 := nsub zero_le_one zero_le_one (F1 i) (F1 k)
  have := abs_dot_le zero_le_one (by norm_num) (nrot hM (F4 m)) (nrot hM' hy); norm_num at this
  linarith

/-! ### The exact pair triangles -/

theorem isRot_MA (a : ℝ) : IsRot (MA a) := isRot_rotZ a
theorem isRot_MB (b z : ℝ) : IsRot (MB b z) := (isRot_rotY z).mul (isRot_rotZ _)

noncomputable def PA (a : ℝ) : SphericalTriangle := rotT (MA a) (isRot_MA a) (triT cT hcT)
noncomputable def PB (b z : ℝ) : SphericalTriangle := rotT (MB b z) (isRot_MB b z) (triT cT hcT)

theorem rotT_en2 {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsRot Q) (m : Fin 3) :
    (rotT Q hQ (triT cT hcT)).edgeNormal (m + 2) = Q *ᵥ nE m := by
  rw [edgeNormal_add2]; exact hQ.cross _ _

theorem add12 (k : Fin 3) : k + 1 + 2 = k := by fin_cases k <;> rfl

theorem thr_pos {x x' : ℝ} (h : 1 / 2 ^ 40 ≤ x) (he : |x - x'| ≤ 41 * δ) : 0 < x' := by
  have := (abs_le.1 he).2; unfold δ at this; linarith

/-- The float vin quantity with the roles of A and B exchanged. -/
noncomputable def vinABF (a b z : ℝ) (q : Fin 3) : ℝ :=
  min (min (dot (NBF b z 0) (VAF a q)) (dot (NBF b z 1) (VAF a q))) (dot (NBF b z 2) (VAF a q))

theorem vin_geom {M M' : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsRot M) (hM' : IsRot M') (q : Fin 3)
    (h : 1 / 2 ^ 40 ≤ min (min (dot (M *ᵥ nF 0) (M' *ᵥ tF q)) (dot (M *ᵥ nF 1) (M' *ᵥ tF q)))
      (dot (M *ᵥ nF 2) (M' *ᵥ tF q))) :
    ¬ DisjointInteriors (rotT M' hM' (triT cT hcT)) (rotT M hM (triT cT hcT)) := by
  simp only [le_min_iff] at h
  have hm : ∀ m, 0 < dot ((rotT M hM (triT cT hcT)).edgeNormal (m + 2))
      ((rotT M' hM' (triT cT hcT)).v q) := by
    intro m
    rw [rotT_en2]
    have hx : 1 / 2 ^ 40 ≤ dot (M *ᵥ nF m) (M' *ᵥ tF q) := by
      fin_cases m
      · exact h.1.1
      · exact h.1.2
      · exact h.2
    exact thr_pos hx ((err1 hM hM' m q).trans (by linarith [δ_pos]))
  refine N6.Wedge.not_disjoint_of_vertex _ _ q fun k => ?_
  have := hm (k + 1); rwa [add12] at this

/-- **Vin atoms (B in A)**: a float vin quantity ≥ 2^-40 makes the exact pair overlap. -/
theorem vinBA_geom (a b z : ℝ) (q : Fin 3) (h : 1 / 2 ^ 40 ≤ vinBAF a b z q) :
    ¬ DisjointInteriors (PB b z) (PA a) :=
  vin_geom (isRot_MA a) (isRot_MB b z) q h

/-- **Vin atoms (A in B)**. -/
theorem vinAB_geom (a b z : ℝ) (q : Fin 3) (h : 1 / 2 ^ 40 ≤ vinABF a b z q) :
    ¬ DisjointInteriors (PA a) (PB b z) :=
  vin_geom (isRot_MB b z) (isRot_MA a) q h

/-- **Cross atoms**: a float cross quantity ≥ 2^-40 makes the exact pair overlap. -/
theorem cross_geom (a b z : ℝ) (i j : Fin 3) (h : 1 / 2 ^ 40 ≤ crossF a b z i j) :
    ¬ DisjointInteriors (PA a) (PB b z) := by
  simp only [crossF, le_min_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hA := isRot_MA a; have hB := isRot_MB b z
  have p1 := prod_err (err1 hA hB i j) (err1 hA hB i (j + 1)) (mag1 hA hB i j) (mag1 hA hB i (j + 1))
  have p2 := prod_err (err1 hB hA j i) (err1 hB hA j (i + 1)) (mag1 hB hA j i) (mag1 hB hA j (i + 1))
  have p3 := prod_err (err2 hB hA j i (i + 1)) (err2 hA hB i (j + 1) j) (mag2 hB hA j i (i + 1))
    (mag2 hA hB i (j + 1) j)
  have hd := δ_pos
  have hd1 : δ ≤ 1 / 100 := by unfold δ; norm_num
  apply not_disjoint_of_cross (PA a) (PB b z) i j
  · show dot ((PA a).edgeNormal (i + 2)) (MB b z *ᵥ tE j) *
      dot ((PA a).edgeNormal (i + 2)) (MB b z *ᵥ tE (j + 1)) < 0
    rw [PA, rotT_en2]
    have := thr_pos (x := -(dot (NAF a i) (VBF b z j) * dot (NAF a i) (VBF b z (j + 1)))) h1
      (x' := -(dot (MA a *ᵥ nE i) (MB b z *ᵥ tE j) * dot (MA a *ᵥ nE i) (MB b z *ᵥ tE (j + 1))))
      (by rw [show ∀ u v : ℝ, -u - -v = -(u - v) by intros; ring, abs_neg]
          exact p1.trans (by nlinarith))
    linarith
  · show dot ((PB b z).edgeNormal (j + 2)) (MA a *ᵥ tE i) *
      dot ((PB b z).edgeNormal (j + 2)) (MA a *ᵥ tE (i + 1)) < 0
    rw [PB, rotT_en2]
    have := thr_pos (x := -(dot (NBF b z j) (VAF a i) * dot (NBF b z j) (VAF a (i + 1)))) h2
      (x' := -(dot (MB b z *ᵥ nE j) (MA a *ᵥ tE i) * dot (MB b z *ᵥ nE j) (MA a *ᵥ tE (i + 1))))
      (by rw [show ∀ u v : ℝ, -u - -v = -(u - v) by intros; ring, abs_neg]
          exact p2.trans (by nlinarith))
    linarith
  · show 0 < (dot ((PB b z).edgeNormal (j + 2)) (MA a *ᵥ tE i) -
        dot ((PB b z).edgeNormal (j + 2)) (MA a *ᵥ tE (i + 1))) *
      (dot ((PA a).edgeNormal (i + 2)) (MB b z *ᵥ tE (j + 1)) -
        dot ((PA a).edgeNormal (i + 2)) (MB b z *ᵥ tE j))
    rw [PA, PB, rotT_en2, rotT_en2, ← dot_sub', ← dot_sub', ← Matrix.mulVec_sub, ← Matrix.mulVec_sub]
    simp only [VAF, VBF, NAF, NBF, ← Matrix.mulVec_sub] at h3
    exact thr_pos h3 (p3.trans (by nlinarith))

end N6.Tab
