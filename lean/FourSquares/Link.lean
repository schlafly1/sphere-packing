/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Four squares, part 5: the geometry behind realfp's 59 overlap atoms.

  The realfp pilot (`schlafly1/realfp`, `grid/pilot/foursq/`, commit 7920c89) states the
  four-squares search as 59 inequalities ("atoms") in the nine gauge coordinates of
  `Gauge.lean`.  In the notation of that pilot, with the *search* frame `F_k` of square `k`
  (`searchFrame`, without the turn by `π/4`), `q = F_kᵀ p`, and `R_T` the test circumradius,

      inside_k(p) = sin R_T · q_z − cos R_T · (|q_x| + |q_y|),

  and the atoms are

  * `minpair ij` (5): `δ ≤ c_i · c_j − cos θ₁`;
  * `mid ij` (6): `2δ ≤ a + b − |a − b|` with `a = inside_i(c_i + c_j)`, `b = inside_j(c_i + c_j)`;
  * `vert i m in j` (48): `δ ≤ inside_j(F_i v_m)`, with the local vertices
    `v_m = (± sin R_T, 0, cos R_T)`, `(0, ± sin R_T, cos R_T)`.

  This file proves that an admissible configuration (`Admissible sT tT x`) makes every one of
  these quantities `≤ 0` (`minpair_nonpos`, `mid_nonpos`, `vert_nonpos`), so no atom holds:

  * `inside_k(p) > 0` puts `p` in the open interior of the gauge square `k`
    (`mem_interior_of_insF_pos`); this uses `tan R_T = √2 tan r_T`, that is,
    `√2 · s_T · cos R_T = t_T · sin R_T` (`sqrt_two_sT_cos_RT`);
  * a vertex `F_i v_m` of square `i` lies on its boundary, and `F_i v_m + ε c_i` lies inside it for
    every `ε > 0`, so a vertex strictly inside square `j` gives a common interior point;
  * the midpoint test `a + b − |a − b| = 2 min(a, b) > 0` puts `c_i + c_j` inside both squares;
  * `minpair` is the closest-pair condition of `Admissible`.
-/
module

public import FourSquares.Main
public meta import FourSquares.Main


@[expose] public section

namespace FourSquares

open SphereTriangles SquaresN3

/-! ### The columns of the search frames -/

/-- The search frame of square `k` applied to `v`. -/
noncomputable def sf (x : Fin 9 → ℝ) (k : Fin 4) (v : Vec3) : Vec3 := (searchFrame x k).app v

/-- Center `c_k = F_k e_z` and the other two columns `F_k e_x`, `F_k e_y`. -/
noncomputable def ctr (x : Fin 9 → ℝ) (k : Fin 4) : Vec3 := sf x k ez
noncomputable def colX (x : Fin 9 → ℝ) (k : Fin 4) : Vec3 := sf x k ex
noncomputable def colY (x : Fin 9 → ℝ) (k : Fin 4) : Vec3 := sf x k ey

/-- The search frames are linear: `F_k v = v₀ F_k e_x + v₁ F_k e_y + v₂ F_k e_z`. -/
lemma sf_lin (x : Fin 9 → ℝ) (k : Fin 4) (v : Vec3) :
    sf x k v = fun r => v 0 * colX x k r + v 1 * colY x k r + v 2 * ctr x k r := by
  funext r
  fin_cases k <;> fin_cases r <;>
    simp [sf, colX, colY, ctr, searchFrame, Rot.comp, rotZ, rotY, ex, ey, ez] <;> ring

lemma dot_sf (x : Fin 9 → ℝ) (k : Fin 4) (v p : Vec3) :
    dot (sf x k v) p = v 0 * dot (colX x k) p + v 1 * dot (colY x k) p + v 2 * dot (ctr x k) p := by
  rw [sf_lin]; unfold dot; ring

lemma dot_sf_sf (x : Fin 9 → ℝ) (k : Fin 4) (v w : Vec3) : dot (sf x k v) (sf x k w) = dot v w :=
  (searchFrame x k).dot_app v w

lemma ctr_unit (x : Fin 9 → ℝ) (k : Fin 4) : dot (ctr x k) (ctr x k) = 1 := by
  rw [ctr, dot_sf_sf]; simp [dot, ez]
lemma colX_unit (x : Fin 9 → ℝ) (k : Fin 4) : dot (colX x k) (colX x k) = 1 := by
  rw [colX, dot_sf_sf]; simp [dot, ex]
lemma colY_unit (x : Fin 9 → ℝ) (k : Fin 4) : dot (colY x k) (colY x k) = 1 := by
  rw [colY, dot_sf_sf]; simp [dot, ey]

/-- `|u · w| ≤ 1` for unit vectors. -/
lemma abs_dot_le_one {u w : Vec3} (hu : dot u u = 1) (hw : dot w w = 1) : |dot u w| ≤ 1 := by
  unfold dot at *
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (u 0 - w 0), sq_nonneg (u 1 - w 1), sq_nonneg (u 2 - w 2),
    sq_nonneg (u 0 + w 0), sq_nonneg (u 1 + w 1), sq_nonneg (u 2 + w 2)]

/-! ### The gauge squares in terms of the columns -/

lemma rotZ_ez (t : ℝ) : (rotZ t).app ez = ez := by
  funext i; fin_cases i <;> simp [rotZ, ez]

lemma gs_c (x : Fin 9 → ℝ) (k : Fin 4) : (gaugeSquare x k).c = ctr x k := by
  show (searchFrame x k).app ((rotZ (Real.pi / 4)).app ez) = _
  rw [rotZ_ez]; rfl

lemma gs_e₁ (x : Fin 9 → ℝ) (k : Fin 4) :
    (gaugeSquare x k).e₁ = sf x k ![Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0] := by
  show (searchFrame x k).app ((rotZ (Real.pi / 4)).app ex) = _
  congr 1
  funext i; fin_cases i <;> simp [rotZ, ex, Real.cos_pi_div_four, Real.sin_pi_div_four]

lemma gs_e₂ (x : Fin 9 → ℝ) (k : Fin 4) :
    (gaugeSquare x k).e₂ = sf x k ![-(Real.sqrt 2 / 2), Real.sqrt 2 / 2, 0] := by
  show (searchFrame x k).app ((rotZ (Real.pi / 4)).app ey) = _
  congr 1
  funext i; fin_cases i <;> simp [rotZ, ey, Real.cos_pi_div_four, Real.sin_pi_div_four]

/-! ### The test radius -/

lemma cos_RT_pos : 0 < Real.cos RT :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [RT_pos, Real.pi_pos], RT_lt_pi_div_two⟩

lemma sin_RT_pos : 0 < Real.sin RT :=
  Real.sin_pos_of_pos_of_lt_pi RT_pos (by linarith [RT_lt_pi_div_two, Real.pi_pos])

/-- `tan R_T = √2 tan r_T`, in the form `√2 · s_T · cos R_T = t_T · sin R_T`. -/
lemma sqrt_two_sT_cos_RT : Real.sqrt 2 * sT * Real.cos RT = tT * Real.sin RT := by
  rw [sT_eq, Real.tan_eq_sin_div_cos]
  have h1 := cos_RT_pos.ne'
  have h2 := sqrt_two_pos.ne'
  field_simp

/-! ### The realfp test `inside_k` -/

/-- realfp's `inside_k(p) = sin R_T · q_z − cos R_T · (|q_x| + |q_y|)`, `q = F_kᵀ p`. -/
noncomputable def insF (x : Fin 9 → ℝ) (k : Fin 4) (p : Vec3) : ℝ :=
  Real.sin RT * dot (ctr x k) p - Real.cos RT * (|dot (colX x k) p| + |dot (colY x k) p|)

/-- The scalar step: `sin R_T z − cos R_T (|a| + |b|) > 0` makes the edge test of the square with
    inradius parameters `(s_T, t_T)` positive. -/
lemma edge_pos {z a b : ℝ} (h : 0 < Real.sin RT * z - Real.cos RT * (|a| + |b|)) :
    0 < sT * z + tT * (Real.sqrt 2 / 2 * a + Real.sqrt 2 / 2 * b) := by
  have hc := cos_RT_pos
  have ht := tT_pos
  have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key := sqrt_two_sT_cos_RT
  have e : Real.sqrt 2 * Real.cos RT * (sT * z + tT * (Real.sqrt 2 / 2 * a + Real.sqrt 2 / 2 * b))
      = tT * (Real.sin RT * z + Real.cos RT * (a + b)) := by
    linear_combination z * key + (tT * Real.cos RT * (a + b) / 2) * h22
  have hab : -(|a| + |b|) ≤ a + b := by linarith [neg_abs_le a, neg_abs_le b]
  have h1 : 0 < Real.sin RT * z + Real.cos RT * (a + b) := by nlinarith
  have h2 : 0 < Real.sqrt 2 * Real.cos RT := mul_pos sqrt_two_pos hc
  have h3 : 0 < Real.sqrt 2 * Real.cos RT *
      (sT * z + tT * (Real.sqrt 2 / 2 * a + Real.sqrt 2 / 2 * b)) := by
    rw [e]; exact mul_pos ht h1
  exact pos_of_mul_pos_right h3 h2.le

lemma edge_nonneg {z a b : ℝ} (h : 0 ≤ Real.sin RT * z - Real.cos RT * (|a| + |b|)) :
    0 ≤ sT * z + tT * (Real.sqrt 2 / 2 * a + Real.sqrt 2 / 2 * b) := by
  have hc := cos_RT_pos
  have ht := tT_pos
  have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key := sqrt_two_sT_cos_RT
  have e : Real.sqrt 2 * Real.cos RT * (sT * z + tT * (Real.sqrt 2 / 2 * a + Real.sqrt 2 / 2 * b))
      = tT * (Real.sin RT * z + Real.cos RT * (a + b)) := by
    linear_combination z * key + (tT * Real.cos RT * (a + b) / 2) * h22
  have hab : -(|a| + |b|) ≤ a + b := by linarith [neg_abs_le a, neg_abs_le b]
  have h1 : 0 ≤ Real.sin RT * z + Real.cos RT * (a + b) := by nlinarith
  have h2 : 0 < Real.sqrt 2 * Real.cos RT := mul_pos sqrt_two_pos hc
  have h3 : 0 ≤ Real.sqrt 2 * Real.cos RT *
      (sT * z + tT * (Real.sqrt 2 / 2 * a + Real.sqrt 2 / 2 * b)) := by
    rw [e]; exact mul_nonneg ht.le h1
  exact nonneg_of_mul_nonneg_right (by linarith) h2

/-- The four edge tests of the gauge square `k` at `p`, in terms of the columns. -/
lemma dot_normal (x : Fin 9 → ℝ) (k : Fin 4) (p : Vec3) (kk : Fin 4) :
    ∃ a b : ℝ, |a| + |b| = |dot (colX x k) p| + |dot (colY x k) p| ∧
      dot ((gaugeSquare x k).normal sT tT kk) p =
        sT * dot (ctr x k) p + tT * (Real.sqrt 2 / 2 * a + Real.sqrt 2 / 2 * b) := by
  have e1 : dot (gaugeSquare x k).e₁ p =
      Real.sqrt 2 / 2 * dot (colX x k) p + Real.sqrt 2 / 2 * dot (colY x k) p := by
    rw [gs_e₁, dot_sf]; simp
  have e2 : dot (gaugeSquare x k).e₂ p =
      -(Real.sqrt 2 / 2) * dot (colX x k) p + Real.sqrt 2 / 2 * dot (colY x k) p := by
    rw [gs_e₂, dot_sf]; simp
  fin_cases kk
  · refine ⟨dot (colX x k) p, dot (colY x k) p, rfl, ?_⟩
    simp only [Fin.zero_eta, normal_0, dot_lin, gs_c, e1]
  · refine ⟨-dot (colX x k) p, -dot (colY x k) p, by rw [abs_neg, abs_neg], ?_⟩
    simp only [Fin.mk_one, normal_1, dot_lin, gs_c, e1]; ring
  · refine ⟨-dot (colX x k) p, dot (colY x k) p, by rw [abs_neg], ?_⟩
    simp only [Fin.reduceFinMk, normal_2, dot_lin, gs_c, e2]; ring
  · refine ⟨dot (colX x k) p, -dot (colY x k) p, by rw [abs_neg], ?_⟩
    simp only [Fin.reduceFinMk, normal_3, dot_lin, gs_c, e2]; ring

/-- **`inside_k(p) > 0` puts `p` in the open interior of the gauge square `k`.** -/
lemma mem_interior_of_insF_pos {x : Fin 9 → ℝ} {k : Fin 4} {p : Vec3} (h : 0 < insF x k p) :
    p ∈ (gaugeSquare x k).interior sT tT := by
  intro kk
  obtain ⟨a, b, hab, e⟩ := dot_normal x k p kk
  rw [e]
  apply edge_pos
  rw [hab]; exact h

lemma normal_nonneg_of_insF_nonneg {x : Fin 9 → ℝ} {k : Fin 4} {p : Vec3} (h : 0 ≤ insF x k p)
    (kk : Fin 4) : 0 ≤ dot ((gaugeSquare x k).normal sT tT kk) p := by
  obtain ⟨a, b, hab, e⟩ := dot_normal x k p kk
  rw [e]
  apply edge_nonneg
  rw [hab]; exact h

/-- Every edge test of square `k` at its own center is `s_T`. -/
lemma dot_normal_ctr (x : Fin 9 → ℝ) (k : Fin 4) (kk : Fin 4) :
    dot ((gaugeSquare x k).normal sT tT kk) (ctr x k) = sT := by
  have Q := gaugeSquare x k
  have hc : dot (gaugeSquare x k).c (gaugeSquare x k).c = 1 := (gaugeSquare x k).hc
  have h1 : dot (gaugeSquare x k).e₁ (gaugeSquare x k).c = 0 := by
    rw [dot_comm']; exact (gaugeSquare x k).hc₁
  have h2 : dot (gaugeSquare x k).e₂ (gaugeSquare x k).c = 0 := by
    rw [dot_comm']; exact (gaugeSquare x k).hc₂
  rw [← gs_c]
  fin_cases kk <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, normal_0, normal_1, normal_2, normal_3,
      dot_lin, hc, h1, h2] <;> ring

/-! ### Perturbation -/

lemma dot_add_smul (u p q : Vec3) (ε : ℝ) :
    dot u (fun r => p r + ε * q r) = dot u p + ε * dot u q := by
  unfold dot; ring

/-- Moving `p` by `ε q` with `q` a unit vector changes `inside_k` by at most `3 ε`. -/
lemma insF_add_ge (x : Fin 9 → ℝ) (k : Fin 4) (p q : Vec3) (hq : dot q q = 1) {ε : ℝ}
    (hε : 0 ≤ ε) : insF x k p - 3 * ε ≤ insF x k (fun r => p r + ε * q r) := by
  unfold insF
  rw [dot_add_smul, dot_add_smul, dot_add_smul]
  have hz := abs_dot_le_one (ctr_unit x k) hq
  have ha := abs_dot_le_one (colX_unit x k) hq
  have hb := abs_dot_le_one (colY_unit x k) hq
  set z := dot (ctr x k) q
  set a := dot (colX x k) q
  set b := dot (colY x k) q
  have ta := abs_add_le (dot (colX x k) p) (ε * a)
  have tb := abs_add_le (dot (colY x k) p) (ε * b)
  rw [abs_mul, abs_of_nonneg hε] at ta tb
  have hs := sin_RT_pos
  have hc := cos_RT_pos
  have hs1 := Real.sin_le_one RT
  have hc1 := Real.cos_le_one RT
  have hz' : -1 ≤ z := (abs_le.1 hz).1
  have e1 : ε * |a| ≤ ε := by nlinarith
  have e2 : ε * |b| ≤ ε := by nlinarith
  have e3 : -ε ≤ ε * z := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left ta hc.le, mul_le_mul_of_nonneg_left tb hc.le,
    mul_le_mul_of_nonneg_left e3 hs.le]

/-! ### The three kinds of atoms -/

/-- `minpair`: `c_i · c_j − cos θ₁ ≤ 0` for an admissible configuration. -/
theorem minpair_nonpos {x : Fin 9 → ℝ} (hadm : Admissible sT tT x) {i j : Fin 4} (hij : i ≠ j) :
    dot (ctr x i) (ctr x j) - Real.cos (x 0) ≤ 0 := by
  have := hadm.2 i j hij
  rw [gs_c, gs_c] at this
  linarith

/-- The sum of two centers (realfp's midpoint, not normalized). -/
noncomputable def csum (x : Fin 9 → ℝ) (i j : Fin 4) : Vec3 := fun r => ctr x i r + ctr x j r

/-- `mid`: with `a = inside_i(c_i + c_j)`, `b = inside_j(c_i + c_j)`, `a + b − |a − b| ≤ 0`. -/
theorem mid_nonpos {x : Fin 9 → ℝ} (hadm : Admissible sT tT x) {i j : Fin 4} (hij : i ≠ j) :
    insF x i (csum x i j) + insF x j (csum x i j) - |insF x i (csum x i j) - insF x j (csum x i j)|
      ≤ 0 := by
  by_contra h
  push Not at h
  have h1 := le_abs_self (insF x i (csum x i j) - insF x j (csum x i j))
  have h2 := neg_abs_le (insF x i (csum x i j) - insF x j (csum x i j))
  have ha : 0 < insF x i (csum x i j) := by linarith
  have hb : 0 < insF x j (csum x i j) := by linarith
  exact hadm.1 i j hij _ (mem_interior_of_insF_pos ha) (mem_interior_of_insF_pos hb)

/-- realfp's local vertices `(± sin R_T, 0, cos R_T)`, `(0, ± sin R_T, cos R_T)`. -/
noncomputable def vloc : Fin 4 → Vec3 :=
  ![![Real.sin RT, 0, Real.cos RT], ![0, Real.sin RT, Real.cos RT],
    ![-Real.sin RT, 0, Real.cos RT], ![0, -Real.sin RT, Real.cos RT]]

/-- Vertex `m` of square `i`: `F_i v_m`. -/
noncomputable def vtx (x : Fin 9 → ℝ) (i m : Fin 4) : Vec3 := sf x i (vloc m)

/-- A vertex lies on the boundary of its own square: `inside_i(F_i v_m) = 0`. -/
lemma insF_vtx_self (x : Fin 9 → ℝ) (i m : Fin 4) : insF x i (vtx x i m) = 0 := by
  unfold insF vtx ctr colX colY
  rw [dot_sf_sf, dot_sf_sf, dot_sf_sf]
  have hs := sin_RT_pos
  fin_cases m <;> simp [vloc, dot, ex, ey, ez, abs_of_pos hs] <;> ring

/-- `vert`: a vertex of square `i` is not strictly inside square `j`: `inside_j(F_i v_m) ≤ 0`. -/
theorem vert_nonpos {x : Fin 9 → ℝ} (hadm : Admissible sT tT x) {i j : Fin 4} (hij : i ≠ j)
    (m : Fin 4) : insF x j (vtx x i m) ≤ 0 := by
  by_contra h
  push Not at h
  set η := insF x j (vtx x i m)
  have hη : 0 ≤ η / 4 := by linarith
  -- `P` is inside square `i`
  have hi : (fun r => vtx x i m r + η / 4 * ctr x i r) ∈ (gaugeSquare x i).interior sT tT := by
    intro kk
    have h0 := normal_nonneg_of_insF_nonneg (le_of_eq (insF_vtx_self x i m).symm) kk
    rw [dot_add_smul, dot_normal_ctr]
    have := mul_pos (by linarith : 0 < η / 4) sT_pos
    linarith
  -- `P` is inside square `j`
  have hj : (fun r => vtx x i m r + η / 4 * ctr x i r) ∈ (gaugeSquare x j).interior sT tT := by
    apply mem_interior_of_insF_pos
    have := insF_add_ge x j (vtx x i m) (ctr x i) (ctr_unit x i) hη
    linarith
  exact hadm.1 i j hij _ hi hj

/-- realfp writes the test radius as the literal `4834344090189339 / 4503599627370496`. -/
lemma RT_lit : (4834344090189339 / 4503599627370496 : ℝ) = RT := by norm_num [RT]

end FourSquares
