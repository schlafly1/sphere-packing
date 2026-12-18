/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.Candidate

/-! # Four squares, exact optimality: the candidate is a packing

* `sqOfVerts`: a regular square (`RegSquare`) from four vertices with the dot table of a regular square of
  circumradius `R` (sides `cos² R`, diagonals `2 cos² R − 1`) and `v₃ = v₀ + v₂ − v₁`; its vertices at the
  parameters of `R` are the given ones (`vert_sqOfVerts`), and each of its edge normals is a positive multiple of
  an explicit combination `Mg k` of the vertices (`pos_Mg`).
* The four candidate squares: for each of the six pairs, one edge normal of the first square is exactly the
  negative of one edge normal of the second (`Mc_sum_ij`; checked in `ℚ(√2, √τ)` by `linear_combination`), so the
  open interiors are disjoint (`disj_ij`).
* `candidate_exists`: the field `exists_` of `ExactFacts`.

Standard axioms only. -/

namespace FourSqExact

open Real SphereTriangles SquaresN3 FourSquares Cand

/-! ### A regular square from its vertices -/

/-- The dot table of a regular square with `cos R = C` and `K = √2 sin R`. -/
structure VertData (C K : ℝ) (v : Fin 4 → Vec3) : Prop where
  hC : 0 < C
  hK : 0 < K
  hK2 : K ^ 2 = 2 * (1 - C ^ 2)
  d00 : dot (v 0) (v 0) = 1
  d11 : dot (v 1) (v 1) = 1
  d22 : dot (v 2) (v 2) = 1
  d01 : dot (v 0) (v 1) = C ^ 2
  d12 : dot (v 1) (v 2) = C ^ 2
  d02 : dot (v 0) (v 2) = 2 * C ^ 2 - 1
  h3 : v 3 = fun j => v 0 j + v 2 j - v 1 j

lemma dot2 (p q p' q' : ℝ) (u w u' w' : Vec3) :
    dot (fun j => p * u j + q * w j) (fun j => p' * u' j + q' * w' j) =
      p * p' * dot u u' + p * q' * dot u w' + q * p' * dot w u' + q * q' * dot w w' := by
  unfold dot; ring

/-- The regular square with the given vertices: centre `(v₀ + v₂)/(2C)`, frame `(v₀ − v₁)/K`, `(v₁ − v₂)/K`. -/
noncomputable def sqOfVerts {C K : ℝ} {v : Fin 4 → Vec3} (h : VertData C K v) : RegSquare where
  c := fun j => (1 / (2 * C)) * v 0 j + (1 / (2 * C)) * v 2 j
  e₁ := fun j => (1 / K) * v 0 j + (-1 / K) * v 1 j
  e₂ := fun j => (1 / K) * v 1 j + (-1 / K) * v 2 j
  hc := by
    rw [dot2, dot_comm' (v 2) (v 0), h.d00, h.d22, h.d02]
    have := h.hC.ne'; field_simp; ring
  h₁ := by
    rw [dot2, dot_comm' (v 1) (v 0), h.d00, h.d11, h.d01]
    have := h.hK.ne'; field_simp; linear_combination (-1) * h.hK2
  h₂ := by
    rw [dot2, dot_comm' (v 2) (v 1), h.d11, h.d22, h.d12]
    have := h.hK.ne'; field_simp; linear_combination (-1) * h.hK2
  hc₁ := by
    rw [dot2, dot_comm' (v 2) (v 0), dot_comm' (v 2) (v 1), h.d00, h.d01, h.d02, h.d12]
    have := h.hK.ne'; have := h.hC.ne'; field_simp; ring
  hc₂ := by
    rw [dot2, dot_comm' (v 2) (v 1), h.d01, h.d02, h.d12, h.d22]
    have := h.hK.ne'; have := h.hC.ne'; field_simp; ring
  h₁₂ := by
    rw [dot2, h.d01, h.d02, h.d11, h.d12]
    have := h.hK.ne'; field_simp; ring

/-- The vertices of `sqOfVerts` at parameters with `t = C q`, `s = (K/2) q`, `q = √(1 + s²)`. -/
lemma vert_sqOfVerts {C K : ℝ} {v : Fin 4 → Vec3} (h : VertData C K v) {s t : ℝ}
    (_hq : 0 < √(1 + s ^ 2)) (ht : t = C * √(1 + s ^ 2)) (hs : s = K / 2 * √(1 + s ^ 2)) (k : Fin 4) :
    vert s t (sqOfVerts h) k = v k := by
  have hK := h.hK.ne'; have hC := h.hC.ne'
  have h3 := h.h3
  funext j
  have key : vert s t (sqOfVerts h) k j = C * ((1 / (2 * C)) * v 0 j + (1 / (2 * C)) * v 2 j)
      + K / 2 * (sgn₁ k * ((1 / K) * v 0 j + (-1 / K) * v 1 j)
        + sgn₂ k * ((1 / K) * v 1 j + (-1 / K) * v 2 j)) := by
    unfold vert sqOfVerts
    simp only
    conv_lhs => rw [ht]; arg 1; arg 2; rw [hs]
    field_simp
  rw [key]
  fin_cases k
  · simp [sgn₁, sgn₂]; field_simp; ring
  · simp [sgn₁, sgn₂]; field_simp; ring
  · simp [sgn₁, sgn₂]; field_simp; ring
  · simp [sgn₁, sgn₂, h3]; field_simp; ring

/-- The (scaled) edge normals of `sqOfVerts` as combinations of the vertices. -/
noncomputable def Mg (C K : ℝ) (v : Fin 4 → Vec3) (k : Fin 4) : Vec3 :=
  match k with
  | 0 => fun j => K ^ 2 * (v 0 j + v 2 j) + 4 * C ^ 2 * (v 0 j - v 1 j)
  | 1 => fun j => K ^ 2 * (v 0 j + v 2 j) - 4 * C ^ 2 * (v 0 j - v 1 j)
  | 2 => fun j => K ^ 2 * (v 0 j + v 2 j) + 4 * C ^ 2 * (v 1 j - v 2 j)
  | 3 => fun j => K ^ 2 * (v 0 j + v 2 j) - 4 * C ^ 2 * (v 1 j - v 2 j)

/-- Interior points of `sqOfVerts` are on the positive side of every `Mg k`. -/
lemma pos_Mg {C K : ℝ} {v : Fin 4 → Vec3} (h : VertData C K v) {s t q : ℝ} (hq : 0 < q)
    (ht : t = C * q) (hs : s = K / 2 * q) {x : Vec3} (hx : x ∈ (sqOfVerts h).interior s t) (k : Fin 4) :
    0 < dot (Mg C K v k) x := by
  have hK := h.hK; have hC := h.hC
  have hx' : ∀ m, 0 < dot ((sqOfVerts h).normal s t m) x := hx
  have hf : 0 < q / (4 * C * K) := by positivity
  have key : ∀ m, dot ((sqOfVerts h).normal s t m) x = q / (4 * C * K) * dot (Mg C K v m) x := by
    intro m
    have hK' := hK.ne'; have hC' := hC.ne'
    match m with
    | 0 => simp only [normal_0, sqOfVerts, Mg, ht, hs, dot]; field_simp; ring
    | 1 => simp only [normal_1, sqOfVerts, Mg, ht, hs, dot]; field_simp; ring
    | 2 => simp only [normal_2, sqOfVerts, Mg, ht, hs, dot]; field_simp; ring
    | 3 => simp only [normal_3, sqOfVerts, Mg, ht, hs, dot]; field_simp; ring
  have := hx' k
  rw [key] at this
  exact pos_of_mul_pos_right this hf.le

/-! ### The candidate -/

lemma a_eq : a = √2 * (tau / 2) := by
  unfold a; rw [div_eq_iff sqrt2_ne]; linear_combination (-tau / 2) * sqrt2_sq
lemma b_eq : b = √tau := rfl
lemma c_eq : c = √2 * ((2 - tau) / 2) := by unfold c; ring
lemma d_eq : d = √2 * ((2 - 3 * tau) / 2) := by unfold d; ring
lemma e_eq : e = √tau * ((2 - 3 * tau) * (1 + tau)) := by
  unfold e; rw [div_eq_iff sqrtTau_ne]
  linear_combination (-(2 - 3 * tau) * (1 + tau)) * sqrtTau_sq + (-(2 - 3 * tau)) * tau_sq

/-- `t / √(1 + s²) = cos R` at the parameters of `R`. -/
lemma tOf_div {R : ℝ} (h0 : 0 < R) (h1 : R < π / 2) : tOf R / √(1 + sOf R ^ 2) = cos R := by
  have h := circumradius_sOf_tOf h0 h1
  unfold circumradius at h
  have hq : 0 < √(1 + sOf R ^ 2) := sqrt_pos.2 (by positivity)
  have hle : tOf R / √(1 + sOf R ^ 2) ≤ 1 := by
    rw [div_le_one hq]
    have : tOf R ≤ 1 := cos_le_one _
    have : (1 : ℝ) ≤ √(1 + sOf R ^ 2) := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + sOf R ^ 2 by nlinarith [sq_nonneg (sOf R)])
      rwa [Real.sqrt_one] at this
    linarith
  have hge : -1 ≤ tOf R / √(1 + sOf R ^ 2) := by
    have := div_pos (tOf_pos R) hq; linarith
  have := congrArg cos h
  rwa [cos_arccos hge hle] at this

noncomputable def qR : ℝ := √(1 + sOf Rstar ^ 2)
noncomputable def CR : ℝ := cos Rstar
noncomputable def KR : ℝ := √2 * sin Rstar

lemma qR_pos : 0 < qR := sqrt_pos.2 (by positivity)
lemma CR_pos : 0 < CR := cos_pos_of_mem_Ioo ⟨by linarith [Rstar_pos, pi_pos], Rstar_lt_pi_div_two⟩
lemma KR_pos : 0 < KR := by
  unfold KR
  have := sin_pos_of_pos_of_lt_pi Rstar_pos (by linarith [Rstar_lt_pi_div_two, pi_pos])
  have : (0 : ℝ) < √2 := sqrt_pos.2 (by norm_num)
  positivity
lemma cosR_sq : CR ^ 2 = 2 * tau - 1 := cos_Rstar_sq_tau
lemma KR_sq : KR ^ 2 = 4 - 4 * tau := by
  unfold KR; rw [mul_pow, sqrt2_sq, sin_sq, cos_Rstar_sq_tau]; ring
lemma KR_sq' : KR ^ 2 = 2 * (1 - CR ^ 2) := by rw [KR_sq, cosR_sq]; ring
lemma tR_eq : tOf Rstar = CR * qR := by
  have := tOf_div Rstar_pos Rstar_lt_pi_div_two
  unfold CR qR; rw [← this]; field_simp [qR_pos.ne']
lemma sR_eq : sOf Rstar = KR / 2 * qR := by
  have hc := CR_pos
  rw [sOf_eq, tR_eq, tan_eq_sin_div_cos]
  unfold KR CR at *
  have h2 : √2 ≠ 0 := sqrt2_ne
  field_simp
  rw [sqrt2_sq]

lemma candVerts_v3 (q : Fin 4) :
    candVerts q 3 = fun j => candVerts q 0 j + candVerts q 2 j - candVerts q 1 j := by
  funext j
  fin_cases q <;> fin_cases j <;> simp [candVerts, Cand.flip, V0, a_eq, c_eq, d_eq] <;> ring

lemma candData (q : Fin 4) : VertData CR KR (candVerts q) where
  hC := CR_pos
  hK := KR_pos
  hK2 := KR_sq'
  d00 := candVerts_unit q 0
  d11 := candVerts_unit q 1
  d22 := candVerts_unit q 2
  d01 := (candVerts_adj q).1
  d12 := (candVerts_adj q).2.1
  d02 := (candVerts_diag q).1
  h3 := candVerts_v3 q

/-- The candidate squares. -/
noncomputable def Qc (q : Fin 4) : RegSquare := sqOfVerts (candData q)

lemma Qc_vert (q k : Fin 4) : vert (sOf Rstar) (tOf Rstar) (Qc q) k = candVerts q k :=
  vert_sqOfVerts (candData q) qR_pos tR_eq sR_eq k

/-- The scaled edge normals of the candidate squares. -/
noncomputable def Mc (q k : Fin 4) : Vec3 := Mg CR KR (candVerts q) k

lemma Qc_pos (q k : Fin 4) {x : Vec3} (hx : x ∈ (Qc q).interior (sOf Rstar) (tOf Rstar)) :
    0 < dot (Mc q k) x :=
  pos_Mg (candData q) qR_pos tR_eq sR_eq hx k

lemma Mc_sum_01 (j : Fin 3) : Mc 0 2 j + Mc 1 2 j = 0 := by
  fin_cases j
  · simp [Mc, Mg, cosR_sq, KR_sq, candVerts, Cand.flip, V0, a_eq, b_eq, c_eq, d_eq, e_eq]
    linear_combination (4*√2) * tau_sq
  · simp [Mc, Mg, cosR_sq, KR_sq, candVerts, Cand.flip, V0, a_eq, b_eq, c_eq, d_eq, e_eq]
    linear_combination (0) * tau_sq
  · simp [Mc, Mg, cosR_sq, KR_sq, candVerts, Cand.flip, V0, a_eq, b_eq, c_eq, d_eq, e_eq]
    linear_combination (0) * tau_sq

lemma disj_01 (x : Vec3) (hA : x ∈ (Qc 0).interior (sOf Rstar) (tOf Rstar))
    (hB : x ∈ (Qc 1).interior (sOf Rstar) (tOf Rstar)) : False := by
  have p1 := Qc_pos 0 2 hA
  have p2 := Qc_pos 1 2 hB
  have h0 := Mc_sum_01 0; have h1 := Mc_sum_01 1; have h2 := Mc_sum_01 2
  have : dot (Mc 0 2) x + dot (Mc 1 2) x = 0 := by
    unfold dot; linear_combination (x 0) * h0 + (x 1) * h1 + (x 2) * h2
  linarith

lemma Mc_sum_02 (j : Fin 3) : Mc 0 1 j + Mc 2 1 j = 0 := by
  fin_cases j
  · simp [Mc, Mg, cosR_sq, KR_sq, candVerts, Cand.flip, V0, a_eq, b_eq, c_eq, d_eq, e_eq]
    linear_combination (0) * tau_sq
  · simp [Mc, Mg, cosR_sq, KR_sq, candVerts, Cand.flip, V0, a_eq, b_eq, c_eq, d_eq, e_eq]
    linear_combination (12*√tau*tau - 8*√tau) * tau_sq
  · simp [Mc, Mg, cosR_sq, KR_sq, candVerts, Cand.flip, V0, a_eq, b_eq, c_eq, d_eq, e_eq]
    linear_combination (0) * tau_sq

lemma disj_02 (x : Vec3) (hA : x ∈ (Qc 0).interior (sOf Rstar) (tOf Rstar))
    (hB : x ∈ (Qc 2).interior (sOf Rstar) (tOf Rstar)) : False := by
  have p1 := Qc_pos 0 1 hA
  have p2 := Qc_pos 2 1 hB
  have h0 := Mc_sum_02 0; have h1 := Mc_sum_02 1; have h2 := Mc_sum_02 2
  have : dot (Mc 0 1) x + dot (Mc 2 1) x = 0 := by
    unfold dot; linear_combination (x 0) * h0 + (x 1) * h1 + (x 2) * h2
  linarith

lemma Mc_sum_03 (j : Fin 3) : Mc 0 3 j + Mc 3 3 j = 0 := by
  fin_cases j
  · simp [Mc, Mg, cosR_sq, KR_sq, candVerts, Cand.flip, V0, a_eq, b_eq, c_eq, d_eq, e_eq]
    linear_combination (0) * tau_sq
  · simp [Mc, Mg, cosR_sq, KR_sq, candVerts, Cand.flip, V0, a_eq, b_eq, c_eq, d_eq, e_eq]
    linear_combination (0) * tau_sq
  · simp [Mc, Mg, cosR_sq, KR_sq, candVerts, Cand.flip, V0, a_eq, b_eq, c_eq, d_eq, e_eq]
    linear_combination (4*√2) * tau_sq

lemma disj_03 (x : Vec3) (hA : x ∈ (Qc 0).interior (sOf Rstar) (tOf Rstar))
    (hB : x ∈ (Qc 3).interior (sOf Rstar) (tOf Rstar)) : False := by
  have p1 := Qc_pos 0 3 hA
  have p2 := Qc_pos 3 3 hB
  have h0 := Mc_sum_03 0; have h1 := Mc_sum_03 1; have h2 := Mc_sum_03 2
  have : dot (Mc 0 3) x + dot (Mc 3 3) x = 0 := by
    unfold dot; linear_combination (x 0) * h0 + (x 1) * h1 + (x 2) * h2
  linarith

lemma Mc_sum_12 (j : Fin 3) : Mc 1 3 j + Mc 2 3 j = 0 := by
  fin_cases j
  · simp [Mc, Mg, cosR_sq, KR_sq, candVerts, Cand.flip, V0, a_eq, b_eq, c_eq, d_eq, e_eq]
    linear_combination (0) * tau_sq
  · simp [Mc, Mg, cosR_sq, KR_sq, candVerts, Cand.flip, V0, a_eq, b_eq, c_eq, d_eq, e_eq]
    linear_combination (0) * tau_sq
  · simp [Mc, Mg, cosR_sq, KR_sq, candVerts, Cand.flip, V0, a_eq, b_eq, c_eq, d_eq, e_eq]
    linear_combination (-4*√2) * tau_sq

lemma disj_12 (x : Vec3) (hA : x ∈ (Qc 1).interior (sOf Rstar) (tOf Rstar))
    (hB : x ∈ (Qc 2).interior (sOf Rstar) (tOf Rstar)) : False := by
  have p1 := Qc_pos 1 3 hA
  have p2 := Qc_pos 2 3 hB
  have h0 := Mc_sum_12 0; have h1 := Mc_sum_12 1; have h2 := Mc_sum_12 2
  have : dot (Mc 1 3) x + dot (Mc 2 3) x = 0 := by
    unfold dot; linear_combination (x 0) * h0 + (x 1) * h1 + (x 2) * h2
  linarith

lemma Mc_sum_13 (j : Fin 3) : Mc 1 1 j + Mc 3 1 j = 0 := by
  fin_cases j
  · simp [Mc, Mg, cosR_sq, KR_sq, candVerts, Cand.flip, V0, a_eq, b_eq, c_eq, d_eq, e_eq]
    linear_combination (0) * tau_sq
  · simp [Mc, Mg, cosR_sq, KR_sq, candVerts, Cand.flip, V0, a_eq, b_eq, c_eq, d_eq, e_eq]
    linear_combination (-12*√tau*tau + 8*√tau) * tau_sq
  · simp [Mc, Mg, cosR_sq, KR_sq, candVerts, Cand.flip, V0, a_eq, b_eq, c_eq, d_eq, e_eq]
    linear_combination (0) * tau_sq

lemma disj_13 (x : Vec3) (hA : x ∈ (Qc 1).interior (sOf Rstar) (tOf Rstar))
    (hB : x ∈ (Qc 3).interior (sOf Rstar) (tOf Rstar)) : False := by
  have p1 := Qc_pos 1 1 hA
  have p2 := Qc_pos 3 1 hB
  have h0 := Mc_sum_13 0; have h1 := Mc_sum_13 1; have h2 := Mc_sum_13 2
  have : dot (Mc 1 1) x + dot (Mc 3 1) x = 0 := by
    unfold dot; linear_combination (x 0) * h0 + (x 1) * h1 + (x 2) * h2
  linarith

lemma Mc_sum_23 (j : Fin 3) : Mc 2 2 j + Mc 3 2 j = 0 := by
  fin_cases j
  · simp [Mc, Mg, cosR_sq, KR_sq, candVerts, Cand.flip, V0, a_eq, b_eq, c_eq, d_eq, e_eq]
    linear_combination (-4*√2) * tau_sq
  · simp [Mc, Mg, cosR_sq, KR_sq, candVerts, Cand.flip, V0, a_eq, b_eq, c_eq, d_eq, e_eq]
    linear_combination (0) * tau_sq
  · simp [Mc, Mg, cosR_sq, KR_sq, candVerts, Cand.flip, V0, a_eq, b_eq, c_eq, d_eq, e_eq]
    linear_combination (0) * tau_sq

lemma disj_23 (x : Vec3) (hA : x ∈ (Qc 2).interior (sOf Rstar) (tOf Rstar))
    (hB : x ∈ (Qc 3).interior (sOf Rstar) (tOf Rstar)) : False := by
  have p1 := Qc_pos 2 2 hA
  have p2 := Qc_pos 3 2 hB
  have h0 := Mc_sum_23 0; have h1 := Mc_sum_23 1; have h2 := Mc_sum_23 2
  have : dot (Mc 2 2) x + dot (Mc 3 2) x = 0 := by
    unfold dot; linear_combination (x 0) * h0 + (x 1) * h1 + (x 2) * h2
  linarith

/-- **The candidate is a packing at `R*`.** -/
theorem candidate_packing : Packing4At Rstar Qc := by
  intro i j hij x hi hj
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact disj_01 x hi hj
  · exact disj_02 x hi hj
  · exact disj_03 x hi hj
  · exact disj_01 x hj hi
  · exact absurd rfl hij
  · exact disj_12 x hi hj
  · exact disj_13 x hi hj
  · exact disj_02 x hj hi
  · exact disj_12 x hj hi
  · exact absurd rfl hij
  · exact disj_23 x hi hj
  · exact disj_03 x hj hi
  · exact disj_13 x hj hi
  · exact disj_23 x hj hi
  · exact absurd rfl hij

/-- **Existence** (the former field `exists_` of `ExactFacts`). -/
theorem candidate_exists : CandidateExists :=
  ⟨Qc, candidate_packing, Qc_vert⟩

end FourSqExact
