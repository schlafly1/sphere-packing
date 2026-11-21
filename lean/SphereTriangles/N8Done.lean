/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Lower equatorial quarters, once the four upper octants are present.
-/
module

public import SphereTriangles.N8ClassThm
public meta import SphereTriangles.N8ClassThm


@[expose] public section

namespace SphereTriangles

open SphericalTriangle

noncomputable section

namespace N8

lemma closed_e2_z {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (he : ∃ k, T.v k = basisVec 2) {x : Vec3} (hx : x ∈ closedCone T) : 0 ≤ x 2 := by
  obtain ⟨k, hk⟩ := he
  rw [mem_closedCone_iff hT] at hx
  have h := hx k
  rw [hk] at h
  simpa [basis_coord] using h

lemma lower_vertex_z (P : EightTrianglePacking 0) (i0 i1 i2 i3 i : Fin 8)
    (h0 : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (h1 : HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0))
    (h2 : HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1))
    (h3 : HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0))
    (hne0 : i ≠ i0) (hne1 : i ≠ i1) (hne2 : i ≠ i2) (hne3 : i ≠ i3) (k : Fin 3) :
    ((P.triangles i).v k) 2 ≤ 0 := by
  let T := P.triangles i
  let s : Vec3 := T.v 0 + T.v 1 + T.v 2
  have hstep : ∀ ε : ℝ, 0 < ε → (T.v k + ε • s) 2 ≤ 0 := by
    intro ε hε
    exact other_open_z_nonpos P i0 i1 i2 i3 i h0 h1 h2 h3 hne0 hne1 hne2 hne3
      (vertex_add_smul_mem_openCone T k hε)
  have hlin : ∀ ε : ℝ, 0 < ε → (T.v k) 2 + ε * s 2 ≤ 0 := by
    intro ε hε
    have h := hstep ε hε
    have hs : (T.v k + ε • s) 2 = (T.v k) 2 + ε * s 2 := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  exact le_zero_of_forall_eps hlin

/-- Five distinct unit vectors in the equator. -/
def eqCand (i : Fin 5) : Vec3 :=
  match i with
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![(3 : ℝ) / 5, 4 / 5, 0]
  | 3 => ![(4 : ℝ) / 5, 3 / 5, 0]
  | 4 => ![(5 : ℝ) / 13, 12 / 13, 0]

lemma eqCand_unit (i : Fin 5) : dot (eqCand i) (eqCand i) = 1 := by
  fin_cases i <;> simp [eqCand, dot, Matrix.vecHead, Matrix.vecTail] <;> norm_num

lemma eqCand_z (i : Fin 5) : (eqCand i) 2 = 0 := by
  fin_cases i <;> simp [eqCand]

lemma eqCand_ne : ∀ i j : Fin 5, i ≠ j → eqCand i ≠ eqCand j := by
  intro i j hij h
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h1
  · exact hij rfl
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · exact hij rfl
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · exact hij rfl
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · norm_num [eqCand] at h0
  · exact hij rfl

lemma card_compl4 {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Finset.univ.filter (fun i : Fin 8 => i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d)).card = 4 := by
  have hS : ({a, b, c, d} : Finset (Fin 8)).card = 4 := by
    have ha : a ∉ ({b, c, d} : Finset _) := by
      simp [Finset.mem_insert, Finset.mem_singleton, hab, hac, had]
    have hb : b ∉ ({c, d} : Finset _) := by
      simp [Finset.mem_insert, Finset.mem_singleton, hbc, hbd]
    have hc : c ∉ ({d} : Finset _) := by
      simp [Finset.mem_singleton, hcd]
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
      Finset.card_insert_of_notMem hc, Finset.card_singleton]
  have hdiff : ((Finset.univ : Finset (Fin 8)) \ ({a, b, c, d} : Finset (Fin 8))).card =
      (Finset.univ : Finset (Fin 8)).card - ({a, b, c, d} : Finset (Fin 8)).card := by
    simpa [Finset.inter_univ] using
      Finset.card_sdiff (t := (Finset.univ : Finset (Fin 8))) (s := ({a, b, c, d} : Finset (Fin 8)))
  have hfil : Finset.univ.filter (fun i : Fin 8 => i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d) =
      Finset.univ \ ({a, b, c, d} : Finset (Fin 8)) := by
    ext i
    simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  rw [hfil, hdiff, hS]
  simp

lemma upper_idx_ne_01 (P : EightTrianglePacking 0) {i0 i1 : Fin 8}
    (h0 : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (h1 : HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0)) : i0 ≠ i1 := by
  intro h
  subst h
  obtain ⟨k, hk⟩ := h0.2.1
  rcases h1.1 k with hv | hv | hv
  · have := congr_fun (hk.symm.trans hv) 0; simp [basisVec] at this
  · have := congr_fun (hk.symm.trans hv) 0; simp [basisVec] at this
  · have := congr_fun (hk.symm.trans hv) 0; simp [basisVec, negBasis] at this
    norm_num at this

lemma upper_idx_ne_02 (P : EightTrianglePacking 0) {i0 i2 : Fin 8}
    (h0 : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (h2 : HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1)) : i0 ≠ i2 := by
  intro h
  subst h
  obtain ⟨k, hk⟩ := h0.2.1
  rcases h2.1 k with hv | hv | hv
  · have := congr_fun (hk.symm.trans hv) 0; simp [basisVec] at this
  · have := congr_fun (hk.symm.trans hv) 0; simp [basisVec, negBasis] at this
    norm_num at this
  · have := congr_fun (hk.symm.trans hv) 0; simp [basisVec, negBasis] at this

lemma upper_idx_ne_03 (P : EightTrianglePacking 0) {i0 i3 : Fin 8}
    (h0 : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (h3 : HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0)) : i0 ≠ i3 := by
  intro h
  subst h
  obtain ⟨k, hk⟩ := h0.2.2.1
  rcases h3.1 k with hv | hv | hv
  · have := congr_fun (hk.symm.trans hv) 1; simp [basisVec] at this
  · have := congr_fun (hk.symm.trans hv) 1; simp [basisVec, negBasis] at this
    norm_num at this
  · have := congr_fun (hk.symm.trans hv) 1; simp [basisVec] at this

lemma upper_idx_ne_12 (P : EightTrianglePacking 0) {i1 i2 : Fin 8}
    (h1 : HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0))
    (h2 : HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1)) : i1 ≠ i2 := by
  intro h
  subst h
  obtain ⟨k, hk⟩ := h1.2.2.1
  rcases h2.1 k with hv | hv | hv
  · have := congr_fun (hk.symm.trans hv) 1; simp [basisVec] at this
  · have := congr_fun (hk.symm.trans hv) 1; simp [basisVec, negBasis] at this
  · have := congr_fun (hk.symm.trans hv) 1; simp [basisVec, negBasis] at this
    norm_num at this

lemma upper_idx_ne_13 (P : EightTrianglePacking 0) {i1 i3 : Fin 8}
    (h1 : HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0))
    (h3 : HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0)) : i1 ≠ i3 := by
  intro h
  subst h
  obtain ⟨k, hk⟩ := h1.2.2.1
  rcases h3.1 k with hv | hv | hv
  · have := congr_fun (hk.symm.trans hv) 1; simp [basisVec] at this
  · have := congr_fun (hk.symm.trans hv) 1; simp [basisVec, negBasis] at this
    norm_num at this
  · have := congr_fun (hk.symm.trans hv) 1; simp [basisVec] at this

lemma upper_idx_ne_23 (P : EightTrianglePacking 0) {i2 i3 : Fin 8}
    (h2 : HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1))
    (h3 : HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0)) : i2 ≠ i3 := by
  intro h
  subst h
  obtain ⟨k, hk⟩ := h2.2.2.1
  rcases h3.1 k with hv | hv | hv
  · have := congr_fun (hk.symm.trans hv) 0; simp [basisVec, negBasis] at this
  · have := congr_fun (hk.symm.trans hv) 0; simp [basisVec, negBasis] at this
  · have := congr_fun (hk.symm.trans hv) 0; simp [basisVec, negBasis] at this
    norm_num at this

lemma equatorial_in_lower (P : EightTrianglePacking 0) (i0 i1 i2 i3 : Fin 8)
    (h0 : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (h1 : HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0))
    (h2 : HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1))
    (h3 : HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0))
    {y : Vec3} (hy2 : y 2 = 0) (hyu : dot y y = 1) :
    ∃ j, j ≠ i0 ∧ j ≠ i1 ∧ j ≠ i2 ∧ j ≠ i3 ∧ y ∈ closedCone (P.triangles j) := by
  let p : ℕ → Vec3 := fun n => fun t => y t + (1 / ((n : ℝ) + 1)) * (negBasis 2) t
  have hpz : ∀ n, (p n) 2 < 0 := by
    intro n
    have : (p n) 2 = y 2 + (1 / ((n : ℝ) + 1)) * (negBasis 2) 2 := by
      simp [p, Pi.add_apply]
    rw [this, hy2]
    have hn : (negBasis 2) 2 = -1 := by simp [negBasis, basisVec]
    rw [hn]
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hnot (n) (i) (he : ∃ k, (P.triangles i).v k = basisVec 2) :
      p n ∉ closedCone (P.triangles i) := by
    intro h
    have hz := closed_e2_z (P.equilateral i) he h
    linarith [hpz n, hz]
  choose f hf using fun n => closedCone_cover P (p n)
  obtain ⟨j, hj⟩ := pigeon8 f
  have hmem : ∀ N, ∃ n, N ≤ n ∧ p n ∈ closedCone (P.triangles j) := by
    intro N
    obtain ⟨n, hn, hn'⟩ := hj N
    exact ⟨n, hn, by simpa [hn'] using hf n⟩
  have hne0 : j ≠ i0 := by
    intro h
    obtain ⟨n, _, hn⟩ := hmem 0
    have hn' : p n ∈ closedCone (P.triangles i0) := by simpa [h] using hn
    exact hnot n i0 h0.2.2.2 hn'
  have hne1 : j ≠ i1 := by
    intro h
    obtain ⟨n, _, hn⟩ := hmem 0
    have hn' : p n ∈ closedCone (P.triangles i1) := by simpa [h] using hn
    exact hnot n i1 h1.2.1 hn'
  have hne2 : j ≠ i2 := by
    intro h
    obtain ⟨n, _, hn⟩ := hmem 0
    have hn' : p n ∈ closedCone (P.triangles i2) := by simpa [h] using hn
    exact hnot n i2 h2.2.1 hn'
  have hne3 : j ≠ i3 := by
    intro h
    obtain ⟨n, _, hn⟩ := hmem 0
    have hn' : p n ∈ closedCone (P.triangles i3) := by simpa [h] using hn
    exact hnot n i3 h3.2.1 hn'
  have hycone : y ∈ closedCone (P.triangles j) := by
    rw [mem_closedCone_iff (P.equilateral j)]
    intro k
    apply nonneg_of_arbitrarily_small (dot ((P.triangles j).v k) y)
      (dot ((P.triangles j).v k) (negBasis 2))
    intro N
    obtain ⟨n, hn, hpn⟩ := hmem N
    rw [mem_closedCone_iff (P.equilateral j)] at hpn
    refine ⟨n, hn, ?_⟩
    have hd := hpn k
    have hdot : dot ((P.triangles j).v k) (p n) =
        dot ((P.triangles j).v k) y +
          (1 / ((n : ℝ) + 1)) * dot ((P.triangles j).v k) (negBasis 2) := by
      simp only [p, dot, Pi.add_apply]
      ring
    exact hdot ▸ hd
  exact ⟨j, hne0, hne1, hne2, hne3, hycone⟩

lemma dot_self_scale (c : ℝ) (v : Vec3) :
    dot (fun t => c * v t) (fun t => c * v t) = c * c * dot v v := by
  simp only [dot]
  ring

lemma atMostOne_eq_vertex {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (hz : ∀ k, (T.v k) 2 ≤ 0)
    (hone : ∀ i j : Fin 3, i ≠ j → (T.v i) 2 = 0 → (T.v j) 2 ≠ 0)
    {x : Vec3} (hx : x ∈ closedCone T) (hunit : dot x x = 1) (hx2 : x 2 = 0) :
    ∃ k, (T.v k) 2 = 0 ∧ x = T.v k := by
  rw [mem_closedCone_iff hT] at hx
  have hrec := coords_recompose hT x
  have hzcomp : x 2 = dot (T.v 0) x * (T.v 0) 2 + dot (T.v 1) x * (T.v 1) 2 +
      dot (T.v 2) x * (T.v 2) 2 := by
    simpa using congr_fun hrec 2
  have hterm (k : Fin 3) : dot (T.v k) x * (T.v k) 2 ≤ 0 := by
    have hdot : 0 ≤ dot (T.v k) x := hx k
    nlinarith [hz k]
  have hz0 : dot (T.v 0) x * (T.v 0) 2 = 0 := by
    nlinarith [hterm 0, hterm 1, hterm 2, hzcomp, hx2]
  have hz1 : dot (T.v 1) x * (T.v 1) 2 = 0 := by
    nlinarith [hterm 0, hterm 1, hterm 2, hzcomp, hx2]
  have hz2 : dot (T.v 2) x * (T.v 2) 2 = 0 := by
    nlinarith [hterm 0, hterm 1, hterm 2, hzcomp, hx2]
  have hkill (k : Fin 3) (hnz : (T.v k) 2 ≠ 0) : dot (T.v k) x = 0 := by
    rcases k with ⟨n, hn⟩
    interval_cases n
    · have e : (⟨0, hn⟩ : Fin 3) = 0 := Fin.ext (by simp)
      rw [e] at hnz
      have : (T.v 0) 2 ≠ 0 := hnz
      exact (mul_eq_zero.mp hz0).resolve_right this
    · have e : (⟨1, hn⟩ : Fin 3) = 1 := Fin.ext (by simp)
      rw [e] at hnz
      exact (mul_eq_zero.mp hz1).resolve_right hnz
    · have e : (⟨2, hn⟩ : Fin 3) = 2 := Fin.ext (by simp)
      rw [e] at hnz
      exact (mul_eq_zero.mp hz2).resolve_right hnz
  have hexists : ∃ k, (T.v k) 2 = 0 := by
    by_contra hnone
    push_neg at hnone
    have h0 := hkill 0 (hnone 0)
    have h1 := hkill 1 (hnone 1)
    have h2 := hkill 2 (hnone 2)
    have hx0 : x = 0 := by
      rw [hrec, h0, h1, h2]
      funext t
      simp
    have : dot x x = 0 := by simp [hx0, dot]
    linarith [hunit, this]
  by_cases h0 : (T.v 0) 2 = 0
  · have hd1 := hkill 1 (hone 0 1 (by decide) h0)
    have hd2 := hkill 2 (hone 0 2 (by decide) h0)
    have hxeq : x = fun t => dot (T.v 0) x * (T.v 0) t := by
      funext t
      have ht := congr_fun hrec t
      rw [ht, hd1, hd2]
      ring
    have hcoeff : dot (T.v 0) x = 1 := by
      have hxx : dot x x = dot (T.v 0) x * dot (T.v 0) x := by
        have h1 : dot x x = dot (fun t => dot (T.v 0) x * (T.v 0) t)
            (fun t => dot (T.v 0) x * (T.v 0) t) := by
          conv_lhs => rw [hxeq]
        rw [h1, dot_self_scale, T.unit_vertices 0]
        ring
      nlinarith [hunit, hxx, hx 0]
    refine ⟨0, h0, ?_⟩
    funext t
    have ht := congr_fun hxeq t
    rw [hcoeff] at ht
    simpa using ht
  · by_cases h1 : (T.v 1) 2 = 0
    · have hd0 := hkill 0 (hone 1 0 (by decide) h1)
      have hd2 := hkill 2 (hone 1 2 (by decide) h1)
      have hxeq : x = fun t => dot (T.v 1) x * (T.v 1) t := by
        funext t
        have ht := congr_fun hrec t
        rw [ht, hd0, hd2]
        ring
      have hcoeff : dot (T.v 1) x = 1 := by
        have hxx : dot x x = dot (T.v 1) x * dot (T.v 1) x := by
          have h1 : dot x x = dot (fun t => dot (T.v 1) x * (T.v 1) t)
              (fun t => dot (T.v 1) x * (T.v 1) t) := by
            conv_lhs => rw [hxeq]
          rw [h1, dot_self_scale, T.unit_vertices 1]
          ring
        nlinarith [hunit, hxx, hx 1]
      refine ⟨1, h1, ?_⟩
      funext t
      have ht := congr_fun hxeq t
      rw [hcoeff] at ht
      simpa using ht
    · have h2 : (T.v 2) 2 = 0 := by
        obtain ⟨k, hkz⟩ := hexists
        rcases k with ⟨n, hn⟩
        interval_cases n
        · have e : (⟨0, hn⟩ : Fin 3) = 0 := Fin.ext (by simp)
          exact absurd (by simpa [e] using hkz) h0
        · have e : (⟨1, hn⟩ : Fin 3) = 1 := Fin.ext (by simp)
          exact absurd (by simpa [e] using hkz) h1
        · have e : (⟨2, hn⟩ : Fin 3) = 2 := Fin.ext (by simp)
          simpa [e] using hkz
      have hd0 := hkill 0 (hone 2 0 (by decide) h2)
      have hd1 := hkill 1 (hone 2 1 (by decide) h2)
      have hxeq : x = fun t => dot (T.v 2) x * (T.v 2) t := by
        funext t
        have ht := congr_fun hrec t
        rw [ht, hd0, hd1]
        ring
      have hcoeff : dot (T.v 2) x = 1 := by
        have hxx : dot x x = dot (T.v 2) x * dot (T.v 2) x := by
          have h1 : dot x x = dot (fun t => dot (T.v 2) x * (T.v 2) t)
              (fun t => dot (T.v 2) x * (T.v 2) t) := by
            conv_lhs => rw [hxeq]
          rw [h1, dot_self_scale, T.unit_vertices 2]
          ring
        nlinarith [hunit, hxx, hx 2]
      refine ⟨2, h2, ?_⟩
      funext t
      have ht := congr_fun hxeq t
      rw [hcoeff] at ht
      simpa using ht

lemma exists_double_equatorial (P : EightTrianglePacking 0) (i0 i1 i2 i3 : Fin 8)
    (h0 : HasVertices (P.triangles i0) (basisVec 0) (basisVec 1) (basisVec 2))
    (h1 : HasVertices (P.triangles i1) (basisVec 2) (basisVec 1) (negBasis 0))
    (h2 : HasVertices (P.triangles i2) (basisVec 2) (negBasis 0) (negBasis 1))
    (h3 : HasVertices (P.triangles i3) (basisVec 2) (negBasis 1) (basisVec 0)) :
    ∃ j, j ≠ i0 ∧ j ≠ i1 ∧ j ≠ i2 ∧ j ≠ i3 ∧
      ∃ a b : Fin 3, a ≠ b ∧ ((P.triangles j).v a) 2 = 0 ∧ ((P.triangles j).v b) 2 = 0 := by
  by_contra hno
  push_neg at hno
  have h01 := upper_idx_ne_01 P h0 h1
  have h02 := upper_idx_ne_02 P h0 h2
  have h03 := upper_idx_ne_03 P h0 h3
  have h12 := upper_idx_ne_12 P h1 h2
  have h13 := upper_idx_ne_13 P h1 h3
  have h23 := upper_idx_ne_23 P h2 h3
  let bad := Finset.univ.filter (fun i : Fin 8 => i ≠ i0 ∧ i ≠ i1 ∧ i ≠ i2 ∧ i ≠ i3)
  have hcard : bad.card = 4 := card_compl4 h01 h02 h03 h12 h13 h23
  choose owner howner using fun i : Fin 5 =>
    equatorial_in_lower P i0 i1 i2 i3 h0 h1 h2 h3 (eqCand_z i) (eqCand_unit i)
  have hown_bad : ∀ i, owner i ∈ bad := by
    intro i
    obtain ⟨hne0, hne1, hne2, hne3, _⟩ := howner i
    simp [bad, hne0, hne1, hne2, hne3]
  have hlt : bad.card < Fintype.card (Fin 5) := by
    rw [hcard]
    simp
  obtain ⟨i, _, j, _, hij, hf⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ) hlt
      (by intro a _; exact hown_bad a)
  have hci := howner i
  have hcj := howner j
  rw [hf] at hci
  have hone : ∀ a b : Fin 3, a ≠ b → ((P.triangles (owner j)).v a) 2 = 0 →
      ((P.triangles (owner j)).v b) 2 ≠ 0 := by
    intro a b hab ha hb
    exact hno (owner j) hcj.1 hcj.2.1 hcj.2.2.1 hcj.2.2.2.1 a b hab ha hb
  have hzv : ∀ k, ((P.triangles (owner j)).v k) 2 ≤ 0 :=
    lower_vertex_z P i0 i1 i2 i3 (owner j) h0 h1 h2 h3 hcj.1 hcj.2.1 hcj.2.2.1 hcj.2.2.2.1
  have hi_eq := atMostOne_eq_vertex (P.equilateral (owner j)) hzv hone hci.2.2.2.2
      (eqCand_unit i) (eqCand_z i)
  have hj_eq := atMostOne_eq_vertex (P.equilateral (owner j)) hzv hone hcj.2.2.2.2
      (eqCand_unit j) (eqCand_z j)
  obtain ⟨ki, _, hxi⟩ := hi_eq
  obtain ⟨kj, _, hxj⟩ := hj_eq
  have huniq : ki = kj := by
    by_contra hne
    exact hone ki kj hne (by rw [← hxi, eqCand_z]) (by rw [← hxj, eqCand_z])
  have : eqCand i = eqCand j := by rw [hxi, huniq, hxj]
  exact eqCand_ne i j hij this

lemma cross_xy (f g : Vec3) (hf : f 2 = 0) (hg : g 2 = 0) :
    cross f g = ![0, 0, f 0 * g 1 - f 1 * g 0] := by
  ext i
  fin_cases i <;> simp [cross, hf, hg, Matrix.vecHead, Matrix.vecTail]

lemma cross_xy_sq (f g : Vec3) (hf2 : f 2 = 0) (hg2 : g 2 = 0)
    (hfu : dot f f = 1) (hgu : dot g g = 1) (horth : dot f g = 0) :
    (f 0 * g 1 - f 1 * g 0) ^ 2 = 1 := by
  have hn := cross_norm_sq f g
  rw [hfu, hgu, horth] at hn
  have hc := cross_xy f g hf2 hg2
  have hdot : dot (cross f g) (cross f g) = (f 0 * g 1 - f 1 * g 0) ^ 2 := by
    rw [hc]
    simp [dot, Matrix.vecHead, Matrix.vecTail]
    ring
  nlinarith [hn, hdot]


lemma negE2_of_cross (v : Vec3) (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hv2 : v 2 = -1) :
    v = negBasis 2 := by
  ext i
  fin_cases i <;> simp [negBasis, basisVec, hv0, hv1, hv2]

lemma pair01_negE2 {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (hz : (T.v 2) 2 ≤ 0) (h0 : (T.v 0) 2 = 0) (h1 : (T.v 1) 2 = 0) :
    T.v 2 = negBasis 2 := by
  have hv := cross_octant_01 hT
  have hd := cross_xy_sq (T.v 0) (T.v 1) h0 h1 (T.unit_vertices 0) (T.unit_vertices 1)
    (orth_off hT (by decide : (0 : Fin 3) ≠ 1))
  have hc := cross_xy (T.v 0) (T.v 1) h0 h1
  have hz2 : (T.v 2) 2 = (T.v 0) 0 * (T.v 1) 1 - (T.v 0) 1 * (T.v 1) 0 := by
    have hcz := congr_fun hc 2
    have hvz := congr_fun hv 2
    rw [hvz] at hcz
    simpa [Matrix.vecHead, Matrix.vecTail] using hcz
  have hpm : (T.v 2) 2 = 1 ∨ (T.v 2) 2 = -1 := by
    have hsq : ((T.v 2) 2) ^ 2 = 1 := by
      rw [hz2]; exact hd
    have hfac : ((T.v 2) 2) ^ 2 - 1 = ((T.v 2) 2 - 1) * ((T.v 2) 2 + 1) := by ring
    have hzero : ((T.v 2) 2) ^ 2 - 1 = 0 := by linarith [hsq]
    rw [hfac] at hzero
    rcases mul_eq_zero.mp hzero with h | h
    · left; linarith
    · right; linarith
  have hval : (T.v 2) 2 = -1 := by
    rcases hpm with hp | hm
    · linarith [hz, hp]
    · exact hm
  have hxy0 : (T.v 2) 0 = 0 := by
    have hv0 := congr_fun hv 0
    have hc0 := congr_fun hc 0
    rw [hv0] at hc0
    simpa [Matrix.vecHead, Matrix.vecTail] using hc0
  have hxy1 : (T.v 2) 1 = 0 := by
    have hv1 := congr_fun hv 1
    have hc1 := congr_fun hc 1
    rw [hv1] at hc1
    simpa [Matrix.vecHead, Matrix.vecTail] using hc1
  exact negE2_of_cross (T.v 2) hxy0 hxy1 hval

/-- Cyclic relabeling `(v0,v1,v2) ↦ (v1,v2,v0)`. Determinant is unchanged. -/
def cycleTri (T : SphericalTriangle) : SphericalTriangle where
  v k := T.v (k + 1)
  unit_vertices k := T.unit_vertices (k + 1)
  pos_oriented := by
    rw [det3_cycle, det3_cycle]
    exact T.pos_oriented

lemma cycleTri_equilateral {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0) :
    (cycleTri T).IsEquilateralWithEdgeCos 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [cycleTri] using hT.2.1
  · simpa [cycleTri] using hT.2.2
  · simpa [cycleTri] using hT.1

lemma cycleTri_z (T : SphericalTriangle) (k : Fin 3) :
    (cycleTri T).v k 2 = T.v (k + 1) 2 := rfl

/-- Any equatorial pair forces the remaining vertex to be `-e₂`, by cycling onto `pair01_negE2`. -/
lemma any_pair_negE2 {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
    (hz : ∀ k, (T.v k) 2 ≤ 0) {a b : Fin 3} (hab : a ≠ b)
    (ha : (T.v a) 2 = 0) (hb : (T.v b) 2 = 0) :
    ∃ k, T.v k = negBasis 2 := by
  rcases a with ⟨va, hva⟩
  rcases b with ⟨vb, hvb⟩
  interval_cases va <;> interval_cases vb
  · exact False.elim (hab (Fin.ext (by rfl)))
  · -- a=0, b=1
    have ea : (⟨0, hva⟩ : Fin 3) = 0 := Fin.ext (by simp)
    have eb : (⟨1, hvb⟩ : Fin 3) = 1 := Fin.ext (by simp)
    rw [ea] at ha; rw [eb] at hb
    exact ⟨2, pair01_negE2 hT (hz 2) ha hb⟩
  · -- a=0, b=2: cycle twice, so new v0 = old v2, new v1 = old v0, new v2 = old v1
    have ea : (⟨0, hva⟩ : Fin 3) = 0 := Fin.ext (by simp)
    have eb : (⟨2, hvb⟩ : Fin 3) = 2 := Fin.ext (by simp)
    rw [ea] at ha; rw [eb] at hb
    let T2 := cycleTri (cycleTri T)
    have hT2 := cycleTri_equilateral (cycleTri_equilateral hT)
    have h0 : (T2.v 0) 2 = 0 := by simpa [T2, cycleTri] using hb
    have h1 : (T2.v 1) 2 = 0 := by simpa [T2, cycleTri] using ha
    have hz2 : (T2.v 2) 2 ≤ 0 := by simpa [T2, cycleTri] using hz 1
    have hv := pair01_negE2 hT2 hz2 h0 h1
    refine ⟨1, ?_⟩
    simpa [T2, cycleTri] using hv
  · -- a=1, b=0: same as (0,1) with the pair swapped; both z are 0
    have ea : (⟨1, hva⟩ : Fin 3) = 1 := Fin.ext (by simp)
    have eb : (⟨0, hvb⟩ : Fin 3) = 0 := Fin.ext (by simp)
    rw [ea] at ha; rw [eb] at hb
    exact ⟨2, pair01_negE2 hT (hz 2) hb ha⟩
  · exact False.elim (hab (Fin.ext (by rfl)))
  · -- a=1, b=2: one cycle, new v0 = old v1, new v1 = old v2, new v2 = old v0
    have ea : (⟨1, hva⟩ : Fin 3) = 1 := Fin.ext (by simp)
    have eb : (⟨2, hvb⟩ : Fin 3) = 2 := Fin.ext (by simp)
    rw [ea] at ha; rw [eb] at hb
    let T1 := cycleTri T
    have hT1 := cycleTri_equilateral hT
    have h0 : (T1.v 0) 2 = 0 := by simpa [T1, cycleTri] using ha
    have h1 : (T1.v 1) 2 = 0 := by simpa [T1, cycleTri] using hb
    have hz2 : (T1.v 2) 2 ≤ 0 := by simpa [T1, cycleTri] using hz 0
    have hv := pair01_negE2 hT1 hz2 h0 h1
    refine ⟨0, ?_⟩
    simpa [T1, cycleTri] using hv
  · -- a=2, b=0: one cycle the other way, same as cycle twice from (0,2) swapped
    have ea : (⟨2, hva⟩ : Fin 3) = 2 := Fin.ext (by simp)
    have eb : (⟨0, hvb⟩ : Fin 3) = 0 := Fin.ext (by simp)
    rw [ea] at ha; rw [eb] at hb
    let T2 := cycleTri (cycleTri T)
    have hT2 := cycleTri_equilateral (cycleTri_equilateral hT)
    have h0 : (T2.v 0) 2 = 0 := by simpa [T2, cycleTri] using ha
    have h1 : (T2.v 1) 2 = 0 := by simpa [T2, cycleTri] using hb
    have hz2 : (T2.v 2) 2 ≤ 0 := by simpa [T2, cycleTri] using hz 1
    have hv := pair01_negE2 hT2 hz2 h0 h1
    refine ⟨1, ?_⟩
    simpa [T2, cycleTri] using hv
  · -- a=2, b=1: one cycle, new v0=old v1 has z=0, new v1=old v2 has z=0
    have ea : (⟨2, hva⟩ : Fin 3) = 2 := Fin.ext (by simp)
    have eb : (⟨1, hvb⟩ : Fin 3) = 1 := Fin.ext (by simp)
    rw [ea] at ha; rw [eb] at hb
    let T1 := cycleTri T
    have hT1 := cycleTri_equilateral hT
    have h0 : (T1.v 0) 2 = 0 := by simpa [T1, cycleTri] using hb
    have h1 : (T1.v 1) 2 = 0 := by simpa [T1, cycleTri] using ha
    have hz2 : (T1.v 2) 2 ≤ 0 := by simpa [T1, cycleTri] using hz 0
    have hv := pair01_negE2 hT1 hz2 h0 h1
    refine ⟨0, ?_⟩
    simpa [T1, cycleTri] using hv
  · exact False.elim (hab (Fin.ext (by rfl)))

end N8

end

end SphereTriangles
