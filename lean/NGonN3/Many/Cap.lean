/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Packings of `N` congruent regular spherical `n`-gons: the inscribed-cap bound.

A regular `n`-gon of circumradius `R ∈ (0, π/2)` contains its inscribed open cap, of angular
radius `r` with `tan r = tan R · cos(π/n)`. In terms of `g = cos² R + sin² R cos²(π/n)` the cap
is `{x : ⟨c, x⟩ > 0, ⟨c, x⟩² g > cos² R}`. Two `n`-gons with disjoint interiors therefore have
centers with `(1 + ⟨c, c'⟩) g ≤ 2 cos² R` (the normalized midpoint of the centers would lie in
both caps). Summing over four centers gives `tan² R cos²(π/n) ≤ 2`; five or six centers always
contain a pair with `⟨c, c'⟩ ≥ 0`, which gives `tan² R cos²(π/n) ≤ 1`.
-/
module

public import NGonN3.FrameMap
public meta import NGonN3.FrameMap
public import NGonN3.Separation
public meta import NGonN3.Separation
public import SphereTriangles.SquaresN5
public meta import SphereTriangles.SquaresN5

@[expose] public section

namespace NGonN3

noncomputable section

open Real

/-- A packing of `N` congruent regular spherical `n`-gons of circumradius `R`: their open
interiors are pairwise disjoint. -/
structure NGonPacking (n N : ℕ) (R : ℝ) where
  poly : Fin N → RegularNGon n R
  disjoint : ∀ i j, i ≠ j → DisjointInteriors (poly i) (poly j)

/-- `g = cos² R + sin² R cos²(π/n) = |nvec|²`. -/
def gcap (n : ℕ) (R : ℝ) : ℝ := cos R ^ 2 + sin R ^ 2 * cn n ^ 2

lemma gcap_pos {n : ℕ} (_hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2) : 0 < gcap n R := by
  unfold gcap; have := (trig_pos hR0 hR1).2; positivity

namespace RegularNGon

variable {n : ℕ} {R : ℝ} (P : RegularNGon n R)

/-- **Inscribed cap.** A unit vector `x` with `⟨c, x⟩ > 0` and `⟨c, x⟩² g > cos² R` lies in the
open `n`-gon. -/
lemma mem_openInterior_of_cap (hn : 3 ≤ n) (hR0 : 0 < R) (hR1 : R < π / 2) {x : Vec3}
    (hx : x ∈ UnitSphere) (hpos : 0 < dot P.center x)
    (hcap : cos R ^ 2 < dot P.center x ^ 2 * gcap n R) : x ∈ P.openInterior := by
  refine ⟨hx, fun k => ?_⟩
  obtain ⟨hs, hc⟩ := trig_pos hR0 hR1
  have hcn := cn_pos hn
  set G := P.frame
  set y := G.tr x with hy
  have hxy : x = G.act y := (G.act_tr x).symm
  have hyy : dot y y = 1 := by rw [hy, G.tr_dot]; exact hx
  have hy2 : y 2 = dot P.center x := by
    rw [hy]; simp [Frame.tr, RegularNGon.center, G]
  rw [P.normal_eq, dot_smul_left, hxy, Frame.act_dot]
  apply mul_pos (lam_pos hn hR0 hR1)
  set α := dot P.center x
  have hyy' : y 0 ^ 2 + y 1 ^ 2 = 1 - α ^ 2 := by
    rw [← hy2]; simp only [dot] at hyy; nlinarith
  set s := cos (phi n k) * y 0 + sin (phi n k) * y 1 with hsdef
  have hs2 : s ^ 2 ≤ 1 - α ^ 2 := by
    rw [← hyy']
    have := sin_sq_add_cos_sq (phi n k)
    nlinarith [sq_nonneg (sin (phi n k) * y 0 - cos (phi n k) * y 1)]
  have hdot : dot (nvec n R k) y = sin R * cn n * α - cos R * s := by
    simp only [dot, nvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    rw [hy2, hsdef]; ring
  rw [hdot]
  have hA : 0 < sin R * cn n * α := by positivity
  unfold gcap at hcap
  have hB : (cos R * s) ^ 2 < (sin R * cn n * α) ^ 2 := by
    have : cos R ^ 2 * s ^ 2 ≤ cos R ^ 2 * (1 - α ^ 2) :=
      mul_le_mul_of_nonneg_left hs2 (by positivity)
    nlinarith
  by_contra hle
  have hle' : sin R * cn n * α ≤ cos R * s := by linarith
  nlinarith [mul_le_mul hle' hle' hA.le (by linarith)]

end RegularNGon

/-- **Center bound.** Two `n`-gons with disjoint interiors have centers with
`(1 + ⟨c, c'⟩) g ≤ 2 cos² R`. -/
theorem center_dot_bound {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    {P Q : RegularNGon n R} (h : DisjointInteriors P Q) :
    (1 + dot P.center Q.center) * gcap n R ≤ 2 * cos R ^ 2 := by
  by_contra hlt
  push Not at hlt
  have hg := gcap_pos hn hR0 hR1
  have hc := (trig_pos hR0 hR1).2
  set d := dot P.center Q.center with hd
  have hd1 : 0 < 1 + d := by
    by_contra h'; push Not at h'
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h' hg.le]
  set m := P.center + Q.center with hm
  have hmm : dot m m = 2 + 2 * d := by
    rw [hm, dot_add_left, dot_add_right, dot_add_right, P.center_unit, Q.center_unit,
      dot_comm Q.center P.center]; ring
  have hmpos : 0 < dot m m := by rw [hmm]; linarith
  have hPm : dot P.center m = 1 + d := by rw [hm, dot_add_right, P.center_unit]
  have hQm : dot Q.center m = 1 + d := by
    rw [hm, dot_add_right, Q.center_unit, dot_comm Q.center P.center]; ring
  clear_value m
  set x := (Real.sqrt (dot m m))⁻¹ • m with hx
  have hxu : x ∈ UnitSphere := normalize_unit m hmpos
  have hsq : 0 < Real.sqrt (dot m m) := Real.sqrt_pos.mpr hmpos
  have hss : Real.sqrt (dot m m) ^ 2 = 2 + 2 * d := by rw [Real.sq_sqrt hmpos.le, hmm]
  have hPx : dot P.center x = (Real.sqrt (dot m m))⁻¹ * (1 + d) := by
    rw [hx, dot_smul_right, hPm]
  have hQx : dot Q.center x = (Real.sqrt (dot m m))⁻¹ * (1 + d) := by
    rw [hx, dot_smul_right, hQm]
  have hval : ((Real.sqrt (dot m m))⁻¹ * (1 + d)) ^ 2 = (1 + d) / 2 := by
    rw [mul_pow, inv_pow, hss]; field_simp
  have hpos : 0 < (Real.sqrt (dot m m))⁻¹ * (1 + d) := by positivity
  have hcap : cos R ^ 2 < ((Real.sqrt (dot m m))⁻¹ * (1 + d)) ^ 2 * gcap n R := by
    rw [hval]; nlinarith
  have h1 := P.mem_openInterior_of_cap hn hR0 hR1 hxu (hPx ▸ hpos) (hPx ▸ hcap)
  have h2 := Q.mem_openInterior_of_cap hn hR0 hR1 hxu (hQx ▸ hpos) (hQx ▸ hcap)
  exact Set.disjoint_left.mp h h1 h2

/-- From `sin² R cos²(π/n) ≤ K cos² R` to `R ≤ arctan(√K / cos(π/n))`. -/
lemma le_arctan_of_sq {n : ℕ} (hn : 3 ≤ n) {R K : ℝ} (hK : 0 ≤ K) (hR0 : 0 < R)
    (hR1 : R < π / 2) (h : sin R ^ 2 * cn n ^ 2 ≤ K * cos R ^ 2) :
    R ≤ Real.arctan (Real.sqrt K / Real.cos (π / n)) := by
  obtain ⟨hs, hc⟩ := trig_pos hR0 hR1
  have hcn := cn_pos hn
  have htan : Real.tan R ≤ Real.sqrt K / cn n := by
    rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hc hcn]
    have h1 : (sin R * cn n) ^ 2 ≤ (Real.sqrt K * cos R) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hK]; linarith
    by_contra hlt
    push Not at hlt
    have h0 : 0 ≤ Real.sqrt K * cos R := by positivity
    nlinarith [mul_lt_mul'' hlt hlt h0 h0]
  calc R = Real.arctan (Real.tan R) := (Real.arctan_tan (by linarith) hR1).symm
    _ ≤ Real.arctan (Real.sqrt K / Real.cos (π / n)) := Real.arctan_strictMono.monotone htan

/-- **Four `n`-gons.** `R ≤ arctan(√2 / cos(π/n))`. -/
theorem four_ngon_bound {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (pk : NGonPacking n 4 R) : R ≤ Real.arctan (Real.sqrt 2 / Real.cos (π / n)) := by
  apply le_arctan_of_sq hn (by norm_num) hR0 hR1
  have hb : ∀ i j : Fin 4, i ≠ j →
      (1 + dot (pk.poly i).center (pk.poly j).center) * gcap n R ≤ 2 * cos R ^ 2 :=
    fun i j hij => center_dot_bound hn hR0 hR1 (pk.disjoint i j hij)
  set c : Fin 4 → Vec3 := fun i => (pk.poly i).center with hcdef
  have hu : ∀ i, dot (c i) (c i) = 1 := fun i => (pk.poly i).center_unit
  have hsum : 0 ≤ dot (c 0 + c 1 + c 2 + c 3) (c 0 + c 1 + c 2 + c 3) := dot_self_nonneg _
  have hexp : dot (c 0 + c 1 + c 2 + c 3) (c 0 + c 1 + c 2 + c 3) =
      dot (c 0) (c 0) + dot (c 1) (c 1) + dot (c 2) (c 2) + dot (c 3) (c 3) +
      2 * (dot (c 0) (c 1) + dot (c 0) (c 2) + dot (c 0) (c 3) + dot (c 1) (c 2) +
        dot (c 1) (c 3) + dot (c 2) (c 3)) := by
    simp only [dot, Pi.add_apply]; ring
  rw [hexp, hu, hu, hu, hu] at hsum
  have h01 := hb 0 1 (by decide); have h02 := hb 0 2 (by decide)
  have h03 := hb 0 3 (by decide); have h12 := hb 1 2 (by decide)
  have h13 := hb 1 3 (by decide); have h23 := hb 2 3 (by decide)
  have hg := gcap_pos hn hR0 hR1
  have : 4 * gcap n R ≤ 12 * cos R ^ 2 := by
    have := mul_le_mul_of_nonneg_right
      (show (4 : ℝ) ≤ (1 + dot (c 0) (c 1)) + (1 + dot (c 0) (c 2)) + (1 + dot (c 0) (c 3)) +
        (1 + dot (c 1) (c 2)) + (1 + dot (c 1) (c 3)) + (1 + dot (c 2) (c 3)) by linarith) hg.le
    nlinarith
  unfold gcap at this
  linarith

/-- Bridge to the `SphereTriangles` dot product (the same formula). -/
lemma dot_eq_st (u v : Vec3) : dot u v = SphereTriangles.dot u v := rfl

/-- Some two of five unit vectors have nonnegative inner product. -/
lemma exists_pair_nonneg_five (c : Fin 5 → Vec3) (hu : ∀ i, dot (c i) (c i) = 1) :
    ∃ i j, i ≠ j ∧ 0 ≤ dot (c i) (c j) := by
  by_contra h
  push Not at h
  exact SphereTriangles.SquaresN5.no_five_pairwise_neg c (fun i => hu i)
    h

/-- **Five `n`-gons.** `R ≤ arctan(1 / cos(π/n))` (written `√1`). -/
theorem five_ngon_bound {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (pk : NGonPacking n 5 R) : R ≤ Real.arctan (1 / Real.cos (π / n)) := by
  have h := le_arctan_of_sq (K := 1) hn (by norm_num) hR0 hR1 ?_
  · rwa [Real.sqrt_one] at h
  obtain ⟨i, j, hij, h0⟩ := exists_pair_nonneg_five (fun i => (pk.poly i).center)
    (fun i => (pk.poly i).center_unit)
  have hb := center_dot_bound hn hR0 hR1 (pk.disjoint i j hij)
  have hg := gcap_pos hn hR0 hR1
  have : gcap n R ≤ 2 * cos R ^ 2 := by nlinarith
  unfold gcap at this; linarith

/-- **Six `n`-gons.** `R ≤ arctan(1 / cos(π/n))`. -/
theorem six_ngon_bound {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2)
    (pk : NGonPacking n 6 R) : R ≤ Real.arctan (1 / Real.cos (π / n)) :=
  five_ngon_bound hn hR0 hR1
    ⟨fun i => pk.poly (Fin.castSucc i), fun _ _ hij =>
      pk.disjoint _ _ (fun h => hij (Fin.castSucc_injective _ h))⟩

end

end NGonN3
