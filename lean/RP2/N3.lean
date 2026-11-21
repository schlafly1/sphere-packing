/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RP², N = 3.

* `rp2_n3_sharp_bound`: `θ ≤ 90°` (from N = 2 by restriction), attained by three octants of the
  octahedron (a fan: three triangles with a common RP² vertex).
* `rp2_n3_pairwise`: every pair of an optimal RP² 3-packing is in the N = 2 position, and
  conversely (`rp2_of_pairwise_quarters`).
* `pinwheel`: an optimal RP² 3-packing in which no two triangles share an RP² vertex
  (`pinwheel_no_shared_vertex`).  So "every optimal 3-packing is a fan" is false.  The example:
  `T₁ = {f₀, f₁, f₂}`, `T₂ = C T₁`, `T₃ = C² T₁`, `C(x, y, z) = (z, x, y)`, with
  `f₀ = (-12, -3, 4)/13`, `f₁ = (57, -20, 156)/√27985`, `f₂ = (-388, 2100, 411)/(13 √27985)`.
  Every pair is of the mixed type (A for one, B for the other) with its own pair of great circles.
-/
module

public import RP2.N4
public meta import RP2.N4

@[expose] public section

namespace SphereTriangles

open SphericalTriangle N8

namespace RP2

/-- **RP², N = 3 sharp bound.** -/
theorem rp2_n3_sharp_bound :
    (∀ c : ℝ, ∀ _ : RP2Packing 3 c, 0 ≤ c) ∧ Nonempty (RP2Packing 3 0) :=
  ⟨fun _ P => rp2_cos_nonneg_of_two_le (by norm_num) P,
   ⟨n4Octahedron.restrict (fun i => Fin.castSucc i) (Fin.castSucc_injective 3)⟩⟩

/-- **RP², N = 3, pairwise structure** (the N = 2 classification applied to each pair). -/
theorem rp2_n3_pairwise (P : RP2Packing 3 0) (i j : Fin 3) (hij : i ≠ j) :
    ∃ u w : Vec3, dot u u = 1 ∧ dot w w = 1 ∧ dot u w = 0 ∧
      InQuarter (P.triangles i) u w ∧ InQuarter (neg (P.triangles j)) u (-w) ∧
      QuarterType (P.triangles i) u w ∧ QuarterType (neg (P.triangles j)) u (-w) :=
  rp2_pairwise_classification P i j hij

/-! ### The pinwheel -/

noncomputable section

def sP : ℝ := Real.sqrt 27985

lemma sP_sq : sP ^ 2 = 27985 := Real.sq_sqrt (by norm_num)
lemma sP_pos : 0 < sP := Real.sqrt_pos.2 (by norm_num)

/-- Scales of the three vertices. -/
def pl : Fin 3 → ℝ := ![13, sP, 13 * sP]

lemma pl_pos (k : Fin 3) : 0 < pl k := by
  fin_cases k
  · simp [pl]
  · simpa [pl] using sP_pos
  · simpa [pl] using mul_pos (by norm_num : (0 : ℝ) < 13) sP_pos

lemma pl_sq (k : Fin 3) : pl k ^ 2 = ![169, 27985, 4729465] k := by
  fin_cases k
  · simp [pl]; norm_num
  · simpa [pl] using sP_sq
  · simp [pl, mul_pow, sP_sq]; norm_num

/-- Integer vertex directions: triangle `i`, vertex `k`. -/
def pw : Fin 3 → Fin 3 → Vec3 :=
  ![![![-12, -3, 4], ![57, -20, 156], ![-388, 2100, 411]],
    ![![4, -12, -3], ![156, 57, -20], ![411, -388, 2100]],
    ![![-3, 4, -12], ![-20, 156, 57], ![2100, 411, -388]]]

lemma pw_dot (i : Fin 3) (k l : Fin 3) :
    dot (pw i k) (pw i l) = if k = l then ![169, 27985, 4729465] k else 0 := by
  fin_cases i <;> fin_cases k <;> fin_cases l <;> norm_num [pw, dot]

lemma pw_det (i : Fin 3) : det3 (pw i 0) (pw i 1) (pw i 2) = 4729465 := by
  fin_cases i <;> norm_num [pw, det3, dot, cross]

lemma det3_smul (a b c : ℝ) (x y z : Vec3) :
    det3 (a • x) (b • y) (c • z) = a * b * c * det3 x y z := by
  unfold det3 dot cross; simp; ring

/-- Pinwheel triangle `i`. -/
def pinT (i : Fin 3) : SphericalTriangle where
  v k := (pl k)⁻¹ • pw i k
  unit_vertices k := by
    rw [dot_smul_left', dot_smul_right', pw_dot, if_pos (rfl : k = k), ← pl_sq k]
    have := (pl_pos k).ne'
    field_simp
  pos_oriented := by
    rw [det3_smul, pw_det]
    have h0 := pl_pos 0; have h1 := pl_pos 1; have h2 := pl_pos 2
    positivity

lemma pinT_equilateral (i : Fin 3) : (pinT i).IsEquilateralWithEdgeCos 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [pinT, dot_smul_left', dot_smul_right', pw_dot] <;> simp

lemma pin_nonneg (i : Fin 3) (n : Vec3) (h : ∀ k, 0 ≤ dot n (pw i k)) :
    ∀ k, 0 ≤ dot n ((pinT i).v k) := fun k => by
  show 0 ≤ dot n ((pl k)⁻¹ • pw i k)
  rw [dot_smul_right']; exact mul_nonneg (inv_nonneg.2 (pl_pos k).le) (h k)

lemma pin_nonpos (i : Fin 3) (n : Vec3) (h : ∀ k, dot n (pw i k) ≤ 0) :
    ∀ k, dot n ((pinT i).v k) ≤ 0 := fun k => by
  show dot n ((pl k)⁻¹ • pw i k) ≤ 0
  rw [dot_smul_right']; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (pl_pos k).le) (h k)

lemma neg_side {T : SphericalTriangle} {n : Vec3} (h : ∀ k, 0 ≤ dot n (T.v k)) :
    ∀ k, dot n ((neg T).v k) ≤ 0 := by
  intro k; fin_cases k
  · show dot n (-T.v 0) ≤ 0; rw [dot_neg_right]; linarith [h 0]
  · show dot n (-T.v 2) ≤ 0; rw [dot_neg_right]; linarith [h 2]
  · show dot n (-T.v 1) ≤ 0; rw [dot_neg_right]; linarith [h 1]

/-- Separation certificate: `n` weakly separates triangle `i` from triangle `j`. -/
lemma pin_sep (i j : Fin 3) (n : Vec3) (hn : dot n n ≠ 0)
    (hi : ∀ k, 0 ≤ dot n (pw i k)) (hj : ∀ k, dot n (pw j k) ≤ 0) :
    DisjointInteriors (pinT i) (pinT j) :=
  disjoint_of_weak_sep _ _ n hn (pin_nonneg i n hi) (pin_nonpos j n hj)

lemma pin_sep_neg (i j : Fin 3) (n : Vec3) (hn : dot n n ≠ 0)
    (hi : ∀ k, 0 ≤ dot n (pw i k)) (hj : ∀ k, 0 ≤ dot n (pw j k)) :
    DisjointInteriors (pinT i) (neg (pinT j)) :=
  disjoint_of_weak_sep _ _ n hn (pin_nonneg i n hi) (neg_side (pin_nonneg j n hj))

/-- **The pinwheel**: an optimal RP² 3-packing. -/
def pinwheel : RP2Packing 3 0 where
  triangles := pinT
  equilateral := pinT_equilateral
  disjoint i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact pin_sep 0 1 ![-4, 12, 3] (by norm_num [dot])
        (by intro k; fin_cases k <;> norm_num [pw, dot]) (by intro k; fin_cases k <;> norm_num [pw, dot])
    · exact pin_sep 0 2 ![-12, -3, 4] (by norm_num [dot])
        (by intro k; fin_cases k <;> norm_num [pw, dot]) (by intro k; fin_cases k <;> norm_num [pw, dot])
    · exact pin_sep 1 0 ![4, -12, -3] (by norm_num [dot])
        (by intro k; fin_cases k <;> norm_num [pw, dot]) (by intro k; fin_cases k <;> norm_num [pw, dot])
    · exact absurd rfl hij
    · exact pin_sep 1 2 ![3, -4, 12] (by norm_num [dot])
        (by intro k; fin_cases k <;> norm_num [pw, dot]) (by intro k; fin_cases k <;> norm_num [pw, dot])
    · exact pin_sep 2 0 ![12, 3, -4] (by norm_num [dot])
        (by intro k; fin_cases k <;> norm_num [pw, dot]) (by intro k; fin_cases k <;> norm_num [pw, dot])
    · exact pin_sep 2 1 ![-3, 4, -12] (by norm_num [dot])
        (by intro k; fin_cases k <;> norm_num [pw, dot]) (by intro k; fin_cases k <;> norm_num [pw, dot])
    · exact absurd rfl hij
  disjoint_neg i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact pin_sep_neg 0 1 ![57, -20, 156] (by norm_num [dot])
        (by intro k; fin_cases k <;> norm_num [pw, dot]) (by intro k; fin_cases k <;> norm_num [pw, dot])
    · exact pin_sep_neg 0 2 ![-20, 156, 57] (by norm_num [dot])
        (by intro k; fin_cases k <;> norm_num [pw, dot]) (by intro k; fin_cases k <;> norm_num [pw, dot])
    · exact pin_sep_neg 1 0 ![57, -20, 156] (by norm_num [dot])
        (by intro k; fin_cases k <;> norm_num [pw, dot]) (by intro k; fin_cases k <;> norm_num [pw, dot])
    · exact absurd rfl hij
    · exact pin_sep_neg 1 2 ![156, 57, -20] (by norm_num [dot])
        (by intro k; fin_cases k <;> norm_num [pw, dot]) (by intro k; fin_cases k <;> norm_num [pw, dot])
    · exact pin_sep_neg 2 0 ![-20, 156, 57] (by norm_num [dot])
        (by intro k; fin_cases k <;> norm_num [pw, dot]) (by intro k; fin_cases k <;> norm_num [pw, dot])
    · exact pin_sep_neg 2 1 ![156, 57, -20] (by norm_num [dot])
        (by intro k; fin_cases k <;> norm_num [pw, dot]) (by intro k; fin_cases k <;> norm_num [pw, dot])
    · exact absurd rfl hij

/-- Squared inner products between vertices of different pinwheel triangles. -/
lemma pin_dot_sq (i j k l : Fin 3) :
    dot ((pinT i).v k) ((pinT j).v l) ^ 2 =
      dot (pw i k) (pw j l) ^ 2 / (pl k ^ 2 * pl l ^ 2) := by
  show dot ((pl k)⁻¹ • pw i k) ((pl l)⁻¹ • pw j l) ^ 2 = _
  rw [dot_smul_left', dot_smul_right']
  have := (pl_pos k).ne'; have := (pl_pos l).ne'
  field_simp

/-- **No two pinwheel triangles share an RP² vertex**: `⟨v, w⟩² < 1` for vertices of different
    triangles, so `v ≠ ±w`. -/
theorem pinwheel_no_shared_vertex (i j : Fin 3) (hij : i ≠ j) (k l : Fin 3) :
    dot ((pinwheel.triangles i).v k) ((pinwheel.triangles j).v l) ^ 2 < 1 := by
  show dot ((pinT i).v k) ((pinT j).v l) ^ 2 < 1
  rw [pin_dot_sq, pl_sq, pl_sq, div_lt_one (by
    have := pl_sq k; have := pl_sq l
    fin_cases k <;> fin_cases l <;> norm_num)]
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
    fin_cases k <;> fin_cases l <;> norm_num [pw, dot]

lemma ne_of_dot_sq_lt {v w : Vec3} (hv : dot v v = 1) (h : dot v w ^ 2 < 1) : v ≠ w ∧ v ≠ -w := by
  constructor
  · rintro rfl; rw [hv] at h; norm_num at h
  · rintro rfl; rw [dot_neg_neg] at hv; rw [dot_neg_left, hv] at h; norm_num at h

/-- In particular no RP² vertex is common to two (let alone three) pinwheel triangles. -/
theorem pinwheel_not_fan (i j : Fin 3) (hij : i ≠ j) (k l : Fin 3) :
    (pinwheel.triangles i).v k ≠ (pinwheel.triangles j).v l ∧
      (pinwheel.triangles i).v k ≠ -(pinwheel.triangles j).v l :=
  ne_of_dot_sq_lt ((pinwheel.triangles i).unit_vertices k) (pinwheel_no_shared_vertex i j hij k l)

end

end RP2

end SphereTriangles
