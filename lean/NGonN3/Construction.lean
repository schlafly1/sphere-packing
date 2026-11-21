/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The optimal configurations at `R = R*(n)`: the lune packings.

Write `p = nvec 0`, `q = nvec ⌊n/2⌋` (directions of the most-opposite pair of edge normals of the
standard `n`-gon) and `g = g0 n R*`. At `R*` we have `|p|² = |q|² = g` and `⟨p, q⟩ = g/2`.

* `Bax = (p × q)/g` is the common axis of the three meridians, `|Bax|² = 3/4`.
* `Rot` is the rotation by `120°` about `Bax`: `Rot p = q - p`, `Rot q = -p`.
* `Hf` is the half-turn about `p + q`: `Hf p = q`, `Hf q = p`.
* `Uv = (p, q - p, -q)`: normals of the three meridian half-planes, pairwise at `120°`, all
  orthogonal to `Bax`; `Rot (Uv j) = Uv (j+1)`.
* `modelPoly i b`: the `n`-gon in lune `i` (between the meridians with normals `Uv i` and
  `-Uv (i-1)`); `b = false` and `b = true` are its two possible corner positions (edge normals
  `(N₀, N_m) = λ(Uv i, -Uv (i-1))` resp. `λ(-Uv (i-1), Uv i)`).
* `modelPacking f`: one `n`-gon per lune, corners chosen by `f : Fin 3 → Bool`.
-/
module

public import NGonN3.FrameMap
public meta import NGonN3.FrameMap

@[expose] public section

namespace NGonN3

noncomputable section

open Real RegularNGon

variable {n : ℕ}

/-- `p = nvec 0` at `R*`. -/
def pp (n : ℕ) : Vec3 := nvec n (Rstar n) 0
/-- `q = nvec ⌊n/2⌋` at `R*`. -/
def qq (n : ℕ) : Vec3 := nvec n (Rstar n) (n / 2 : ℕ)
/-- `g = g0 n R*`. -/
def gg (n : ℕ) : ℝ := g0 n (Rstar n)

lemma gg_pos (hn : 3 ≤ n) : 0 < gg n := g0_pos (Rstar_pos hn) Rstar_lt

lemma pp_pp : dot (pp n) (pp n) = gg n := by
  unfold pp gg g0; rw [nvec_dot]; simp

lemma qq_qq : dot (qq n) (qq n) = gg n := by
  unfold qq gg g0; rw [nvec_dot]; simp

lemma pp_qq (hn : 3 ≤ n) : dot (pp n) (qq n) = gg n / 2 := by
  have h := two_gmin_Rstar hn
  unfold pp qq gg; rw [nvec_dot]
  unfold gmin mu at h
  simp only [Int.cast_natCast, sub_zero]
  linarith

lemma qq_pp (hn : 3 ≤ n) : dot (qq n) (pp n) = gg n / 2 := by rw [dot_comm]; exact pp_qq hn

lemma pp_ez : dot (pp n) ez = sin (Rstar n) * cn n := nvec_dot_ez _ _ _
lemma qq_ez : dot (qq n) ez = sin (Rstar n) * cn n := nvec_dot_ez _ _ _

lemma pq_indep' (hn : 3 ≤ n) : det3 (pp n) (qq n) (cross (pp n) (qq n)) ≠ 0 := pq_indep hn

/-! ### The axis and the rotation by `120°` -/

/-- The axis `B = (p × q)/g`. -/
def Bax (n : ℕ) : Vec3 := (gg n)⁻¹ • cross (pp n) (qq n)

lemma Bax_sq (hn : 3 ≤ n) : dot (Bax n) (Bax n) = 3 / 4 := by
  have hg := (gg_pos hn).ne'
  unfold Bax
  rw [dot_smul_left, dot_smul_right, cross_dot_self, pp_pp, qq_qq, pp_qq hn]
  field_simp; ring

lemma Bax_pp : dot (Bax n) (pp n) = 0 := by
  unfold Bax; rw [dot_smul_left, dot_comm, dot_cross_self_left, mul_zero]

lemma Bax_qq : dot (Bax n) (qq n) = 0 := by
  unfold Bax; rw [dot_smul_left, dot_comm, dot_cross_self_right, mul_zero]

lemma cross_Bax_pp (hn : 3 ≤ n) : cross (Bax n) (pp n) = qq n - (1 / 2 : ℝ) • pp n := by
  have hg := (gg_pos hn).ne'
  unfold Bax
  rw [cross_smul_left, cross_cross_left, pp_pp, qq_pp hn]
  funext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp

lemma cross_Bax_qq (hn : 3 ≤ n) : cross (Bax n) (qq n) = (1 / 2 : ℝ) • qq n - pp n := by
  have hg := (gg_pos hn).ne'
  unfold Bax
  rw [cross_smul_left, cross_cross_left, pp_qq hn, qq_qq]
  funext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp

/-- The rotation by `120°` about `Bax`. -/
def Rot (hn : 3 ≤ n) : Frame := rotFrame (Bax n) (Bax_sq hn)

lemma Rot_act (hn : 3 ≤ n) (x : Vec3) :
    (Rot hn).act x = (-1 / 2 : ℝ) • x + cross (Bax n) x + (2 * dot (Bax n) x) • Bax n :=
  rotFrame_act _ _ x

lemma Rot_pp (hn : 3 ≤ n) : (Rot hn).act (pp n) = qq n - pp n := by
  rw [Rot_act, cross_Bax_pp hn, Bax_pp]
  funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma Rot_qq (hn : 3 ≤ n) : (Rot hn).act (qq n) = -pp n := by
  rw [Rot_act, cross_Bax_qq hn, Bax_qq]
  funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma Rot_Bax (hn : 3 ≤ n) : (Rot hn).act (Bax n) = Bax n := by
  rw [Rot_act, cross_self, Bax_sq hn]
  funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring

/-- `Rot³ = id`. -/
lemma Rot3 (hn : 3 ≤ n) (z : Vec3) :
    (Rot hn).act ((Rot hn).act ((Rot hn).act z)) = z := by
  have h := frame_act_eq_of_pair ((Rot hn).comp ((Rot hn).comp (Rot hn))) frameId (pp n) (qq n)
    (pq_indep' hn)
    (by rw [Frame.act_comp, Frame.act_comp, act_frameId, Rot_pp, Frame.act_sub, Rot_qq, Rot_pp,
          show -pp n - (qq n - pp n) = -qq n by abel, Frame.act_neg, Rot_qq, neg_neg])
    (by rw [Frame.act_comp, Frame.act_comp, act_frameId, Rot_qq, Frame.act_neg, Rot_pp,
          Frame.act_neg, Frame.act_sub, Rot_qq, Rot_pp]; abel) z
  rw [Frame.act_comp, Frame.act_comp, act_frameId] at h
  exact h

/-! ### The half-turn -/

/-- The half-turn axis `w = p + q`. -/
def wv (n : ℕ) : Vec3 := pp n + qq n

/-- `c = 2/(3g)`. -/
def cH (n : ℕ) : ℝ := 2 / (3 * gg n)

lemma wv_pp (hn : 3 ≤ n) : dot (wv n) (pp n) = 3 / 2 * gg n := by
  unfold wv; rw [dot_add_left, pp_pp, qq_pp hn]; ring

lemma wv_qq (hn : 3 ≤ n) : dot (wv n) (qq n) = 3 / 2 * gg n := by
  unfold wv; rw [dot_add_left, qq_qq, pp_qq hn]; ring

lemma cH_wv (hn : 3 ≤ n) : cH n * dot (wv n) (wv n) = 2 := by
  have hg := (gg_pos hn).ne'
  unfold cH; rw [show dot (wv n) (wv n) = dot (wv n) (pp n) + dot (wv n) (qq n) by
    unfold wv; rw [dot_add_right], wv_pp hn, wv_qq hn]
  field_simp; norm_num

/-- The half-turn about `p + q`. -/
def Hf (hn : 3 ≤ n) : Frame := halfFrame (wv n) (cH n) (cH_wv hn)

lemma Hf_act (hn : 3 ≤ n) (x : Vec3) : (Hf hn).act x = (cH n * dot (wv n) x) • wv n - x :=
  halfFrame_act _ _ _ x

lemma Hf_pp (hn : 3 ≤ n) : (Hf hn).act (pp n) = qq n := by
  have hg := (gg_pos hn).ne'
  rw [Hf_act, wv_pp hn, show cH n * (3 / 2 * gg n) = 1 by unfold cH; field_simp, one_smul]
  unfold wv; abel

lemma Hf_qq (hn : 3 ≤ n) : (Hf hn).act (qq n) = pp n := by
  have hg := (gg_pos hn).ne'
  rw [Hf_act, wv_qq hn, show cH n * (3 / 2 * gg n) = 1 by unfold cH; field_simp, one_smul]
  unfold wv; abel

/-! ### Meridians and models -/

/-- Normals of the three meridian half-planes: `(p, q - p, -q)`. -/
def Uv (n : ℕ) : Fin 3 → Vec3 := ![pp n, qq n - pp n, -qq n]

lemma Rot_U (hn : 3 ≤ n) (j : Fin 3) : (Rot hn).act (Uv n j) = Uv n (j + 1) := by
  fin_cases j
  · simp [Uv, Rot_pp hn]
  · show (Rot hn).act (qq n - pp n) = -qq n
    rw [Frame.act_sub, Rot_qq, Rot_pp]; abel
  · show (Rot hn).act (-qq n) = pp n
    rw [Frame.act_neg, Rot_qq, neg_neg]

lemma Uv_dot_self (j : Fin 3) (hn : 3 ≤ n) : dot (Uv n j) (Uv n j) = gg n := by
  fin_cases j
  · exact pp_pp
  · show dot (qq n - pp n) (qq n - pp n) = gg n
    rw [dot_sub_left, dot_sub_right, dot_sub_right, qq_qq, pp_pp, qq_pp hn, pp_qq hn]; ring
  · show dot (-qq n) (-qq n) = gg n
    rw [dot_neg_left, dot_neg_right, neg_neg, qq_qq]

/-- The meridian normals are pairwise at `120°`. -/
lemma Uv_dot_ne (hn : 3 ≤ n) (i j : Fin 3) (hij : i ≠ j) : dot (Uv n i) (Uv n j) = -(gg n / 2) := by
  have h1 : dot (pp n) (qq n - pp n) = -(gg n / 2) := by
    rw [dot_sub_right, pp_qq hn, pp_pp]; ring
  have h2 : dot (pp n) (-qq n) = -(gg n / 2) := by rw [dot_neg_right, pp_qq hn]
  have h3 : dot (qq n - pp n) (-qq n) = -(gg n / 2) := by
    rw [dot_neg_right, dot_sub_left, qq_qq, pp_qq hn]; ring
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (simp only [Uv]; first
        | exact h1 | exact h2 | exact h3
        | (rw [dot_comm]; exact h1) | (rw [dot_comm]; exact h2) | (rw [dot_comm]; exact h3))

/-- All three meridians contain the axis `Bax`. -/
lemma Uv_dot_Bax (j : Fin 3) : dot (Uv n j) (Bax n) = 0 := by
  fin_cases j
  · simp only [Uv]; show dot (pp n) (Bax n) = 0; rw [dot_comm, Bax_pp]
  · show dot (qq n - pp n) (Bax n) = 0
    rw [dot_sub_left, dot_comm, Bax_qq, dot_comm, Bax_pp, sub_zero]
  · show dot (-qq n) (Bax n) = 0
    rw [dot_neg_left, dot_comm, Bax_qq, neg_zero]

lemma Uv_zero : Uv n 0 = pp n := rfl
lemma Uv_two : Uv n 2 = -qq n := rfl

/-- `Rot⁰, Rot¹, Rot²`. -/
def rotPow (hn : 3 ≤ n) : Fin 3 → Frame := ![frameId, Rot hn, (Rot hn).comp (Rot hn)]

lemma rotPow_U (hn : 3 ≤ n) (i j : Fin 3) : (rotPow hn i).act (Uv n j) = Uv n (j + i) := by
  fin_cases i
  · show frameId.act _ = _; rw [act_frameId]; simp
  · show (Rot hn).act _ = _; rw [Rot_U]; rfl
  · show ((Rot hn).comp (Rot hn)).act _ = _
    rw [Frame.act_comp, Rot_U, Rot_U, add_assoc]; rfl

lemma fin3_two_add (i : Fin 3) : 2 + i = i - 1 := by fin_cases i <;> rfl

/-- The frame of the `n`-gon in lune `i`, corner `b`. -/
def modelFrame (hn : 3 ≤ n) (i : Fin 3) (b : Bool) : Frame :=
  (rotPow hn i).comp (cond b (Hf hn) frameId)

/-- The `n`-gon in lune `i`, corner `b`. -/
def modelPoly (hn : 3 ≤ n) (i : Fin 3) (b : Bool) : RegularNGon n (Rstar n) := ⟨modelFrame hn i b⟩

lemma modelFrame_pp (hn : 3 ≤ n) (i : Fin 3) (b : Bool) :
    (modelFrame hn i b).act (pp n) = cond b (-Uv n (i - 1)) (Uv n i) := by
  unfold modelFrame; rw [Frame.act_comp]
  cases b
  · show (rotPow hn i).act (frameId.act (pp n)) = Uv n i
    rw [act_frameId, ← Uv_zero, rotPow_U, zero_add]
  · show (rotPow hn i).act ((Hf hn).act (pp n)) = -Uv n (i - 1)
    rw [Hf_pp, show qq n = -Uv n 2 by rw [Uv_two, neg_neg], Frame.act_neg, rotPow_U, fin3_two_add]

lemma modelFrame_qq (hn : 3 ≤ n) (i : Fin 3) (b : Bool) :
    (modelFrame hn i b).act (qq n) = cond b (Uv n i) (-Uv n (i - 1)) := by
  unfold modelFrame; rw [Frame.act_comp]
  cases b
  · show (rotPow hn i).act (frameId.act (qq n)) = -Uv n (i - 1)
    rw [act_frameId, show qq n = -Uv n 2 by rw [Uv_two, neg_neg], Frame.act_neg, rotPow_U,
      fin3_two_add]
  · show (rotPow hn i).act ((Hf hn).act (qq n)) = Uv n i
    rw [Hf_qq, ← Uv_zero, rotPow_U, zero_add]

lemma modelPoly_normal0 (hn : 3 ≤ n) (i : Fin 3) (b : Bool) :
    (modelPoly hn i b).normal 0 = lam n (Rstar n) • cond b (-Uv n (i - 1)) (Uv n i) := by
  rw [normal_eq]; exact congrArg _ (modelFrame_pp hn i b)

lemma modelPoly_normalm (hn : 3 ≤ n) (i : Fin 3) (b : Bool) :
    (modelPoly hn i b).normal (n / 2 : ℕ) = lam n (Rstar n) • cond b (Uv n i) (-Uv n (i - 1)) := by
  rw [normal_eq]; exact congrArg _ (modelFrame_qq hn i b)

/-- Every model `n`-gon in lune `i` has an edge with normal `λ Uv i`. -/
lemma modelPoly_edge_right (hn : 3 ≤ n) (i : Fin 3) (b : Bool) :
    ∃ a : ℤ, (modelPoly hn i b).normal a = lam n (Rstar n) • Uv n i := by
  cases b
  · exact ⟨0, modelPoly_normal0 hn i false⟩
  · exact ⟨(n / 2 : ℕ), modelPoly_normalm hn i true⟩

/-- Every model `n`-gon in lune `i` has an edge with normal `-λ Uv (i-1)`. -/
lemma modelPoly_edge_left (hn : 3 ≤ n) (i : Fin 3) (b : Bool) :
    ∃ a : ℤ, (modelPoly hn i b).normal a = lam n (Rstar n) • (-Uv n (i - 1)) := by
  cases b
  · exact ⟨(n / 2 : ℕ), modelPoly_normalm hn i false⟩
  · exact ⟨0, modelPoly_normal0 hn i true⟩

lemma modelPoly_disjoint_succ (hn : 3 ≤ n) (i : Fin 3) (b b' : Bool) :
    DisjointInteriors (modelPoly hn i b) (modelPoly hn (i + 1) b') := by
  obtain ⟨a, ha⟩ := modelPoly_edge_right hn i b
  obtain ⟨a', ha'⟩ := modelPoly_edge_left hn (i + 1) b'
  apply disjoint_of_antiparallel _ _ a a'
  rw [ha', ha, add_sub_cancel_right, smul_neg]

/-- The model packing with corners `f`. -/
def modelPacking (hn : 3 ≤ n) (f : Fin 3 → Bool) : ThreeNGonPacking n (Rstar n) where
  poly i := modelPoly hn i (f i)
  disjoint := by
    intro i j hij
    have : j = i + 1 ∨ i = j + 1 := by fin_cases i <;> fin_cases j <;> simp_all
    rcases this with rfl | rfl
    · exact modelPoly_disjoint_succ hn i _ _
    · exact Disjoint.symm (modelPoly_disjoint_succ hn j _ _)

lemma modelPacking_poly (hn : 3 ≤ n) (f : Fin 3 → Bool) (i : Fin 3) :
    (modelPacking hn f).poly i = modelPoly hn i (f i) := rfl

/-! ### The lune picture -/

/-- The closed lune `i`: between the meridian half-planes with normals `Uv i` and `-Uv (i-1)`;
its opening angle is `120°` (`⟨Uv i, -Uv (i-1)⟩ = g/2 = |Uv|²/2`). -/
def lune (n : ℕ) (i : Fin 3) : Set Vec3 :=
  {x | x ∈ UnitSphere ∧ 0 ≤ dot (Uv n i) x ∧ dot (Uv n (i - 1)) x ≤ 0}

lemma modelPoly_subset_lune (hn : 3 ≤ n) (i : Fin 3) (b : Bool) :
    (modelPoly hn i b).closedRegion ⊆ lune n i := by
  intro x hx
  have hl := lam_pos hn (Rstar_pos hn) Rstar_lt
  obtain ⟨a, ha⟩ := modelPoly_edge_right hn i b
  obtain ⟨a', ha'⟩ := modelPoly_edge_left hn i b
  have h1 := hx.2 a
  have h2 := hx.2 a'
  rw [ha, dot_smul_left] at h1
  rw [ha', dot_smul_left, dot_neg_left] at h2
  refine ⟨hx.1, ?_, ?_⟩
  · by_contra hc; push Not at hc; nlinarith
  · by_contra hc; push Not at hc; nlinarith

/-- Each model `n`-gon has an edge (two consecutive vertices) on each bounding meridian of its
lune. -/
lemma modelPoly_edges_on_meridians (hn : 3 ≤ n) (i : Fin 3) (b : Bool) :
    (∃ a : ℤ, dot (Uv n i) ((modelPoly hn i b).vertex a) = 0 ∧
        dot (Uv n i) ((modelPoly hn i b).vertex (a + 1)) = 0) ∧
      ∃ a : ℤ, dot (Uv n (i - 1)) ((modelPoly hn i b).vertex a) = 0 ∧
        dot (Uv n (i - 1)) ((modelPoly hn i b).vertex (a + 1)) = 0 := by
  have hl := (lam_pos hn (Rstar_pos hn) Rstar_lt).ne'
  obtain ⟨a, ha⟩ := modelPoly_edge_right hn i b
  obtain ⟨a', ha'⟩ := modelPoly_edge_left hn i b
  have e1 := ha; have e2 := ha'
  unfold RegularNGon.normal at e1 e2
  refine ⟨⟨a, ?_, ?_⟩, ⟨a', ?_, ?_⟩⟩
  · have := dot_cross_self_left ((modelPoly hn i b).vertex a) ((modelPoly hn i b).vertex (a + 1))
    rw [dot_comm, e1, dot_smul_left] at this
    exact (mul_eq_zero.mp this).resolve_left hl
  · have := dot_cross_self_right ((modelPoly hn i b).vertex a) ((modelPoly hn i b).vertex (a + 1))
    rw [dot_comm, e1, dot_smul_left] at this
    exact (mul_eq_zero.mp this).resolve_left hl
  · have := dot_cross_self_left ((modelPoly hn i b).vertex a') ((modelPoly hn i b).vertex (a' + 1))
    rw [dot_comm, e2, dot_smul_left, dot_neg_left] at this
    have := (mul_eq_zero.mp this).resolve_left hl
    linarith
  · have := dot_cross_self_right ((modelPoly hn i b).vertex a') ((modelPoly hn i b).vertex (a' + 1))
    rw [dot_comm, e2, dot_smul_left, dot_neg_left] at this
    have := (mul_eq_zero.mp this).resolve_left hl
    linarith

/-- **Attainment.** For every `n ≥ 3` there is a packing of three congruent regular spherical
`n`-gons of circumradius `R*(n)`. -/
theorem n3_packing_exists (hn : 3 ≤ n) : Nonempty (ThreeNGonPacking n (Rstar n)) :=
  ⟨modelPacking hn (fun _ => false)⟩

/-- **`R*` is the optimum.** `R*(n)` is the largest circumradius `R ∈ (0, π/2)` for which three
congruent regular spherical `n`-gons pack. -/
theorem n3_Rstar_isGreatest (hn : 3 ≤ n) :
    IsGreatest {R : ℝ | 0 < R ∧ R < π / 2 ∧ Nonempty (ThreeNGonPacking n R)} (Rstar n) :=
  ⟨⟨Rstar_pos hn, Rstar_lt, n3_packing_exists hn⟩,
    fun _ ⟨h0, h1, ⟨pk⟩⟩ => n3_circumradius_le hn h0 h1 pk⟩

end

end NGonN3
