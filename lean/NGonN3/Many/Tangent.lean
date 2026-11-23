/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Tangency and rigidity for packings of `N` congruent regular `n`-gons.

* `tangent_normal`: if two `n`-gons with disjoint interiors attain the center bound
  `(1 + ⟨c, c'⟩) g = 2 cos² R`, the inscribed caps touch at the normalized midpoint of the centers,
  and that point must be an edge midpoint of each `n`-gon: some edge normal of the first `n`-gon is a
  positive multiple of `c - c'`. (Otherwise the midpoint is interior to the first `n`-gon, and a
  nearby point is in both interiors.)
* `vertex_eq_of_center_normal`: an `n`-gon is determined, with its vertex labels up to a shift, by
  its center and the direction of one edge normal.
* `NGonPacking.Congruent` and the assembly lemma `congruent_of_tangent`.
-/
module

public import NGonN3.Many.Cap
public meta import NGonN3.Many.Cap

@[expose] public section

namespace NGonN3

noncomputable section

open Real

variable {n : ℕ} {R : ℝ}

/-- **Tangency.** Equality in the center bound forces an edge normal of `P` along `c_P - c_Q`. -/
theorem tangent_normal (hn : 3 ≤ n) (hR0 : 0 < R) (hR1 : R < π / 2) {P Q : RegularNGon n R}
    (h : DisjointInteriors P Q)
    (heq : (1 + dot P.center Q.center) * gcap n R = 2 * cos R ^ 2) :
    ∃ k : ℤ, ∃ μ : ℝ, 0 < μ ∧ P.normal k = μ • (P.center - Q.center) := by
  obtain ⟨hs, hc⟩ := trig_pos hR0 hR1
  have hcn := cn_pos hn
  have hg := gcap_pos hn hR0 hR1
  set d := dot P.center Q.center with hd
  have hsc : 0 < sin R ^ 2 * cn n ^ 2 := by positivity
  have hd1 : 0 < 1 + d := by
    by_contra h'; push Not at h'
    have := mul_nonpos_of_nonpos_of_nonneg h' hg.le
    have := sq_pos_of_pos hc
    linarith
  have hd2 : d < 1 := by
    by_contra h'; push Not at h'
    have h2 : 2 * gcap n R ≤ (1 + d) * gcap n R := mul_le_mul_of_nonneg_right (by linarith) hg.le
    unfold gcap at h2 heq
    linarith
  -- the normalized midpoint `m`
  set L := Real.sqrt (2 + 2 * d) with hL
  have hL0 : 0 < L := Real.sqrt_pos.mpr (by linarith)
  have hLL : L ^ 2 = 2 + 2 * d := Real.sq_sqrt (by linarith)
  set m := L⁻¹ • (P.center + Q.center) with hm
  set α := (1 + d) / L with hα
  have hα0 : 0 < α := by positivity
  have hαα : α ^ 2 = (1 + d) / 2 := by
    rw [hα, div_pow, hLL]; field_simp
  have hα1 : α ^ 2 < 1 := by rw [hαα]; linarith
  have hcosα : cos R ^ 2 = α ^ 2 * gcap n R := by rw [hαα]; linarith
  have hPm : dot P.center m = α := by
    rw [hm, dot_smul_right, dot_add_right, P.center_unit, hα]; ring
  have hQm : dot Q.center m = α := by
    rw [hm, dot_smul_right, dot_add_right, Q.center_unit, dot_comm Q.center P.center, hα]; ring
  have hmm : dot m m = 1 := by
    have : dot m m = L⁻¹ * (dot P.center m + dot Q.center m) := by
      conv_lhs => rw [hm]
      rw [dot_smul_left, dot_add_left]
    rw [this, hPm, hQm, hα]
    field_simp
    nlinarith [hLL]
  clear_value m
  -- Claim A: some edge plane of `P` passes on the far side of (or through) `m`.
  have hA : ∃ k, dot (P.normal k) m ≤ 0 := by
    by_contra hall
    push Not at hall
    have hmK : m ∈ P.openCone := fun k => hall k
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (P.openCone_open (by omega)) m hmK
    set t := ε / (2 * (‖Q.center‖ + 1)) with ht
    have ht0 : 0 < t := by positivity
    set y := m + t • Q.center with hy
    have hyK : y ∈ P.openCone := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, hy, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht0.le, ht]
      have h1 : 0 ≤ ‖Q.center‖ := norm_nonneg _
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have hQy : dot Q.center y = α + t := by
      rw [hy, dot_add_right, dot_smul_right, Q.center_unit, hQm]; ring
    have hyy : dot y y = 1 + 2 * t * α + t ^ 2 := by
      rw [hy]; simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right]
      rw [hmm, dot_comm m Q.center, hQm, Q.center_unit]; ring
    have hyy0 : 0 < dot y y := by rw [hyy]; positivity
    have hxP := P.normalize_mem_openInterior hyK
    have hxQ : (Real.sqrt (dot y y))⁻¹ • y ∈ Q.openInterior := by
      apply Q.mem_openInterior_of_cap hn hR0 hR1 (normalize_unit y hyy0)
      · rw [dot_smul_right, hQy]; positivity
      · rw [dot_smul_right, hQy, mul_pow, inv_pow, Real.sq_sqrt hyy0.le, hcosα, hyy]
        rw [mul_assoc, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
        have : α ^ 2 * (1 + 2 * t * α + t ^ 2) < (α + t) ^ 2 := by
          nlinarith [mul_pos (mul_pos hα0 ht0) (sub_pos.mpr hα1), mul_pos (mul_pos ht0 ht0)
            (sub_pos.mpr hα1)]
        nlinarith
    exact Set.disjoint_left.mp h hxP hxQ
  obtain ⟨k, hk⟩ := hA
  -- Claim B: that normal is along `c_P - c_Q`.
  set G := P.frame
  set y := G.tr m with hydef
  have hmy : m = G.act y := (G.act_tr m).symm
  have hyy : dot y y = 1 := by rw [hydef, G.tr_dot]; exact hmm
  have hy2 : y 2 = α := by
    rw [← hPm, hydef]
    simp only [Frame.tr, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rfl
  set φ := phi n k
  set s := cos φ * y 0 + sin φ * y 1 with hsdef
  set w := sin φ * y 0 - cos φ * y 1 with hwdef
  have hφ := sin_sq_add_cos_sq φ
  have hsw : s ^ 2 + w ^ 2 = 1 - α ^ 2 := by
    have e : s ^ 2 + w ^ 2 = (sin φ ^ 2 + cos φ ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by
      rw [hsdef, hwdef]; ring
    rw [e, hφ, one_mul, ← hy2]
    simp only [dot] at hyy
    linear_combination hyy
  have hdot : dot (P.normal k) m = lam n R * (sin R * cn n * α - cos R * s) := by
    rw [P.normal_eq, dot_smul_left, hmy, Frame.act_dot]
    congr 1
    simp only [dot, nvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    rw [hy2, hsdef]; ring
  have hlam := lam_pos hn hR0 hR1
  rw [hdot] at hk
  have hk' : sin R * cn n * α ≤ cos R * s := by
    by_contra h'; push Not at h'
    have := mul_pos hlam (sub_pos.mpr h')
    linarith
  have hs0 : 0 < s := by
    by_contra h'; push Not at h'
    have := mul_nonpos_of_nonneg_of_nonpos hc.le h'
    have : 0 < sin R * cn n * α := by positivity
    linarith
  -- `sin² R cn² α² = cos² R (1 - α²)`
  have hkey : (sin R * cn n * α) ^ 2 = cos R ^ 2 * (1 - α ^ 2) := by
    unfold gcap at hcosα; linear_combination (-1 : ℝ) * hcosα
  have hss : s ^ 2 = 1 - α ^ 2 := by
    have h1 : (sin R * cn n * α) ^ 2 ≤ (cos R * s) ^ 2 := by
      have h0 : 0 ≤ sin R * cn n * α := by positivity
      have := mul_le_mul hk' hk' h0 (by positivity)
      rw [sq, sq]; exact this
    have h2 : s ^ 2 ≤ 1 - α ^ 2 := by linarith [sq_nonneg w]
    rw [hkey, mul_pow] at h1
    have : 1 - α ^ 2 ≤ s ^ 2 := le_of_mul_le_mul_left h1 (by positivity)
    linarith
  have hw0 : w = 0 := by
    have : w ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have hy0 : y 0 = s * cos φ := by
    have := hw0; rw [hwdef] at this; rw [hsdef]
    linear_combination (sin φ) * this - (y 0) * hφ
  have hy1 : y 1 = s * sin φ := by
    have := hw0; rw [hwdef] at this; rw [hsdef]
    linear_combination (-cos φ) * this - (y 1) * hφ
  -- `L s = √(1 - d²)`, `(1 - d) cos R = sin R cn L s`
  have hLs : (L * s) ^ 2 = (1 + d) * (1 - d) := by
    rw [mul_pow, hLL, hss, hαα]; ring
  have hrel : cos R * (1 - d) = sin R * cn n * (L * s) := by
    have h1 : (cos R * (1 - d)) ^ 2 = (sin R * cn n * (L * s)) ^ 2 := by
      rw [mul_pow (sin R * cn n), hLs]
      unfold gcap at heq
      have : (1 + d) * (sin R ^ 2 * cn n ^ 2) = (1 - d) * cos R ^ 2 := by linarith
      linear_combination (-(1 - d)) * this
    have h0 : 0 ≤ cos R * (1 - d) := mul_nonneg hc.le (by linarith)
    have h0' : 0 ≤ sin R * cn n * (L * s) := by positivity
    exact (pow_left_inj₀ h0 h0' (by norm_num)).mp h1
  -- the normal
  set ν := cos R / (L * s) with hν
  have hν0 : 0 < ν := by positivity
  refine ⟨k, lam n R * ν, mul_pos hlam hν0, ?_⟩
  have hdiff : P.center - Q.center = G.act (![-(L * y 0), -(L * y 1), 2 - L * α]) := by
    have hQc : Q.center = L • m - P.center := by
      rw [hm]; rw [smul_smul, mul_inv_cancel₀ hL0.ne', one_smul]; abel
    rw [hQc, hmy, P.center_eq_act]
    funext i
    induction i using fin3_cases' <;>
      simp [Frame.act, comb, ez, G, hy2] <;> ring
  have hLs0 : L * s ≠ 0 := by positivity
  have hvec : nvec n R k = ν • ![-(L * y 0), -(L * y 1), 2 - L * α] := by
    funext i
    induction i using fin3_cases' <;>
      simp only [nvec, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, hy0, hy1, hν]
    · field_simp; rfl
    · field_simp; rfl
    · rw [show L * α = 1 + d by rw [hα]; field_simp]
      field_simp
      linarith [hrel]
  rw [P.normal_eq, hdiff, hvec, Frame.act_smul, smul_smul]

/-- `det(e_z, nvec, e_z × nvec) = cos² R > 0`. -/
lemma ez_nvec_indep (hR0 : 0 < R) (hR1 : R < π / 2) (k : ℤ) :
    det3 ez (nvec n R k) (cross ez (nvec n R k)) ≠ 0 := by
  have hc := (trig_pos hR0 hR1).2
  have h := sin_sq_add_cos_sq (phi n k)
  have : det3 ez (nvec n R k) (cross ez (nvec n R k)) = cos R ^ 2 := by
    simp only [det3, dot, cross, ez, nvec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    linear_combination cos R ^ 2 * h
  rw [this]; positivity

/-- **Rigidity.** Two `n`-gons with the same center and a common edge-normal direction agree,
with vertex labels shifted by `k₁ - k₂`. -/
theorem vertex_eq_of_center_normal (hn : 3 ≤ n) (hR0 : 0 < R) (hR1 : R < π / 2)
    {P₁ P₂ : RegularNGon n R} (hc : P₁.center = P₂.center) {k₁ k₂ : ℤ} {μ₁ μ₂ : ℝ} {w : Vec3}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (h₁ : P₁.normal k₁ = μ₁ • w) (h₂ : P₂.normal k₂ = μ₂ • w)
    (j : ℤ) : P₁.vertex (j + (k₁ - k₂)) = P₂.vertex j := by
  have hl := lam_pos hn hR0 hR1
  set F₁ := (P₁.shift (k₁ - k₂)).frame
  set F₂ := P₂.frame
  have hx : F₁.act ez = F₂.act ez := by
    have := (P₁.shift (k₁ - k₂)).center_eq_act
    rw [RegularNGon.center_shift] at this
    rw [← this, hc, P₂.center_eq_act]
  have e₁ : lam n R • F₁.act (nvec n R k₂) = μ₁ • w := by
    rw [← RegularNGon.normal_eq, RegularNGon.normal_shift, show k₂ + (k₁ - k₂) = k₁ by ring, h₁]
  have e₂ : lam n R • F₂.act (nvec n R k₂) = μ₂ • w := by
    rw [← RegularNGon.normal_eq, h₂]
  have hμ : μ₁ = μ₂ := by
    have n₁ : dot (μ₁ • w) (μ₁ • w) = lam n R ^ 2 * dot (nvec n R k₂) (nvec n R k₂) := by
      rw [← e₁, dot_smul_left, dot_smul_right, Frame.act_dot]; ring
    have n₂ : dot (μ₂ • w) (μ₂ • w) = lam n R ^ 2 * dot (nvec n R k₂) (nvec n R k₂) := by
      rw [← e₂, dot_smul_left, dot_smul_right, Frame.act_dot]; ring
    rw [dot_smul_left, dot_smul_right] at n₁ n₂
    have hw : 0 < dot w w := by
      rcases (dot_self_nonneg w).lt_or_eq with h | h
      · exact h
      · exfalso
        have hw0 := eq_zero_of_dot_self_eq_zero w h.symm
        rw [hw0, smul_zero] at e₂
        have hc' := (trig_pos hR0 hR1).1
        have := congrArg (fun v => dot v ez) e₂
        simp only [dot_smul_left] at this
        have hz := P₂.normal_dot_center_pos hn hR0 hR1 k₂
        rw [h₂, hw0, smul_zero] at hz
        simp [dot] at hz
    have : μ₁ ^ 2 = μ₂ ^ 2 := by
      have := n₁.trans n₂.symm
      have : (μ₁ ^ 2 - μ₂ ^ 2) * dot w w = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    nlinarith
  have hy : F₁.act (nvec n R k₂) = F₂.act (nvec n R k₂) := by
    rw [hμ] at e₁
    exact smul_right_injective Vec3 hl.ne' (e₁.trans e₂.symm)
  have hall := frame_act_eq_of_pair F₁ F₂ _ _ (ez_nvec_indep hR0 hR1 k₂) hx hy
  rw [← RegularNGon.vertex_shift]
  show F₁.act _ = _
  rw [hall]; rfl

/-- Rotations preserve disjointness. -/
lemma DisjointInteriors.rotate {P Q : RegularNGon n R} (h : DisjointInteriors P Q) (G : Frame) :
    DisjointInteriors (P.rotate G) (Q.rotate G) := by
  rw [DisjointInteriors, Set.disjoint_left] at h ⊢
  intro x hP hQ
  set y := G.inv.act x
  have hxy : x = G.act y := (G.act_inv_act x).symm
  clear_value y
  subst hxy
  have mem : ∀ T : RegularNGon n R, G.act y ∈ (T.rotate G).openInterior → y ∈ T.openInterior := by
    intro T hT
    refine ⟨?_, fun k => ?_⟩
    · have := hT.1; simp only [UnitSphere, Set.mem_ofPred_eq, Frame.act_dot] at this ⊢; exact this
    · have := hT.2 k; rwa [RegularNGon.normal_rotate, Frame.act_dot] at this
  exact h (mem P hP) (mem Q hQ)

namespace NGonPacking

variable {N : ℕ}

/-- `Q` is the image of `P` under the rotation `G`, after relabeling the `n`-gons by `σ` and
cyclically relabeling the vertices of `n`-gon `i` by `s i`. -/
def IsImage (Q P : NGonPacking n N R) (G : Frame) (σ : Equiv.Perm (Fin N)) (s : Fin N → ℤ) :
    Prop :=
  ∀ i k, (Q.poly i).vertex (k + s i) = G.act ((P.poly (σ i)).vertex k)

/-- `Q` is congruent to `P`: the image of `P` under a rotation in `SO(3)`, up to relabeling the
`n`-gons and cyclically relabeling vertices. -/
def Congruent (Q P : NGonPacking n N R) : Prop :=
  ∃ (G : Frame) (σ : Equiv.Perm (Fin N)) (s : Fin N → ℤ), Q.IsImage P G σ s

lemma IsImage.trans {Q P T : NGonPacking n N R} {G G' : Frame} {σ σ' : Equiv.Perm (Fin N)}
    {s s' : Fin N → ℤ} (h : Q.IsImage P G σ s) (h' : P.IsImage T G' σ' s') :
    Q.IsImage T (G.comp G') (σ.trans σ') (fun i => s' (σ i) + s i) := by
  intro i k
  rw [← add_assoc, h i (k + s' (σ i)), h' (σ i) k, Frame.act_comp]
  rfl

lemma Congruent.trans {Q P T : NGonPacking n N R} (h : Q.Congruent P) (h' : P.Congruent T) :
    Q.Congruent T := by
  obtain ⟨G, σ, s, h⟩ := h
  obtain ⟨G', σ', s', h'⟩ := h'
  exact ⟨_, _, _, h.trans h'⟩

lemma IsImage.symm {Q P : NGonPacking n N R} {G : Frame} {σ : Equiv.Perm (Fin N)}
    {s : Fin N → ℤ} (h : Q.IsImage P G σ s) :
    P.IsImage Q G.inv σ.symm (fun j => -s (σ.symm j)) := by
  intro j k
  have e := h (σ.symm j) (k + -s (σ.symm j))
  rw [Equiv.apply_symm_apply, show k + -s (σ.symm j) + s (σ.symm j) = k by ring] at e
  rw [e, Frame.inv_act_act]

lemma Congruent.symm {Q P : NGonPacking n N R} (h : Q.Congruent P) : P.Congruent Q := by
  obtain ⟨G, σ, s, h⟩ := h
  exact ⟨_, _, _, h.symm⟩

end NGonPacking

/-- **Assembly.** If a rotation `G` and relabeling `σ` carry the centers of `S` to those of `P`,
and every `n`-gon of `P` attains the center bound with some other `n`-gon, then `P` is congruent
to `S`. -/
theorem congruent_of_tangent {N : ℕ} (hn : 3 ≤ n) (hR0 : 0 < R) (hR1 : R < π / 2)
    (P S : NGonPacking n N R) (G : Frame) (σ : Equiv.Perm (Fin N))
    (hc : ∀ i, (P.poly i).center = G.act (S.poly (σ i)).center)
    (htan : ∀ i, ∃ j, j ≠ i ∧
      (1 + dot (P.poly i).center (P.poly j).center) * gcap n R = 2 * cos R ^ 2) :
    P.Congruent S := by
  choose j hji heq using htan
  have key : ∀ i, ∃ s : ℤ, ∀ k,
      (P.poly i).vertex (k + s) = G.act ((S.poly (σ i)).vertex k) := by
    intro i
    obtain ⟨k₁, μ₁, hμ₁, h₁⟩ := tangent_normal hn hR0 hR1 (P.disjoint i (j i) (hji i).symm)
      (heq i)
    have hS : DisjointInteriors ((S.poly (σ i)).rotate G) ((S.poly (σ (j i))).rotate G) :=
      (S.disjoint _ _ (fun h => hji i (σ.injective h).symm)).rotate G
    have hci : ((S.poly (σ i)).rotate G).center = (P.poly i).center := by
      rw [RegularNGon.center_rotate, hc]
    have hcj : ((S.poly (σ (j i))).rotate G).center = (P.poly (j i)).center := by
      rw [RegularNGon.center_rotate, hc]
    obtain ⟨k₂, μ₂, hμ₂, h₂⟩ := tangent_normal hn hR0 hR1 hS (by rw [hci, hcj]; exact heq i)
    rw [hci, hcj] at h₂
    refine ⟨k₁ - k₂, fun k => ?_⟩
    rw [vertex_eq_of_center_normal hn hR0 hR1 hci.symm hμ₁ hμ₂ h₁ h₂ k,
      RegularNGon.vertex_rotate]
  choose s hs using key
  exact ⟨G, σ, s, fun i k => hs i k⟩

end

end NGonN3
