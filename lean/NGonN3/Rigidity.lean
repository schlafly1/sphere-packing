/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Rigidity of a regular `n`-gon at `R = R*`, recovery of the center from the vertices, and
congruence of packings.

* `frame_act_eq_of_pair`: two rotations that agree on two linearly independent vectors agree
  everywhere (they then agree on the cross product, and Cramer's rule spans `ℝ³`).
* `ngon_rigid`: a regular `n`-gon of circumradius `R*` is determined, with its vertex labels, by one
  most-opposite pair of its edge normals `N_k, N_{k+⌊n/2⌋}`.
* `cross_vertex_diff`: `(v₁ - v₀) × (v₂ - v₀) = κ_c · c` with `κ_c > 0`, so the center is
  determined by three consecutive vertices.
* `ThreeNGonPacking.IsImage`, `ThreeNGonPacking.Congruent`: congruence of packings, i.e. a rotation
  in `SO(3)` (a `Frame`), a relabeling `σ` of the three `n`-gons, and cyclic shifts of the vertex
  labels.
-/
module

public import NGonN3.Rotations
public meta import NGonN3.Rotations

@[expose] public section

namespace NGonN3

noncomputable section

open Real RegularNGon

/-- Two rotations agreeing on two independent vectors agree everywhere. -/
lemma frame_act_eq_of_pair (F₁ F₂ : Frame) (x y : Vec3) (hxy : det3 x y (cross x y) ≠ 0)
    (hx : F₁.act x = F₂.act x) (hy : F₁.act y = F₂.act y) (z : Vec3) : F₁.act z = F₂.act z := by
  have hw : F₁.act (cross x y) = F₂.act (cross x y) := by
    rw [Frame.act_cross, Frame.act_cross, hx, hy]
  have hc := cramer x y (cross x y) z
  have : F₁.act (det3 x y (cross x y) • z) = F₂.act (det3 x y (cross x y) • z) := by
    rw [hc]; simp only [Frame.act_add, Frame.act_smul, hx, hy, hw]
  rw [Frame.act_smul, Frame.act_smul] at this
  exact smul_right_injective Vec3 hxy this

/-- The two normal directions `p = nvec 0`, `q = nvec ⌊n/2⌋` are independent at `R*`. -/
lemma pq_indep {n : ℕ} (hn : 3 ≤ n) :
    det3 (nvec n (Rstar n) 0) (nvec n (Rstar n) (n / 2 : ℕ))
      (cross (nvec n (Rstar n) 0) (nvec n (Rstar n) (n / 2 : ℕ))) ≠ 0 := by
  have hR0 := Rstar_pos hn
  have hR1 : Rstar n < π / 2 := Rstar_lt
  rw [det3, cross_dot_self, nvec_dot, nvec_dot, nvec_dot]
  simp only [sub_self, Int.cast_zero, mul_zero, zero_div, cos_zero, sub_zero, Int.cast_natCast]
  have h2 := two_gmin_Rstar hn
  unfold gmin g0 at h2
  unfold mu at h2
  have hg := g0_pos (n := n) hR0 hR1
  unfold g0 at hg
  have : (cos (Rstar n) ^ 2 * 1 + sin (Rstar n) ^ 2 * cn n ^ 2) *
      (cos (Rstar n) ^ 2 * 1 + sin (Rstar n) ^ 2 * cn n ^ 2) -
      (cos (Rstar n) ^ 2 * cos (2 * π * ((n / 2 : ℕ) : ℝ) / n) + sin (Rstar n) ^ 2 * cn n ^ 2) ^ 2
      = 3 / 4 * (cos (Rstar n) ^ 2 + sin (Rstar n) ^ 2 * cn n ^ 2) ^ 2 := by
    have e : cos (Rstar n) ^ 2 * cos (2 * π * ((n / 2 : ℕ) : ℝ) / n) + sin (Rstar n) ^ 2 * cn n ^ 2
        = (cos (Rstar n) ^ 2 + sin (Rstar n) ^ 2 * cn n ^ 2) / 2 := by linarith
    rw [e]; ring
  rw [this]; positivity

/-- **Rigidity.** At `R = R*`, a regular `n`-gon is determined with its vertex labels by one
most-opposite pair of edge normals: if `N_k(P) = G N₀(Q)` and `N_{k+⌊n/2⌋}(P) = G N_{⌊n/2⌋}(Q)`, then
`v_{j+k}(P) = G v_j(Q)` for all `j`. -/
theorem ngon_rigid {n : ℕ} (hn : 3 ≤ n) {P Q : RegularNGon n (Rstar n)} {G : Frame} (k : ℤ)
    (h0 : P.normal k = G.act (Q.normal 0))
    (hm : P.normal (k + (n / 2 : ℕ)) = G.act (Q.normal (n / 2 : ℕ))) (j : ℤ) :
    P.vertex (j + k) = G.act (Q.vertex j) := by
  have hl := (lam_pos hn (Rstar_pos hn) Rstar_lt).ne'
  set F₁ := (P.shift k).frame
  set F₂ := G.comp Q.frame
  have key : ∀ a : ℤ, P.normal (a + k) = G.act (Q.normal a) →
      F₁.act (nvec n (Rstar n) a) = F₂.act (nvec n (Rstar n) a) := by
    intro a ha
    rw [← normal_shift, normal_eq, normal_eq, Frame.act_smul, ← Frame.act_comp] at ha
    exact smul_right_injective Vec3 hl ha
  have hx := key 0 (by rw [zero_add]; exact h0)
  have hy := key (n / 2 : ℕ) (by rw [add_comm]; exact hm)
  have hall := frame_act_eq_of_pair F₁ F₂ _ _ (pq_indep hn) hx hy
  rw [← vertex_shift]
  show F₁.act _ = _
  rw [hall]; unfold vertex; rw [Frame.act_comp]

/-! ### The center from three vertices -/

/-- `κ_c = sin² R ((cos θ₁ - 1) sin θ₂ - sin θ₁ (cos θ₂ - 1))`. -/
def kc (n : ℕ) (R : ℝ) : ℝ :=
  sin R ^ 2 * ((cos (theta n 1) - 1) * sin (theta n 2) - sin (theta n 1) * (cos (theta n 2) - 1))

lemma std_cross_diff (n : ℕ) (R : ℝ) :
    cross (stdVertex n R 1 - stdVertex n R 0) (stdVertex n R 2 - stdVertex n R 0) = kc n R • ez := by
  have h0 : theta n 0 = 0 := by simp [theta]
  funext i; induction i using fin3_cases' <;>
    simp [cross, stdVertex, ez, kc, h0] <;> ring

lemma kc_pos {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < π / 2) : 0 < kc n R := by
  unfold kc
  have h2 : theta n 2 = 2 * theta n 1 := by simp only [theta]; push_cast; ring
  rw [h2, sin_two_mul, cos_two_mul]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < sin (theta n 1) := by
    apply sin_pos_of_pos_of_lt_pi
    · unfold theta; positivity
    · unfold theta; rw [div_lt_iff₀ (by positivity)]; push_cast; nlinarith [pi_pos]
  have hc : cos (theta n 1) < 1 := by
    rcases (cos_le_one (theta n 1)).lt_or_eq with h | h
    · exact h
    · exfalso; nlinarith [sin_sq_add_cos_sq (theta n 1)]
  have hsR := (trig_pos hR0 hR1).1
  have : (cos (theta n 1) - 1) * (2 * sin (theta n 1) * cos (theta n 1)) -
      sin (theta n 1) * (2 * cos (theta n 1) ^ 2 - 1 - 1) =
      2 * sin (theta n 1) * (1 - cos (theta n 1)) := by ring
  rw [this]
  have : 0 < 1 - cos (theta n 1) := by linarith
  positivity

lemma cross_vertex_diff {n : ℕ} {R : ℝ} (P : RegularNGon n R) :
    cross (P.vertex 1 - P.vertex 0) (P.vertex 2 - P.vertex 0) = kc n R • P.center := by
  unfold vertex
  rw [← Frame.act_sub, ← Frame.act_sub, ← Frame.act_cross, std_cross_diff, Frame.act_smul,
    center_eq_act]

lemma cross_vertex_diff_shift {n : ℕ} {R : ℝ} (P : RegularNGon n R) (s : ℤ) :
    cross (P.vertex (1 + s) - P.vertex (0 + s)) (P.vertex (2 + s) - P.vertex (0 + s)) =
      kc n R • P.center := by
  rw [← vertex_shift, ← vertex_shift, ← vertex_shift, cross_vertex_diff, center_shift]

/-! ### Congruence of packings -/

namespace ThreeNGonPacking

variable {n : ℕ} {R : ℝ}

/-- `Q` is the image of `P` under the rotation `G ∈ SO(3)` (the *same* rotation for all three
`n`-gons), after relabeling the `n`-gons by `σ` and cyclically relabeling the vertices of `n`-gon
`i` by `s i`: `(Q.poly i).vertex (k + s i) = G (vertex k of P.poly (σ i))` for all `i, k`. -/
def IsImage (Q P : ThreeNGonPacking n R) (G : Frame) (σ : Equiv.Perm (Fin 3))
    (s : Fin 3 → ℤ) : Prop :=
  ∀ i k, (Q.poly i).vertex (k + s i) = G.act ((P.poly (σ i)).vertex k)

/-- `Q` is congruent to `P`: the image of `P` under a rotation in `SO(3)`, up to relabeling the
three `n`-gons and cyclically relabeling vertices. -/
def Congruent (Q P : ThreeNGonPacking n R) : Prop :=
  ∃ (G : Frame) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ), Q.IsImage P G σ s

lemma IsImage.trans {Q P T : ThreeNGonPacking n R} {G G' : Frame} {σ σ' : Equiv.Perm (Fin 3)}
    {s s' : Fin 3 → ℤ} (h : Q.IsImage P G σ s) (h' : P.IsImage T G' σ' s') :
    Q.IsImage T (G.comp G') (σ.trans σ') (fun i => s' (σ i) + s i) := by
  intro i k
  rw [← add_assoc, h i (k + s' (σ i)), h' (σ i) k, Frame.act_comp]
  rfl

lemma Congruent.trans {Q P T : ThreeNGonPacking n R} (h : Q.Congruent P) (h' : P.Congruent T) :
    Q.Congruent T := by
  obtain ⟨G, σ, s, h⟩ := h
  obtain ⟨G', σ', s', h'⟩ := h'
  exact ⟨_, _, _, h.trans h'⟩

lemma Congruent.refl (P : ThreeNGonPacking n R) : P.Congruent P :=
  ⟨frameId, Equiv.refl _, 0, fun i k => by simp [act_frameId]⟩

/-- Images map centers to centers. -/
lemma IsImage.center {Q P : ThreeNGonPacking n R} {G : Frame} {σ : Equiv.Perm (Fin 3)}
    {s : Fin 3 → ℤ} (h : Q.IsImage P G σ s) (hk : kc n R ≠ 0) (i : Fin 3) :
    (Q.poly i).center = G.act ((P.poly (σ i)).center) := by
  have e := cross_vertex_diff_shift (Q.poly i) (s i)
  rw [h i 1, h i 0, h i 2, ← Frame.act_sub, ← Frame.act_sub, ← Frame.act_cross,
    cross_vertex_diff, Frame.act_smul] at e
  exact smul_right_injective Vec3 hk e.symm

/-- Congruence preserves the inner products of the centers (after relabeling). -/
lemma IsImage.center_dot {Q P : ThreeNGonPacking n R} {G : Frame} {σ : Equiv.Perm (Fin 3)}
    {s : Fin 3 → ℤ} (h : Q.IsImage P G σ s) (hk : kc n R ≠ 0) (i j : Fin 3) :
    dot (Q.poly i).center (Q.poly j).center =
      dot (P.poly (σ i)).center (P.poly (σ j)).center := by
  rw [h.center hk, h.center hk, Frame.act_dot]

/-- To exhibit `Q` as an image of `P` at `R*`, it suffices to match one most-opposite pair of edge
normals per `n`-gon. -/
lemma IsImage.of_normals (hn : 3 ≤ n) {Q P : ThreeNGonPacking n (Rstar n)} {G : Frame}
    {σ : Equiv.Perm (Fin 3)} {s : Fin 3 → ℤ}
    (h0 : ∀ i, (Q.poly i).normal (s i) = G.act ((P.poly (σ i)).normal 0))
    (hm : ∀ i, (Q.poly i).normal (s i + (n / 2 : ℕ)) = G.act ((P.poly (σ i)).normal (n / 2 : ℕ))) :
    Q.IsImage P G σ s := fun i k => ngon_rigid hn (s i) (h0 i) (hm i) k

end ThreeNGonPacking

/-- Two `n`-gons with antiparallel edge normals have disjoint interiors (they lie on opposite
sides of the common great circle). -/
lemma disjoint_of_antiparallel {n : ℕ} {R : ℝ} (P Q : RegularNGon n R) (a b : ℤ)
    (h : Q.normal b = -P.normal a) : DisjointInteriors P Q := by
  rw [DisjointInteriors, Set.disjoint_left]
  intro x hP hQ
  have h1 := hP.2 a
  have h2 := hQ.2 b
  rw [h, dot_neg_left] at h2
  linarith

end

end NGonN3
