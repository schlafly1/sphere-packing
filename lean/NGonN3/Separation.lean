/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Separation of two regular `n`-gons with disjoint interiors.

If two regular spherical `n`-gons (circumradius `0 < R < π/2`) have disjoint open interiors,
then there is a unit vector `u` with `⟨u, v⟩ ≥ 0` on every vertex of the first and
`⟨u, w⟩ ≤ 0` on every vertex of the second, i.e. a great circle separating them.

Proof: the open cones `K_P = {x : ⟨n_k, x⟩ > 0 ∀ k}` over the open `n`-gons are open, convex and
disjoint (a common point would normalize to a common interior point on `S²`), so the geometric
Hahn–Banach theorem gives a continuous linear functional `f` and a level `s` with `f < s` on one
cone and `f > s` on the other. Because they are cones, `s ≥ 0`, `f ≤ 0` on the first and `f > 0`
on the second; each vertex `v` is a limit of `v + ε c ∈ K_P`, so the inequalities pass to the
vertices. Finally `f = ⟨w, ·⟩` for a nonzero `w`, which we normalize.
-/
module

public import NGonN3.Rstar
public meta import NGonN3.Rstar

@[expose] public section

namespace NGonN3

noncomputable section

open RegularNGon

namespace RegularNGon

variable {n : ℕ} {R : ℝ} (P : RegularNGon n R)

/-- The open cone over the open `n`-gon. -/
def openCone : Set Vec3 := {x | ∀ k, 0 < dot (P.normal k) x}

lemma openCone_convex : Convex ℝ P.openCone := by
  intro x hx y hy a b ha hb hab k
  rw [dot_add_right, dot_smul_right, dot_smul_right]
  have hxk := hx k; have hyk := hy k
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp only [zero_add] at hab; subst hab; linarith
  · nlinarith [mul_pos h hxk, mul_nonneg hb hyk.le]

lemma continuous_dot (r : Vec3) : Continuous (fun x : Vec3 => dot r x) := by
  unfold dot; fun_prop

lemma normal_emod (hn : n ≠ 0) (k : ℤ) : P.normal k = P.normal (k % n) := by
  conv_lhs => rw [← Int.emod_add_mul_ediv k n]
  exact P.normal_add_mul hn _ _

lemma openCone_open (hn : n ≠ 0) : IsOpen P.openCone := by
  have : P.openCone = ⋂ k : Fin n, {x : Vec3 | 0 < dot (P.normal (k : ℕ)) x} := by
    ext x
    simp only [openCone, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h k; exact h _
    · intro h k
      have hn' : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have h0 := Int.emod_nonneg k hn'.ne'
      have h1 := Int.emod_lt_of_pos k hn'
      have := h ⟨(k % n).toNat, by omega⟩
      rw [P.normal_emod hn k]
      simp only at this
      rwa [Int.toNat_of_nonneg h0] at this
  rw [this]
  exact isOpen_iInter_of_finite (fun k => isOpen_lt continuous_const (continuous_dot _))

lemma openCone_smul {x : Vec3} (hx : x ∈ P.openCone) {t : ℝ} (ht : 0 < t) :
    t • x ∈ P.openCone := by
  intro k; rw [dot_smul_right]; exact mul_pos ht (hx k)

lemma center_mem_openCone (hn : 3 ≤ n) (hR0 : 0 < R) (hR1 : R < Real.pi / 2) :
    P.center ∈ P.openCone := fun k => P.normal_dot_center_pos hn hR0 hR1 k

/-- Every vertex lies in the closure of the open cone: `v_k + ε c ∈ K_P` for `ε > 0`. -/
lemma vertex_add_center_mem (hn : 3 ≤ n) (hR0 : 0 < R) (hR1 : R < Real.pi / 2) (k : ℤ) {ε : ℝ}
    (hε : 0 < ε) : P.vertex k + ε • P.center ∈ P.openCone := by
  intro m
  rw [dot_add_right, dot_smul_right]
  have h1 := P.normal_dot_vertex_nonneg hn hR0 hR1 m k
  have h2 := P.normal_dot_center_pos hn hR0 hR1 m
  have := mul_pos hε h2
  linarith

lemma pos_dot_self_of_dot_pos {w x : Vec3} (h : 0 < dot w x) : 0 < dot w w := by
  rcases (dot_self_nonneg w).lt_or_eq with h' | h'
  · exact h'
  · exfalso
    have hw : dot w w = 0 := h'.symm
    unfold dot at hw
    have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    have h2 : w 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    unfold dot at h; rw [h0, h1, h2] at h; linarith

/-- A point of the open cone normalizes to a point of the open `n`-gon. -/
lemma normalize_mem_openInterior {x : Vec3} (hx : x ∈ P.openCone) :
    (Real.sqrt (dot x x))⁻¹ • x ∈ P.openInterior := by
  have hxx : 0 < dot x x := pos_dot_self_of_dot_pos (by rw [dot_comm]; exact hx 0)
  refine ⟨normalize_unit x hxx, fun k => ?_⟩
  rw [dot_smul_right]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hxx)) (hx k)

end RegularNGon

/-- A continuous linear functional on ℝ³ is an inner product. -/
lemma clm_eq_dot (f : Vec3 →L[ℝ] ℝ) (x : Vec3) :
    f x = dot (fun i => f (Pi.single i 1)) x := by
  have hx : x = x 0 • (Pi.single 0 1 : Vec3) + x 1 • (Pi.single 1 1 : Vec3) +
      x 2 • (Pi.single 2 1 : Vec3) := by
    funext i; fin_cases i <;> simp
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, smul_eq_mul, dot]; ring

/-- **Separation lemma.** Two regular `n`-gons of circumradius `R ∈ (0, π/2)` with disjoint
interiors are separated by a great circle: there is a unit `u` with `⟨u, P.v_k⟩ ≥ 0` and
`⟨u, Q.v_k⟩ ≤ 0` for all `k`. -/
theorem exists_separator {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR0 : 0 < R) (hR1 : R < Real.pi / 2)
    (P Q : RegularNGon n R) (h : DisjointInteriors P Q) :
    ∃ u : Vec3, dot u u = 1 ∧ (∀ k, 0 ≤ dot u (P.vertex k)) ∧ (∀ k, dot u (Q.vertex k) ≤ 0) := by
  have hRpi : R < Real.pi := by linarith [Real.pi_pos]
  -- disjoint open cones
  have hdisj : Disjoint Q.openCone P.openCone := by
    rw [Set.disjoint_left]
    intro x hxQ hxP
    exact Set.disjoint_left.mp h (P.normalize_mem_openInterior hxP)
      (Q.normalize_mem_openInterior hxQ)
  obtain ⟨f, s, hfQ, hfP⟩ := geometric_hahn_banach_open_open Q.openCone_convex (Q.openCone_open (by omega))
    P.openCone_convex (P.openCone_open (by omega)) hdisj
  have hQc := Q.center_mem_openCone hn hR0 hR1
  have hPc := P.center_mem_openCone hn hR0 hR1
  -- the level is nonnegative
  have hs : 0 ≤ s := by
    by_contra hneg
    push Not at hneg
    have hfc : f Q.center < 0 := lt_trans (hfQ _ hQc) hneg
    have hmem := Q.openCone_smul hQc (div_pos_of_neg_of_neg hneg hfc)
    have := hfQ _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfc.ne] at this
    exact lt_irrefl _ this
  -- f > 0 on the cone of P, f ≤ 0 on the cone of Q
  have hPpos : ∀ x ∈ P.openCone, 0 < f x := fun x hx => lt_of_le_of_lt hs (hfP x hx)
  have hQneg : ∀ y ∈ Q.openCone, f y ≤ 0 := by
    intro y hy
    by_contra hpos
    push Not at hpos
    have hmem := Q.openCone_smul hy (show 0 < (s + 1) / f y by positivity)
    have := hfQ _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at this
    linarith
  -- pass to the vertices
  have hPv : ∀ k, 0 ≤ f (P.vertex k) := by
    intro k
    have hfc := hPpos _ hPc
    by_contra hneg
    push Not at hneg
    have hεpos : 0 < -f (P.vertex k) / f P.center := div_pos (by linarith) hfc
    have := hPpos _ (P.vertex_add_center_mem hn hR0 hR1 k hεpos)
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfc.ne'] at this
    linarith
  have hQv : ∀ k, f (Q.vertex k) ≤ 0 := by
    intro k
    by_contra hpos
    push Not at hpos
    -- f(v + ε c) ≤ 0 for all ε > 0, and f(c) ≤ 0
    have hfc := hQneg _ hQc
    have := hQneg _ (Q.vertex_add_center_mem hn hR0 hR1 k
      (show (0 : ℝ) < f (Q.vertex k) / (1 - f Q.center) by
        apply div_pos hpos; linarith))
    rw [map_add, map_smul, smul_eq_mul] at this
    have h1 : 0 < 1 - f Q.center := by linarith
    have h2 : f (Q.vertex k) / (1 - f Q.center) * (f Q.center - 1) <
        f (Q.vertex k) / (1 - f Q.center) * f Q.center := by
      apply mul_lt_mul_of_pos_left (by linarith) (div_pos hpos h1)
    have h3 : f (Q.vertex k) / (1 - f Q.center) * (f Q.center - 1) = -f (Q.vertex k) := by
      field_simp; ring
    linarith
  -- represent f as an inner product and normalize
  set w : Vec3 := fun i => f (Pi.single i 1) with hw
  have hfw : ∀ x, f x = dot w x := fun x => clm_eq_dot f x
  have hwpos : 0 < dot w w := by
    apply RegularNGon.pos_dot_self_of_dot_pos (x := P.center)
    rw [← hfw]; exact hPpos _ hPc
  have hsq : 0 < (Real.sqrt (dot w w))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hwpos)
  refine ⟨(Real.sqrt (dot w w))⁻¹ • w, normalize_unit w hwpos, fun k => ?_, fun k => ?_⟩
  · rw [dot_smul_left, ← hfw (P.vertex k)]; exact mul_nonneg hsq.le (hPv k)
  · rw [dot_smul_left, ← hfw (Q.vertex k)]; exact mul_nonpos_of_nonneg_of_nonpos hsq.le (hQv k)

end

end NGonN3
