/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.Collar
import FourSqExact.Congr
import FourSqExact.Numeric

/-! # Four squares, exact optimality: the global pruning atoms and the cover tree

The five leaf atoms of `n4global_check.c` (`chk()`), as real predicates at a point `x` of the gauge, and their
soundness at `R_d` (`GAtom.sound`: at an admissible point every atom other than the collar is impossible, and the
collar atom gives `InCollar x`).  The C checker evaluates each atom by outward-rounded interval arithmetic over a
box; the Lean statement is the pointwise real predicate that the interval test implies.

* `m p` (minpair): `cos x₀ < c_i · c_j` (`cdot(F_i, F_j) − cos x₀ > 0`), contradicts the closest-pair clause of
  `Admissible`.
* `c p` (cap): `cos 2r < c_i · c_j` with `cos 2r = (1 − tan² R/2)/(1 + tan² R/2)` (`cos2r_eq`; C `setR`),
  contradicts `centre_bound`.
* `v p d k h` (vert): the boundary point `bpt k h` (vertex `k`, or midpoint of edge `k, k+1`) of square `src` has
  `inside = sR q_z − cR(|q_x| + |q_y|) > 0` in the frame of square `dst` (`q = F_dstᵀ F_src v`).  Boundary points lie in
  the closed cone of their square (`bpt_closed`), `inside > 0` is the open cone (`mem_interior_of_inside`), and a
  boundary point of one square in the open interior of another forces an interior overlap (`overlap_of_boundary`).
* `t p` (tab): the pair is congruent to the canonical pair `Rz(a)`, `Ry(w) Rz(b)` with `a, b` in certified cells and
  `w ≤ L_ij`; sound given `TableSound` (the content of `n4global_check table`).  The reduction from the C quantities
  (`w = acos(G₂₂)`, `atan2` angles, `mod π/2` cell lookup) to this congruence is the ZYZ decomposition of
  `F_iᵀ F_j`, part of the certificate replay.
* `k K` (collar): `CollarK x K` (`Collar.lean`).

`GTree` is the certificate tree (`S` = split, leaf = atom; `X` open leaves are not allowed), `GTree.Valid` its
semantics on a box; `cover_of_tree`: a valid tree over a box containing `domainAt R_d` gives the field `cover` of
`ExactFacts`.  The split point is arbitrary for soundness (the C rule: widest coordinate, midpoint). -/

namespace FourSqExact

open Real SphereTriangles SquaresN3 FourSquares

/-! ### Squares from frames -/

/-- The regular square with search frame `F` (vertices `F(sR cos(mπ/2), sR sin(mπ/2), cR)`). -/
noncomputable def frameSquare (F : Rot) : RegSquare where
  c := (F.comp (rotZ (π / 4))).app ez
  e₁ := (F.comp (rotZ (π / 4))).app ex
  e₂ := (F.comp (rotZ (π / 4))).app ey
  hc := by rw [Rot.dot_app]; simp [dot, ez]
  h₁ := by rw [Rot.dot_app]; simp [dot, ex]
  h₂ := by rw [Rot.dot_app]; simp [dot, ey]
  hc₁ := by rw [Rot.dot_app]; simp [dot, ez, ex]
  hc₂ := by rw [Rot.dot_app]; simp [dot, ez, ey]
  h₁₂ := by rw [Rot.dot_app]; simp [dot, ex, ey]

lemma gaugeSquare_eq (x : Fin 9 → ℝ) (k : Fin 4) : gaugeSquare x k = frameSquare (searchFrame x k) := rfl

/-- The coordinate combinations `A_k` of the four edge normals. -/
def nA (Q0 Q1 : ℝ) : Fin 4 → ℝ := ![Q0 + Q1, -(Q0 + Q1), Q1 - Q0, -(Q1 - Q0)]

lemma frameSquare_normal (F : Rot) (s t : ℝ) (p : Vec3) (k : Fin 4) :
    dot ((frameSquare F).normal s t k) p =
      s * dot p (F.app ez) + t * (√2 / 2) * nA (dot p (F.app ex)) (dot p (F.app ey)) k := by
  have hz : (rotZ (π / 4)).app ez = ez := by funext j; fin_cases j <;> simp [rotZ, ez]
  have hx : (rotZ (π / 4)).app ex = fun j => (√2 / 2) * ex j + (√2 / 2) * ey j := by
    funext j; fin_cases j <;> simp [rotZ, ex, ey, cos_pi_div_four, sin_pi_div_four]
  have hy : (rotZ (π / 4)).app ey = fun j => (-(√2 / 2)) * ex j + (√2 / 2) * ey j := by
    funext j; fin_cases j <;> simp [rotZ, ex, ey, cos_pi_div_four, sin_pi_div_four]
  have hc : (frameSquare F).c = F.app ez := by show F.app ((rotZ (π / 4)).app ez) = _; rw [hz]
  have he1 : (frameSquare F).e₁ = fun j => (√2 / 2) * F.app ex j + (√2 / 2) * F.app ey j := by
    show F.app ((rotZ (π / 4)).app ex) = _; rw [hx, map_lin2 F.dot_app]
  have he2 : (frameSquare F).e₂ = fun j => (-(√2 / 2)) * F.app ex j + (√2 / 2) * F.app ey j := by
    show F.app ((rotZ (π / 4)).app ey) = _; rw [hy, map_lin2 F.dot_app]
  fin_cases k <;> simp [dot, hc, he1, he2, nA] <;> ring

lemma key_sc {R : ℝ} (h0 : 0 < R) (h1 : R < π / 2) :
    sOf R * cos R = tOf R * (√2 / 2) * sin R := by
  have hc := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩).ne'
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h2n : √2 ≠ 0 := by positivity
  rw [sOf_eq, tan_eq_sin_div_cos]; field_simp; rw [h2]

/-! ### The vert atom -/

/-- C `bpt(k, h, ·)` at `R_d`: vertex `k` (`h = false`) or the midpoint of edge `k, k+1` (`h = true`). -/
noncomputable def bpt (k : Fin 4) (h : Bool) : Vec3 :=
  if h then ![sin Rd * ((qcos k + qcos (k + 1)) / 2), sin Rd * ((qsin k + qsin (k + 1)) / 2), cos Rd]
  else ![sin Rd * qcos k, sin Rd * qsin k, cos Rd]

/-- C `insq(F_dstᵀ p)` at `R_d`. -/
noncomputable def insideAt (F : Rot) (p : Vec3) : ℝ :=
  sin Rd * dot p (F.app ez) - cos Rd * (|dot p (F.app ex)| + |dot p (F.app ey)|)

lemma Rd_lt_half_pi : Rd < π / 2 := Rd_lt_Rstar.trans Rstar_lt_pi_div_two
lemma cosRd_pos : 0 < cos Rd := cos_pos_of_mem_Ioo ⟨by linarith [Rd_pos, pi_pos], Rd_lt_half_pi⟩
lemma sinRd_pos : 0 < sin Rd := sin_pos_of_pos_of_lt_pi Rd_pos (by linarith [Rd_lt_half_pi, pi_pos])

lemma pos_scaled {s t sR cR Q2 A : ℝ} (key : s * cR = t * (√2 / 2) * sR) (hcR : 0 < cR) (ht : 0 < t)
    (hA : 0 < sR * Q2 + cR * A) : 0 < s * Q2 + t * (√2 / 2) * A := by
  have e : cR * (s * Q2 + t * (√2 / 2) * A) = t * (√2 / 2) * (sR * Q2 + cR * A) := by
    linear_combination Q2 * key
  have h2 : (0 : ℝ) < √2 := sqrt_pos.2 (by norm_num)
  have : 0 < cR * (s * Q2 + t * (√2 / 2) * A) := by rw [e]; positivity
  exact (mul_pos_iff_of_pos_left hcR).1 this

/-- `inside > 0` is membership in the open interior. -/
lemma mem_interior_of_inside {F : Rot} {p : Vec3} (h : 0 < insideAt F p) :
    p ∈ (frameSquare F).interior (sOf Rd) (tOf Rd) := by
  have key := key_sc Rd_pos Rd_lt_half_pi
  have hcR := cosRd_pos
  have ht := tOf_pos Rd
  have hk : ∀ k, 0 < dot ((frameSquare F).normal (sOf Rd) (tOf Rd) k) p := by
    intro k
    rw [frameSquare_normal]
    apply pos_scaled key hcR ht
    set Q0 := dot p (F.app ex); set Q1 := dot p (F.app ey)
    have hAk : -(|Q0| + |Q1|) ≤ nA Q0 Q1 k := by
      have := le_abs_self Q0; have := le_abs_self Q1; have := neg_abs_le Q0; have := neg_abs_le Q1
      fin_cases k <;> simp [nA] <;> linarith
    unfold insideAt at h
    nlinarith [mul_le_mul_of_nonneg_left hAk hcR.le]
  exact hk

/-- Boundary points lie in the closed cone of their square. -/
lemma bpt_closed (F : Rot) (k : Fin 4) (h : Bool) (m : Fin 4) :
    0 ≤ dot ((frameSquare F).normal (sOf Rd) (tOf Rd) m) (F.app (bpt k h)) := by
  have key := key_sc Rd_pos Rd_lt_half_pi
  have hs := sinRd_pos
  have ht := tOf_pos Rd
  have h2 : (0 : ℝ) < √2 := sqrt_pos.2 (by norm_num)
  have hT : 0 ≤ tOf Rd * √2 * sin Rd := by positivity
  rw [frameSquare_normal, F.dot_app, F.dot_app, F.dot_app]
  cases h <;> fin_cases k <;> fin_cases m <;> simp [bpt, nA, qcos, qsin, dot, ex, ey, ez] <;>
    nlinarith [key, hT]

/-- A boundary point of one square inside the open interior of another forces an interior overlap. -/
lemma overlap_of_boundary {A B : RegSquare} {s t : ℝ} (hs : 0 < s) {p : Vec3}
    (hA : ∀ k, 0 ≤ dot (A.normal s t k) p) (hB : p ∈ B.interior s t) :
    ∃ y, y ∈ A.interior s t ∧ y ∈ B.interior s t := by
  have hB' : ∀ k, 0 < dot (B.normal s t k) p := hB
  have hAc : ∀ k, dot (A.normal s t k) A.c = s := by
    have h1 := A.hc₁; have h2 := A.hc₂; have h0 := A.hc
    rw [dot_comm'] at h1 h2
    intro k; unfold dot at h0 h1 h2
    fin_cases k <;> simp [dot] <;>
      first | linear_combination s * h0 + t * h1 | linear_combination s * h0 - t * h1 | linear_combination s * h0 + t * h2 | linear_combination s * h0 - t * h2
  set b : Fin 4 → ℝ := fun k => dot (B.normal s t k) A.c
  set d : Fin 4 → ℝ := fun k => dot (B.normal s t k) p
  set M := |b 0| + |b 1| + |b 2| + |b 3|
  set δ := min (min (d 0) (d 1)) (min (d 2) (d 3))
  have hM : 0 ≤ M := by positivity
  have hδ : 0 < δ := lt_min (lt_min (hB' 0) (hB' 1)) (lt_min (hB' 2) (hB' 3))
  have hbM : ∀ k, |b k| ≤ M := by
    intro k; have := abs_nonneg (b 0); have := abs_nonneg (b 1); have := abs_nonneg (b 2)
    have := abs_nonneg (b 3); fin_cases k <;> simp <;> linarith
  have hδd : ∀ k, δ ≤ d k := by
    intro k; fin_cases k
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  set ε := δ / (2 * (M + 1))
  have hε : 0 < ε := by positivity
  have hεM : ε * (M + 1) = δ / 2 := by simp only [ε]; field_simp
  have lin : ∀ (n : Vec3), dot n (fun j => p j + ε * A.c j) = dot n p + ε * dot n A.c := by
    intro n; unfold dot; ring
  refine ⟨fun j => p j + ε * A.c j, ?_, ?_⟩
  · have : ∀ k, 0 < dot (A.normal s t k) (fun j => p j + ε * A.c j) := by
      intro k; rw [lin, hAc]; have := hA k; positivity
    exact this
  · have : ∀ k, 0 < dot (B.normal s t k) (fun j => p j + ε * A.c j) := by
      intro k; rw [lin]
      have h1 := hδd k; have h2 := hbM k; have h3 := neg_abs_le (b k)
      have h4 : ε * (-|b k|) ≤ ε * b k := mul_le_mul_of_nonneg_left h3 hε.le
      have h5 : ε * |b k| ≤ ε * M := mul_le_mul_of_nonneg_left h2 hε.le
      have : d k + ε * b k ≥ δ / 2 := by nlinarith
      show 0 < d k + ε * b k
      linarith
    exact this

/-! ### The table -/

/-- The pair table: `TN × TN` cells with certified angle intervals `cell i` (C `cell_iv`) and bounds `TL i j`. -/
structure TabData where
  TN : ℕ
  TL : ℕ → ℕ → ℝ
  cell : ℕ → ℝ × ℝ

/-- What `n4global_check table` certifies: for `a, b` in cells `i, j` and `w ∈ [2r, L_ij]` the canonical squares
    `Rz(a)` and `Ry(w) Rz(b)` overlap. -/
def TableSound (T : TabData) : Prop :=
  ∀ i j, i < T.TN → j < T.TN → ∀ a b w, (T.cell i).1 ≤ a → a ≤ (T.cell i).2 → (T.cell j).1 ≤ b →
    b ≤ (T.cell j).2 → 2 * rOf Rd ≤ w → w ≤ T.TL i j →
    ∃ y, y ∈ (frameSquare (rotZ a)).interior (sOf Rd) (tOf Rd) ∧
      y ∈ (frameSquare ((rotY w).comp (rotZ b))).interior (sOf Rd) (tOf Rd)

/-- The tab atom at a point: squares `i, j` are congruent to a canonical table pair. -/
def TabHolds (T : TabData) (x : Fin 9 → ℝ) (i j : Fin 4) : Prop :=
  ∃ (L : Vec3 → Vec3) (_ : ∀ u w, dot (L u) (L w) = dot u w) (a b w : ℝ) (ii jj : ℕ),
    ii < T.TN ∧ jj < T.TN ∧ (T.cell ii).1 ≤ a ∧ a ≤ (T.cell ii).2 ∧ (T.cell jj).1 ≤ b ∧ b ≤ (T.cell jj).2 ∧
    0 ≤ w ∧ w ≤ π ∧ w ≤ T.TL ii jj ∧
    SameSquare L (gaugeSquare x i) (frameSquare (rotZ a)) ∧
    SameSquare L (gaugeSquare x j) (frameSquare ((rotY w).comp (rotZ b)))

/-! ### Atoms -/

/-- The C pair list `PR`. -/
def PR : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

lemma PR_ne (p : Fin 6) : (PR p).1 ≠ (PR p).2 := by fin_cases p <;> decide

/-- The leaf atoms of a global certificate. -/
inductive GAtom
  | minpair (p : Fin 6)
  | cap (p : Fin 6)
  | vert (p : Fin 6) (d : Bool) (k : Fin 4) (h : Bool)
  | tab (p : Fin 6)
  | collar (K : Fin 4 → Fin 4)

/-- The real predicate that each C atom test certifies at a point. -/
def GAtom.Holds (T : TabData) (x : Fin 9 → ℝ) : GAtom → Prop
  | .minpair p => cos (x 0) < dot (gaugeSquare x (PR p).1).c (gaugeSquare x (PR p).2).c
  | .cap p => cos (2 * rOf Rd) < dot (gaugeSquare x (PR p).1).c (gaugeSquare x (PR p).2).c
  | .vert p d k h =>
      0 < insideAt (searchFrame x (if d then (PR p).1 else (PR p).2))
        ((searchFrame x (if d then (PR p).2 else (PR p).1)).app (bpt k h))
  | .tab p => TabHolds T x (PR p).1 (PR p).2
  | .collar K => CollarK x K

/-- C `setR`: `cos 2r = (1 − q)/(1 + q)` with `q = tan² R / 2`. -/
lemma cos2r_eq (R : ℝ) : cos (2 * rOf R) = (1 - tan R ^ 2 / 2) / (1 + tan R ^ 2 / 2) := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  rw [cos_two_mul]; unfold rOf; rw [cos_sq_arctan, div_pow, h2]
  have : (0 : ℝ) < 1 + tan R ^ 2 / 2 := by positivity
  field_simp; ring

lemma two_t_sq (R : ℝ) : 2 * tOf R ^ 2 - 1 = cos (2 * rOf R) := by rw [cos_two_mul]; rfl

lemma rOf_nonneg {R : ℝ} (h0 : 0 < R) (h1 : R < π / 2) : 0 ≤ rOf R := by
  unfold rOf
  have := tan_pos_of_pos_of_lt_pi_div_two h0 h1
  have h2 : (0 : ℝ) < √2 := sqrt_pos.2 (by norm_num)
  have := arctan_strictMono.monotone (div_pos this h2).le
  rwa [arctan_zero] at this

/-- **Atom soundness.**  At an admissible point at `R_d`, every atom except the collar is impossible, and the
    collar atom gives `InCollar x`. -/
theorem GAtom.sound {T : TabData} (hT : TableSound T) {x : Fin 9 → ℝ}
    (hadm : Admissible (sOf Rd) (tOf Rd) x) (a : GAtom) (h : a.Holds T x) : InCollar x := by
  have hs := sOf_pos Rd_pos Rd_lt_half_pi
  have ht := (tOf_pos Rd).le
  have hst := sOf_sq_add_tOf_sq Rd
  have hP := hadm.1
  cases a with
  | minpair p =>
      exact absurd (hadm.2 _ _ (PR_ne p)) (not_le.2 h)
  | cap p =>
      have := centre_bound hs ht hst (gaugeSquare x (PR p).1) (gaugeSquare x (PR p).2)
        (fun y hy hy' => hP _ _ (PR_ne p) y hy hy')
      rw [two_t_sq] at this
      exact absurd this (not_le.2 h)
  | vert p d k hh =>
      exfalso
      set i := (PR p).1; set j := (PR p).2
      have hij := PR_ne p
      have go : ∀ src dst : Fin 4, src ≠ dst →
          0 < insideAt (searchFrame x dst) ((searchFrame x src).app (bpt k hh)) → False := by
        intro src dst hsd hin
        obtain ⟨y, h1, h2⟩ := overlap_of_boundary hs (bpt_closed (searchFrame x src) k hh)
          (mem_interior_of_inside hin)
        exact hP src dst hsd y h1 h2
      cases d
      · exact go i j hij h
      · exact go j i (Ne.symm hij) h
  | tab p =>
      exfalso
      obtain ⟨L, hL, a, b, w, ii, jj, hi, hj, ha1, ha2, hb1, hb2, hw0, hwpi, hwL, hS1, hS2⟩ := h
      have hcb := centre_bound hs ht hst (gaugeSquare x (PR p).1) (gaugeSquare x (PR p).2)
        (fun y hy hy' => hP _ _ (PR_ne p) y hy hy')
      have hcw : dot (frameSquare (rotZ a)).c (frameSquare ((rotY w).comp (rotZ b))).c = cos w := by
        simp [frameSquare, Rot.comp, rotZ, rotY, dot, ez]
      rw [hS1.1, hS2.1, hL] at hcw
      rw [two_t_sq] at hcb
      have hr0 := rOf_nonneg Rd_pos Rd_lt_half_pi
      have hr1 : rOf Rd < π / 2 := arctan_lt_pi_div_two _
      have hw2 : 2 * rOf Rd ≤ w := by
        by_contra hlt
        have hlt' : w < 2 * rOf Rd := lt_of_not_ge hlt
        have := cos_lt_cos_of_nonneg_of_le_pi hw0 (by linarith) hlt'
        linarith
      obtain ⟨y, hy1, hy2⟩ := hT ii jj hi hj a b w ha1 ha2 hb1 hb2 hw2 hwL
      exact hP _ _ (PR_ne p) (adj L y) (interior_pull hL hS1 hy1) (interior_pull hL hS2 hy2)
  | collar K => exact ⟨K, h⟩

/-! ### The certificate tree -/

/-- A global certificate tree: split nodes (coordinate `v` at `m`) and atom leaves. -/
inductive GTree
  | leaf (a : GAtom)
  | node (v : Fin 9) (m : ℝ) (l r : GTree)

/-- The lower and upper halves of a box. -/
def boxLower (B : Box) (v : Fin 9) (m : ℝ) : Box := ⟨B.lo, Function.update B.hi v m⟩
def boxUpper (B : Box) (v : Fin 9) (m : ℝ) : Box := ⟨Function.update B.lo v m, B.hi⟩

/-- Validity: every leaf atom holds at every point of its box. -/
def GTree.Valid (T : TabData) : GTree → Box → Prop
  | .leaf a, B => ∀ x, B.Mem x → a.Holds T x
  | .node v m l r, B => l.Valid T (boxLower B v m) ∧ r.Valid T (boxUpper B v m)

lemma box_mem_split {B : Box} {x : Fin 9 → ℝ} (h : B.Mem x) (v : Fin 9) (m : ℝ) :
    (boxLower B v m).Mem x ∨ (boxUpper B v m).Mem x := by
  rcases le_total (x v) m with hv | hv
  · left; intro i
    by_cases hi : i = v
    · subst hi; simp [boxLower, Function.update_self]; exact ⟨(h i).1, hv⟩
    · simp [boxLower, Function.update_of_ne hi]; exact h i
  · right; intro i
    by_cases hi : i = v
    · subst hi; simp [boxUpper, Function.update_self]; exact ⟨hv, (h i).2⟩
    · simp [boxUpper, Function.update_of_ne hi]; exact h i

/-- Tree induction: every point of the root box is covered by a leaf whose atom holds there. -/
theorem GTree.cover {T : TabData} : ∀ (t : GTree) (B : Box), t.Valid T B → ∀ x, B.Mem x → ∃ a : GAtom, a.Holds T x
  | .leaf a, _, h, x, hx => ⟨a, h x hx⟩
  | .node v m l r, B, h, x, hx => by
      rcases box_mem_split hx v m with h1 | h1
      · exact GTree.cover l _ h.1 x h1
      · exact GTree.cover r _ h.2 x h1

/-- **The global cover from a certificate tree.**  A valid tree over a box containing `domainAt R_d`, with a sound
    pair table, gives the field `cover` of `ExactFacts` for the concrete `InCollar`. -/
theorem cover_of_tree {T : TabData} (hT : TableSound T) (t : GTree) (B : Box)
    (hB : ∀ x, (domainAt Rd).Mem x → B.Mem x) (ht : t.Valid T B) :
    ∀ x, (domainAt Rd).Mem x → Admissible (sOf Rd) (tOf Rd) x → InCollar x := by
  intro x hx hadm
  obtain ⟨a, ha⟩ := t.cover B ht x (hB x hx)
  exact GAtom.sound hT hadm a ha

end FourSqExact
