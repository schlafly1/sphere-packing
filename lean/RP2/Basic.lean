/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Packings of the real projective plane `RP² = S² / ±` by congruent equilateral spherical
triangles.

An RP² triangle is represented by one of its two lifts `T`; the other lift is `T.neg`
(vertices `-v₀, -v₂, -v₁`, reordered to keep positive orientation).  A packing of RP² by `N`
triangles is a family `T : Fin N → SphericalTriangle` such that for `i ≠ j` both `T i, T j` and
`T i, -(T j)` have disjoint interiors.  `T i` and `-(T i)` are always disjoint
(`disjoint_self_neg`), so the `2N` lifts form an antipodally symmetric packing of S²
(`RP2Packing.lift_disjoint`).
-/
module

public import SphereTriangles.SeparationBound
public meta import SphereTriangles.SeparationBound
public import SphereTriangles.N8Classification
public meta import SphereTriangles.N8Classification

@[expose] public section

namespace SphereTriangles

open SphericalTriangle

namespace RP2

lemma dot_neg_left (x y : Vec3) : dot (-x) y = -dot x y := by
  unfold dot; simp only [Pi.neg_apply]; ring

lemma dot_neg_right (x y : Vec3) : dot x (-y) = -dot x y := by
  unfold dot; simp only [Pi.neg_apply]; ring

lemma dot_neg_neg (x y : Vec3) : dot (-x) (-y) = dot x y := by
  rw [dot_neg_left, dot_neg_right, neg_neg]

lemma det3_neg_swap (a b c : Vec3) : det3 (-a) (-c) (-b) = det3 a b c := by
  unfold det3 dot cross; simp only [Pi.neg_apply]
  simp [Matrix.vecHead, Matrix.vecTail]; ring

/-- The antipodal lift of a spherical triangle. -/
def neg (T : SphericalTriangle) : SphericalTriangle where
  v := ![-T.v 0, -T.v 2, -T.v 1]
  unit_vertices := by
    intro k
    fin_cases k
    · simpa [dot_neg_neg] using T.unit_vertices 0
    · simpa [dot_neg_neg] using T.unit_vertices 2
    · simpa [dot_neg_neg] using T.unit_vertices 1
  pos_oriented := by
    have := T.pos_oriented
    simpa [det3_neg_swap] using this

@[simp] lemma neg_v0 (T : SphericalTriangle) : (neg T).v 0 = -T.v 0 := rfl
@[simp] lemma neg_v1 (T : SphericalTriangle) : (neg T).v 1 = -T.v 2 := rfl
@[simp] lemma neg_v2 (T : SphericalTriangle) : (neg T).v 2 = -T.v 1 := rfl

lemma neg_equilateral {T : SphericalTriangle} {c : ℝ} (hT : T.IsEquilateralWithEdgeCos c) :
    (neg T).IsEquilateralWithEdgeCos c := by
  obtain ⟨h01, h12, h20⟩ := hT
  refine ⟨?_, ?_, ?_⟩
  · simp only [neg_v0, neg_v1, dot_neg_neg]; rw [dot_comm]; exact h20
  · simp only [neg_v1, neg_v2, dot_neg_neg]; rw [dot_comm]; exact h12
  · simp only [neg_v2, neg_v0, dot_neg_neg]; rw [dot_comm]; exact h01

lemma neg_en0 (T : SphericalTriangle) (x : Vec3) :
    dot ((neg T).edgeNormal 0) x = dot (T.edgeNormal 0) (-x) := by
  simp only [edgeNormal_zero, neg_v1, neg_v2]
  unfold dot cross; simp [Matrix.vecHead, Matrix.vecTail]; ring

lemma neg_en1 (T : SphericalTriangle) (x : Vec3) :
    dot ((neg T).edgeNormal 1) x = dot (T.edgeNormal 2) (-x) := by
  simp only [edgeNormal_one, edgeNormal_two, neg_v2, neg_v0]
  unfold dot cross; simp [Matrix.vecHead, Matrix.vecTail]; ring

lemma neg_en2 (T : SphericalTriangle) (x : Vec3) :
    dot ((neg T).edgeNormal 2) x = dot (T.edgeNormal 1) (-x) := by
  simp only [edgeNormal_one, edgeNormal_two, neg_v0, neg_v1]
  unfold dot cross; simp [Matrix.vecHead, Matrix.vecTail]; ring

lemma mem_neg_iff (T : SphericalTriangle) (x : Vec3) :
    x ∈ (neg T).openInterior ↔ -x ∈ T.openInterior := by
  constructor
  · rintro ⟨hs, hk⟩
    refine ⟨by simpa [UnitSphere, dot_neg_neg] using hs, ?_⟩
    intro k
    fin_cases k
    · have h := hk 0; rw [neg_en0] at h; exact h
    · have h := hk 2; rw [neg_en2] at h; exact h
    · have h := hk 1; rw [neg_en1] at h; exact h
  · rintro ⟨hs, hk⟩
    refine ⟨by simpa [UnitSphere, dot_neg_neg] using hs, ?_⟩
    intro k
    fin_cases k
    · show 0 < dot ((neg T).edgeNormal 0) x
      rw [neg_en0]; exact hk 0
    · show 0 < dot ((neg T).edgeNormal 1) x
      rw [neg_en1]; exact hk 2
    · show 0 < dot ((neg T).edgeNormal 2) x
      rw [neg_en2]; exact hk 1

lemma mem_neg_neg_iff (T : SphericalTriangle) (x : Vec3) :
    x ∈ (neg (neg T)).openInterior ↔ x ∈ T.openInterior := by
  rw [mem_neg_iff, mem_neg_iff, neg_neg]

/-- A triangle and its antipode never overlap. -/
theorem disjoint_self_neg (T : SphericalTriangle) : DisjointInteriors T (neg T) := by
  rw [DisjointInteriors, Set.disjoint_left]
  intro x hx hn
  rw [mem_neg_iff] at hn
  have h1 := hx.2 0
  have h2 := hn.2 0
  rw [dot_neg_right] at h2
  linarith

lemma disjoint_neg_comm {S T : SphericalTriangle} (h : DisjointInteriors S (neg T)) :
    DisjointInteriors T (neg S) := by
  rw [DisjointInteriors, Set.disjoint_left] at h ⊢
  intro x hx hn
  rw [mem_neg_iff] at hn
  exact h hn (by rw [mem_neg_iff, neg_neg]; exact hx)

lemma disjoint_neg_neg {S T : SphericalTriangle} (h : DisjointInteriors S T) :
    DisjointInteriors (neg S) (neg T) := by
  rw [DisjointInteriors, Set.disjoint_left] at h ⊢
  intro x hx hn
  rw [mem_neg_iff] at hx hn
  exact h hx hn

lemma disjoint_of_neg_neg_right {S T : SphericalTriangle} (h : DisjointInteriors S T) :
    DisjointInteriors S (neg (neg T)) := by
  rw [DisjointInteriors, Set.disjoint_left] at h ⊢
  intro x hx hn
  rw [mem_neg_neg_iff] at hn
  exact h hx hn

lemma disjoint_neg_neg_right_iff {S T : SphericalTriangle} :
    DisjointInteriors S (neg (neg T)) ↔ DisjointInteriors S T := by
  simp only [DisjointInteriors, Set.disjoint_left, mem_neg_neg_iff]

/-- A unit vector orthogonal to all three vertices of a triangle is impossible. -/
lemma dot_self_eq_zero_of_orth (T : SphericalTriangle) (n : Vec3)
    (h : ∀ k, dot n (T.v k) = 0) : dot n n = 0 := by
  have hid := cramer3_identity (T.v 0) (T.v 1) (T.v 2) n n
  rw [h 0, h 1, h 2] at hid
  have hD := T.pos_oriented
  have : det3 (T.v 0) (T.v 1) (T.v 2) * dot n n = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · exact h0

/-- **Weak plane separation.** A nonzero normal with `n·T₁ ≥ 0` and `n·T₂ ≤ 0` on the
    vertices separates the open interiors. -/
theorem disjoint_of_weak_sep (T₁ T₂ : SphericalTriangle) (n : Vec3) (hn : dot n n ≠ 0)
    (h₁ : ∀ k, 0 ≤ dot n (T₁.v k)) (h₂ : ∀ k, dot n (T₂.v k) ≤ 0) :
    DisjointInteriors T₁ T₂ := by
  rw [DisjointInteriors, Set.disjoint_left]
  intro x hx₁ hx₂
  have hle : dot n x ≤ 0 := dot_nonpos_of_mem_openInterior T₂ n h₂ hx₂
  have hid := cramer3_identity (T₁.v 0) (T₁.v 1) (T₁.v 2) n x
  have e0 := hx₁.2 0
  have e1 := hx₁.2 1
  have e2 := hx₁.2 2
  simp only [edgeNormal_zero, edgeNormal_one, edgeNormal_two] at e0 e1 e2
  have hD := T₁.pos_oriented
  have p0 := mul_nonneg e0.le (h₁ 0)
  have p1 := mul_nonneg e1.le (h₁ 1)
  have p2 := mul_nonneg e2.le (h₁ 2)
  have hsum : det3 (T₁.v 0) (T₁.v 1) (T₁.v 2) * dot n x = 0 := by
    have : 0 ≤ det3 (T₁.v 0) (T₁.v 1) (T₁.v 2) * dot n x := by linarith
    nlinarith
  have z0 : dot n (T₁.v 0) = 0 := by
    have : dot (cross (T₁.v 1) (T₁.v 2)) x * dot n (T₁.v 0) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have z1 : dot n (T₁.v 1) = 0 := by
    have : dot (cross (T₁.v 2) (T₁.v 0)) x * dot n (T₁.v 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have z2 : dot n (T₁.v 2) = 0 := by
    have : dot (cross (T₁.v 0) (T₁.v 1)) x * dot n (T₁.v 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  apply hn
  apply dot_self_eq_zero_of_orth T₁ n
  intro k; fin_cases k
  · exact z0
  · exact z1
  · exact z2

end RP2

/-- A packing of RP² by `N` congruent equilateral triangles with edge cosine `c`. -/
structure RP2Packing (N : ℕ) (c : ℝ) where
  triangles : Fin N → SphericalTriangle
  equilateral : ∀ i, (triangles i).IsEquilateralWithEdgeCos c
  disjoint : ∀ i j, i ≠ j → DisjointInteriors (triangles i) (triangles j)
  disjoint_neg : ∀ i j, i ≠ j → DisjointInteriors (triangles i) (RP2.neg (triangles j))

namespace RP2Packing

open RP2

variable {N : ℕ} {c : ℝ}

/-- The `2N` lifts to S². -/
def lift (P : RP2Packing N c) (p : Fin N × Bool) : SphericalTriangle :=
  if p.2 then neg (P.triangles p.1) else P.triangles p.1

/-- The lifts form a packing of S². -/
theorem lift_disjoint (P : RP2Packing N c) {p q : Fin N × Bool} (hpq : p ≠ q) :
    DisjointInteriors (P.lift p) (P.lift q) := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  by_cases hij : i = j
  · subst hij
    have hab : a ≠ b := fun h => hpq (by rw [h])
    cases a <;> cases b
    · exact absurd rfl hab
    · simpa [lift] using disjoint_self_neg (P.triangles i)
    · simpa [lift] using (disjoint_self_neg (P.triangles i)).symm
    · exact absurd rfl hab
  · cases a <;> cases b
    · simpa [lift] using P.disjoint i j hij
    · simpa [lift] using P.disjoint_neg i j hij
    · simpa [lift] using (P.disjoint_neg j i (Ne.symm hij)).symm
    · simpa [lift] using disjoint_neg_neg (P.disjoint i j hij)

theorem lift_equilateral (P : RP2Packing N c) (p : Fin N × Bool) :
    (P.lift p).IsEquilateralWithEdgeCos c := by
  obtain ⟨i, a⟩ := p
  cases a
  · simpa [lift] using P.equilateral i
  · simpa [lift] using neg_equilateral (P.equilateral i)

/-- Restriction along an injection. -/
def restrict {M : ℕ} (P : RP2Packing N c) (f : Fin M → Fin N) (hf : Function.Injective f) :
    RP2Packing M c where
  triangles i := P.triangles (f i)
  equilateral i := P.equilateral (f i)
  disjoint i j hij := P.disjoint _ _ (fun h => hij (hf h))
  disjoint_neg i j hij := P.disjoint_neg _ _ (fun h => hij (hf h))

end RP2Packing

end SphereTriangles
