/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RP², N = 3: classification of the optimal (`θ = 90°`) packings (Conjecture 10.7 of the
announcement, now a theorem).

Every optimal RP² packing of three triangles is
* a **fan** (`IsFan`): some RP² vertex is common to all three triangles;
* a **hybrid** (`IsHybrid`): exactly one of the three pairs shares an RP² vertex; or
* a **pinwheel** (`IsPinwheel`): no pair shares an RP² vertex.

Proof (`rp2_n3_classification`):
* `sss_fan`: if all three pairs share a vertex, some vertex is common to all three.
  Distinct axes of one octant frame are orthogonal, so if the three shared axes are distinct,
  each of them is orthogonal to the other two and lies in all three frames.
* `no_SSM`: if `Tᵢ` shares a vertex with `Tⱼ` and with `Tₖ`, then `Tⱼ` and `Tₖ` share one too.
  In the frame `(p, q, r)` of `Tᵢ` (`p` shared with `Tⱼ`, `q` with `Tₖ`) the other two vertices
  of `Tⱼ` form a quarter-wedge in `p⊥` and those of `Tₖ` one in `q⊥`.  The real lemma `ssm_rot`
  produces, in each sign case, an explicit point in the open cones of two lifts of different
  triangles (cleared-denominator polynomial witnesses with positive coefficients).
Existence of all three types: `n3Fan`, `n3Hybrid` (exact rational example), `pinwheel` (N3).
-/
module

public import RP2.N3
public meta import RP2.N3

@[expose] public section

namespace SphereTriangles

open SphericalTriangle N8

namespace RP2

/-! ### Definitions -/

/-- `S` and `T` share an RP² vertex: some vertex of `S` is `±` some vertex of `T`. -/
def SharesVertex (S T : SphericalTriangle) : Prop :=
  ∃ k l : Fin 3, S.v k = T.v l ∨ S.v k = -T.v l

variable {c : ℝ}

/-- Fan: an RP² vertex common to all three triangles. -/
def IsFan (P : RP2Packing 3 c) : Prop :=
  ∃ p : Vec3, ∀ i, ∃ k, (P.triangles i).v k = p ∨ (P.triangles i).v k = -p

/-- Hybrid: exactly one of the three pairs shares an RP² vertex. -/
def IsHybrid (P : RP2Packing 3 c) : Prop :=
  (SharesVertex (P.triangles 0) (P.triangles 1) ∧ ¬SharesVertex (P.triangles 0) (P.triangles 2) ∧
      ¬SharesVertex (P.triangles 1) (P.triangles 2)) ∨
    (¬SharesVertex (P.triangles 0) (P.triangles 1) ∧ SharesVertex (P.triangles 0) (P.triangles 2) ∧
      ¬SharesVertex (P.triangles 1) (P.triangles 2)) ∨
    (¬SharesVertex (P.triangles 0) (P.triangles 1) ∧ ¬SharesVertex (P.triangles 0) (P.triangles 2) ∧
      SharesVertex (P.triangles 1) (P.triangles 2))

/-- Pinwheel: no pair shares an RP² vertex. -/
def IsPinwheel (P : RP2Packing 3 c) : Prop :=
  ¬SharesVertex (P.triangles 0) (P.triangles 1) ∧ ¬SharesVertex (P.triangles 0) (P.triangles 2) ∧
    ¬SharesVertex (P.triangles 1) (P.triangles 2)

/-! ### Small algebra -/

lemma dcomm (u v : Vec3) : dot u v = dot v u := by unfold dot; ring

lemma dsub_self (a b : Vec3) : dot (a - b) (a - b) = dot a a + dot b b - 2 * dot a b := by
  unfold dot; simp only [Pi.sub_apply]; ring

lemma eq_of_dsub_zero {a b : Vec3} (h : dot (a - b) (a - b) = 0) : a = b := by
  have h0 := mul_self_nonneg ((a - b) 0)
  have h1 := mul_self_nonneg ((a - b) 1)
  have h2 := mul_self_nonneg ((a - b) 2)
  unfold dot at h
  have e0 : (a - b) 0 = 0 := by nlinarith
  have e1 : (a - b) 1 = 0 := by nlinarith
  have e2 : (a - b) 2 = 0 := by nlinarith
  funext j
  fin_cases j
  · simpa [sub_eq_zero] using e0
  · simpa [sub_eq_zero] using e1
  · simpa [sub_eq_zero] using e2

lemma dot_comb (y p q r : Vec3) (x1 x2 x3 : ℝ) :
    dot y (x1 • p + x2 • q + x3 • r) = x1 * dot p y + x2 * dot q y + x3 * dot r y := by
  unfold dot; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- `±1` from a Boolean (`false ↦ 1`, `true ↦ -1`). -/
def sgn (s : Bool) : ℝ := if s then -1 else 1

lemma sgn_mul_self (s : Bool) : sgn s * sgn s = 1 := by cases s <;> norm_num [sgn]

lemma sgn_not (s : Bool) : sgn (!s) = -sgn s := by cases s <;> norm_num [sgn]

lemma sdot (s t : ℝ) (x y : Vec3) : dot (s • x) (t • y) = s * t * dot x y := by
  rw [dot_smul_left', dot_smul_right']; ring

lemma sq_sdot (s t : Bool) (x y : Vec3) : dot (sgn s • x) (sgn t • y) ^ 2 = dot x y ^ 2 := by
  rw [sdot]
  have h1 := sgn_mul_self s
  have h2 := sgn_mul_self t
  calc (sgn s * sgn t * dot x y) ^ 2 = (sgn s * sgn s) * (sgn t * sgn t) * dot x y ^ 2 := by ring
    _ = dot x y ^ 2 := by rw [h1, h2]; ring

lemma unit_sgn (s : Bool) {x : Vec3} (hx : dot x x = 1) : dot (sgn s • x) (sgn s • x) = 1 := by
  rw [sdot, sgn_mul_self, hx]; ring

lemma sgn_false_smul (v : Vec3) : sgn false • v = v := by simp [sgn]

lemma sgn_of_pm {v w : Vec3} (h : v = w ∨ v = -w) : ∃ s : Bool, v = sgn s • w := by
  rcases h with h | h
  · exact ⟨false, by simp [sgn, h]⟩
  · exact ⟨true, by simp [sgn, h]⟩

lemma pm_symm {v w : Vec3} (h : v = w ∨ v = -w) : w = v ∨ w = -v := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_neg _).symm

lemma pm_trans {u v w : Vec3} (h1 : u = v ∨ u = -v) (h2 : v = w ∨ v = -w) : u = w ∨ u = -w := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg _)

lemma dot_sq_of_pm {v w : Vec3} (hw : dot w w = 1) (h : v = w ∨ v = -w) : dot v w ^ 2 = 1 := by
  rcases h with rfl | rfl
  · rw [hw]; norm_num
  · rw [dot_neg_left, hw]; norm_num

lemma pm_of_dot_sq {v w : Vec3} (hv : dot v v = 1) (hw : dot w w = 1) (h : dot v w ^ 2 = 1) :
    v = w ∨ v = -w := by
  have hf : (dot v w - 1) * (dot v w + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 hf with h1 | h1
  · left; apply eq_of_dsub_zero; rw [dsub_self, hv, hw]; linarith
  · right; apply eq_of_dsub_zero; rw [dsub_self, hv, dot_neg_neg, hw, dot_neg_right]; linarith

/-- For unit vectors, sharing an RP² vertex is `⟨v, w⟩² = 1`. -/
lemma sharesVertex_iff {S T : SphericalTriangle} :
    SharesVertex S T ↔ ∃ k l : Fin 3, dot (S.v k) (T.v l) ^ 2 = 1 := by
  constructor
  · rintro ⟨k, l, h⟩; exact ⟨k, l, dot_sq_of_pm (T.unit_vertices l) h⟩
  · rintro ⟨k, l, h⟩; exact ⟨k, l, pm_of_dot_sq (S.unit_vertices k) (T.unit_vertices l) h⟩

lemma sharesVertex_symm {S T : SphericalTriangle} (h : SharesVertex S T) : SharesVertex T S := by
  obtain ⟨k, l, h⟩ := h; exact ⟨l, k, pm_symm h⟩

/-! ### Index bookkeeping on `Fin 3` -/

lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

lemma exists_third (a b : Fin 3) (h : a ≠ b) : ∃ c, a ≠ c ∧ b ≠ c := by
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    first
    | exact absurd rfl h
    | exact ⟨0, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩

lemma exists_two (a : Fin 3) : ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rcases fin3_cases a with rfl | rfl | rfl
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨2, 0, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

lemma fin3_cover {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {Q : Fin 3 → Prop}
    (ha : Q a) (hb : Q b) (hc : Q c) : ∀ k, Q k := by
  intro k
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases c with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hac
    | exact absurd rfl hbc
    | assumption

/-! ### Frame lemmas for octants -/

section Frame

variable {T : SphericalTriangle} (hT : T.IsEquilateralWithEdgeCos 0)
include hT

lemma oct_orth {k l : Fin 3} (h : k ≠ l) : dot (T.v k) (T.v l) = 0 := by
  obtain ⟨h01, h12, h20⟩ := hT
  rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases l with rfl | rfl | rfl <;>
    first
    | exact absurd rfl h
    | exact h01
    | exact h12
    | exact h20
    | (rw [dcomm]; exact h01)
    | (rw [dcomm]; exact h12)
    | (rw [dcomm]; exact h20)

/-- Parseval in an octant frame, for any ordering of the three vertices. -/
lemma parseval3 {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y : Vec3) :
    dot (T.v a) x * dot (T.v a) y + dot (T.v b) x * dot (T.v b) y +
      dot (T.v c) x * dot (T.v c) y = dot x y := by
  have h := oct_parseval hT x y
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases c with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hac
    | exact absurd rfl hbc
    | linarith

end Frame

/-! ### SSS ⇒ fan -/

/-- **SSS ⇒ fan.** Three octants that pairwise share an RP² vertex have a common one. -/
theorem sss_fan {A B C : SphericalTriangle} (hA : A.IsEquilateralWithEdgeCos 0)
    (hB : B.IsEquilateralWithEdgeCos 0) (hC : C.IsEquilateralWithEdgeCos 0)
    (h1 : SharesVertex A B) (h2 : SharesVertex A C) (h3 : SharesVertex B C) :
    ∃ p : Vec3, (∃ k, A.v k = p ∨ A.v k = -p) ∧ (∃ k, B.v k = p ∨ B.v k = -p) ∧
      (∃ k, C.v k = p ∨ C.v k = -p) := by
  obtain ⟨a, b, hab⟩ := h1
  obtain ⟨a', c, hac⟩ := h2
  obtain ⟨b', c', hbc⟩ := h3
  by_cases e1 : a = a'
  · subst e1
    exact ⟨A.v a, ⟨a, Or.inl rfl⟩, ⟨b, pm_symm hab⟩, ⟨c, pm_symm hac⟩⟩
  by_cases e2 : b = b'
  · subst e2
    exact ⟨B.v b, ⟨a, hab⟩, ⟨b, Or.inl rfl⟩, ⟨c', pm_symm hbc⟩⟩
  by_cases e3 : c = c'
  · subst e3
    exact ⟨C.v c, ⟨a', hac⟩, ⟨b', pm_trans hbc (Or.inl rfl)⟩, ⟨c, Or.inl rfl⟩⟩
  -- the three shared axes are distinct, hence pairwise orthogonal
  have o1 : dot (A.v a) (B.v b') = 0 := by
    have h0 := oct_orth hB e2
    rcases hab with h | h <;> rw [h]
    · exact h0
    · rw [dot_neg_left, h0]; ring
  have o2 : dot (A.v a') (B.v b') = 0 := by
    have h0 := oct_orth hC e3
    rcases hac with h | h <;> rcases hbc with h' | h' <;> rw [h, h']
    · exact h0
    · rw [dot_neg_right, h0]; ring
    · rw [dot_neg_left, h0]; ring
    · rw [dot_neg_neg, h0]
  obtain ⟨a'', ha1, ha2⟩ := exists_third a a' e1
  have par := parseval3 hA e1 ha1 ha2 (B.v b') (B.v b')
  rw [o1, o2, B.unit_vertices b'] at par
  have hsq : dot (A.v a'') (B.v b') ^ 2 = 1 := by nlinarith
  exact ⟨B.v b', ⟨a'', pm_of_dot_sq (A.unit_vertices a'') (B.unit_vertices b') hsq⟩,
    ⟨b', Or.inl rfl⟩, ⟨c', pm_symm hbc⟩⟩

/-! ### The real core of SSM -/

/-- Open cone of `A` in the coordinates `x = (⟨p,x⟩, ⟨q,x⟩, ⟨r,x⟩)`. -/
def inA (x1 x2 x3 : ℝ) : Prop := 0 < x1 ∧ 0 < x2 ∧ 0 < x3

/-- Open cone of `B` (vertices `p`, `u₁ q + u₂ r`, `w₁ q + w₂ r`). -/
def inB (u1 u2 w1 w2 x1 x2 x3 : ℝ) : Prop :=
  0 < x1 ∧ 0 < x2 * u1 + x3 * u2 ∧ 0 < x2 * w1 + x3 * w2

/-- Open cone of `C` (vertices `q`, `g₁ p + g₂ r`, `h₁ p + h₂ r`). -/
def inC (g1 g2 h1 h2 x1 x2 x3 : ℝ) : Prop :=
  0 < x2 ∧ 0 < x1 * g1 + x3 * g2 ∧ 0 < x1 * h1 + x3 * h2

/-- Open cone of `-C`. -/
def inNC (g1 g2 h1 h2 x1 x2 x3 : ℝ) : Prop :=
  x2 < 0 ∧ x1 * g1 + x3 * g2 < 0 ∧ x1 * h1 + x3 * h2 < 0

/-- The SSM witnesses in normal form: `B`-wedge `(cb, sb), (-sb, cb)`, `C`-wedge `(sc, cc), (cc, -sc)`. -/
lemma ssm_rot (cb sb cc sc : ℝ) (hb : cb * cb + sb * sb = 1) (hc : cc * cc + sc * sc = 1)
    (n1 : cb ≠ 0) (n2 : sb ≠ 0) (n3 : cc ≠ 0) (n4 : sc ≠ 0) :
    ∃ x1 x2 x3 : ℝ,
      (inA x1 x2 x3 ∧ inB cb sb (-sb) cb x1 x2 x3) ∨
      (inA x1 x2 x3 ∧ inC sc cc cc (-sc) x1 x2 x3) ∨
      (inB cb sb (-sb) cb x1 x2 x3 ∧ inC sc cc cc (-sc) x1 x2 x3) ∨
      (inB cb sb (-sb) cb x1 x2 x3 ∧ inNC sc cc cc (-sc) x1 x2 x3) := by
  unfold inA inB inC inNC
  have sb1 : sb < 2 := by nlinarith
  have sb2 : -2 < sb := by nlinarith
  have sc1 : sc < 2 := by nlinarith
  have sc2 : -2 < sc := by nlinarith
  have eb : cb * cb * cb + cb * sb * sb = cb := by linear_combination cb * hb
  have ec : cc * cc * cc + cc * sc * sc = cc := by linear_combination cc * hc
  rcases lt_or_gt_of_ne n1 with hcb | hcb
  · rcases lt_or_gt_of_ne n3 with hcc | hcc
    · -- cos b < 0, cos c < 0: a lift of `B` meets a lift of `C`
      obtain ⟨P, hP, rfl⟩ : ∃ P, 0 < P ∧ cb = -P := ⟨-cb, by linarith, by ring⟩
      obtain ⟨U, hU, rfl⟩ : ∃ U, 0 < U ∧ cc = -U := ⟨-cc, by linarith, by ring⟩
      rcases lt_or_gt_of_ne n2 with hsb | hsb <;> rcases lt_or_gt_of_ne n4 with hsc | hsc
      · -- sb < 0, sc < 0
        obtain ⟨Q, hQ, rfl⟩ : ∃ Q, 0 < Q ∧ sb = -Q := ⟨-sb, by linarith, by ring⟩
        obtain ⟨V, hV, rfl⟩ : ∃ V, 0 < V ∧ sc = -V := ⟨-sc, by linarith, by ring⟩
        refine ⟨P * Q * V + U * (P * Q + P ^ 2 + Q ^ 2), -(P * Q * V),
          -(V * (P * Q + P ^ 2 + Q ^ 2)), Or.inr (Or.inr (Or.inr ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩))⟩
        · positivity
        · ring_nf; positivity
        · ring_nf; positivity
        · have : 0 < P * Q * V := by positivity
          linarith
        · have : 0 < P * Q * V ^ 2 := by positivity
          nlinarith
        · have : 0 < P ^ 2 * U ^ 2 + P ^ 2 * V ^ 2 + P * Q * U ^ 2 + P * Q * U * V +
            P * Q * V ^ 2 + Q ^ 2 * U ^ 2 + Q ^ 2 * V ^ 2 := by positivity
          nlinarith
      · -- sb < 0, sc > 0
        obtain ⟨Q, hQ, rfl⟩ : ∃ Q, 0 < Q ∧ sb = -Q := ⟨-sb, by linarith, by ring⟩
        refine ⟨Q * sc, Q * sc, -(Q * sc + P * sc + Q * U),
          Or.inr (Or.inr (Or.inl ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩))⟩
        · positivity
        · ring_nf; positivity
        · ring_nf; positivity
        · positivity
        · ring_nf; positivity
        · ring_nf; positivity
      · -- sb > 0, sc < 0
        refine ⟨1, -1, 0, Or.inr (Or.inr (Or.inr ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩))⟩ <;> linarith
      · -- sb > 0, sc > 0
        refine ⟨U * sb, -(2 * sc * (2 * P + 2 * sb)), 2 * sc * sb,
          Or.inr (Or.inr (Or.inr ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩))⟩
        · positivity
        · ring_nf; positivity
        · ring_nf; positivity
        · have : 0 < sc * (2 * P + 2 * sb) := by positivity
          linarith
        · have : 0 < sb * U * sc := by positivity
          nlinarith
        · have : 0 < sb * U ^ 2 + 2 * sb * sc ^ 2 := by positivity
          nlinarith
    · -- cos c > 0: `A` meets `C`
      rcases lt_or_gt_of_ne n4 with hsc | hsc
      · refine ⟨cc + cc / 2 * sc, 1, -sc + cc / 2 * cc, Or.inr (Or.inl ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩)⟩
        · nlinarith
        · norm_num
        · nlinarith
        · norm_num
        · nlinarith
        · nlinarith
      · refine ⟨sc + cc / 2 * cc, 1, cc - cc / 2 * sc, Or.inr (Or.inl ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩)⟩
        · nlinarith
        · norm_num
        · nlinarith
        · norm_num
        · nlinarith
        · nlinarith
  · -- cos b > 0: `A` meets `B`
    rcases lt_or_gt_of_ne n2 with hsb | hsb
    · refine ⟨1, -sb + cb / 2 * cb, cb + cb / 2 * sb, Or.inl ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
      · norm_num
      · nlinarith
      · nlinarith
      · norm_num
      · nlinarith
      · nlinarith
    · refine ⟨1, cb - cb / 2 * sb, sb + cb / 2 * cb, Or.inl ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
      · norm_num
      · nlinarith
      · nlinarith
      · norm_num
      · nlinarith
      · nlinarith

/-- Two orthonormal vectors in the plane: `w = ±(-u₂, u₁)`. -/
lemma orth2 {u1 u2 w1 w2 : ℝ} (hu : u1 * u1 + u2 * u2 = 1) (hw : w1 * w1 + w2 * w2 = 1)
    (huw : u1 * w1 + u2 * w2 = 0) : (w1 = -u2 ∧ w2 = u1) ∨ (w1 = u2 ∧ w2 = -u1) := by
  have hD : (u1 * w2 - u2 * w1) ^ 2 = 1 := by
    have : (u1 * w2 - u2 * w1) ^ 2 =
        (u1 * u1 + u2 * u2) * (w1 * w1 + w2 * w2) - (u1 * w1 + u2 * w2) ^ 2 := by ring
    rw [this, hu, hw, huw]; ring
  have hf : (u1 * w2 - u2 * w1 - 1) * (u1 * w2 - u2 * w1 + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 hf with h | h
  · left
    have h0 : (w1 + u2) ^ 2 + (w2 - u1) ^ 2 = 0 := by nlinarith
    have a1 : (w1 + u2) ^ 2 = 0 := by nlinarith [sq_nonneg (w1 + u2), sq_nonneg (w2 - u1)]
    have a2 : (w2 - u1) ^ 2 = 0 := by nlinarith [sq_nonneg (w1 + u2), sq_nonneg (w2 - u1)]
    constructor
    · linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 a1]
    · linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 a2]
  · right
    have h0 : (w1 - u2) ^ 2 + (w2 + u1) ^ 2 = 0 := by nlinarith
    have a1 : (w1 - u2) ^ 2 = 0 := by nlinarith [sq_nonneg (w1 - u2), sq_nonneg (w2 + u1)]
    have a2 : (w2 + u1) ^ 2 = 0 := by nlinarith [sq_nonneg (w1 - u2), sq_nonneg (w2 + u1)]
    constructor
    · linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 a1]
    · linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 a2]

/-- The SSM witnesses for arbitrary orthonormal wedge data. -/
lemma ssm_core (u1 u2 w1 w2 g1 g2 h1 h2 : ℝ)
    (hu : u1 * u1 + u2 * u2 = 1) (hw : w1 * w1 + w2 * w2 = 1) (huw : u1 * w1 + u2 * w2 = 0)
    (hg : g1 * g1 + g2 * g2 = 1) (hh : h1 * h1 + h2 * h2 = 1) (hgh : g1 * h1 + g2 * h2 = 0)
    (nu : u2 ≠ 0) (nw : w2 ≠ 0) (ng : g2 ≠ 0) (nh : h2 ≠ 0) :
    ∃ x1 x2 x3 : ℝ,
      (inA x1 x2 x3 ∧ inB u1 u2 w1 w2 x1 x2 x3) ∨
      (inA x1 x2 x3 ∧ inC g1 g2 h1 h2 x1 x2 x3) ∨
      (inB u1 u2 w1 w2 x1 x2 x3 ∧ inC g1 g2 h1 h2 x1 x2 x3) ∨
      (inB u1 u2 w1 w2 x1 x2 x3 ∧ inNC g1 g2 h1 h2 x1 x2 x3) := by
  -- normal form of the two wedges
  obtain ⟨cb, sb, eB, hb, n1, n2⟩ : ∃ cb sb : ℝ,
      (∀ x1 x2 x3, inB cb sb (-sb) cb x1 x2 x3 → inB u1 u2 w1 w2 x1 x2 x3) ∧
      cb * cb + sb * sb = 1 ∧ cb ≠ 0 ∧ sb ≠ 0 := by
    rcases orth2 hu hw huw with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · refine ⟨u1, u2, fun x1 x2 x3 h => ?_, hu, by rw [← e2]; exact nw, nu⟩
      unfold inB at h ⊢; rw [e1, e2]; exact h
    · refine ⟨u2, -u1, fun x1 x2 x3 h => ?_, by linarith, nu, by rw [e2] at nw; exact nw⟩
      unfold inB at h ⊢; rw [e1, e2]
      obtain ⟨a, b, c⟩ := h
      exact ⟨a, by linarith, by linarith⟩
  obtain ⟨cc, sc, eC, eN, hc, n3, n4⟩ : ∃ cc sc : ℝ,
      (∀ x1 x2 x3, inC sc cc cc (-sc) x1 x2 x3 → inC g1 g2 h1 h2 x1 x2 x3) ∧
      (∀ x1 x2 x3, inNC sc cc cc (-sc) x1 x2 x3 → inNC g1 g2 h1 h2 x1 x2 x3) ∧
      cc * cc + sc * sc = 1 ∧ cc ≠ 0 ∧ sc ≠ 0 := by
    rcases orth2 hg hh hgh with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · -- h = (-g₂, g₁): sc = -g₂, cc = g₁
      refine ⟨g1, -g2, fun x1 x2 x3 h => ?_, fun x1 x2 x3 h => ?_, by linarith,
        by rw [← e2]; exact nh, neg_ne_zero.2 ng⟩
      · unfold inC at h ⊢; rw [e1, e2]
        obtain ⟨a, b, c⟩ := h
        exact ⟨a, by linarith, by linarith⟩
      · unfold inNC at h ⊢; rw [e1, e2]
        obtain ⟨a, b, c⟩ := h
        exact ⟨a, by linarith, by linarith⟩
    · -- h = (g₂, -g₁): sc = g₁, cc = g₂
      refine ⟨g2, g1, fun x1 x2 x3 h => ?_, fun x1 x2 x3 h => ?_, by linarith, ng,
        by intro h0; apply nh; rw [e2, h0]; ring⟩
      · unfold inC at h ⊢; rw [e1, e2]
        obtain ⟨a, b, c⟩ := h
        exact ⟨a, by linarith, by linarith⟩
      · unfold inNC at h ⊢; rw [e1, e2]
        obtain ⟨a, b, c⟩ := h
        exact ⟨a, by linarith, by linarith⟩
  obtain ⟨x1, x2, x3, H⟩ := ssm_rot cb sb cc sc hb hc n1 n2 n3 n4
  refine ⟨x1, x2, x3, ?_⟩
  rcases H with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a, eB _ _ _ b⟩
  · exact Or.inr (Or.inl ⟨a, eC _ _ _ b⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨eB _ _ _ a, eC _ _ _ b⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨eB _ _ _ a, eN _ _ _ b⟩))

/-- The SSM witnesses as vectors, in the frame `(p, q, r)`. -/
lemma ssm_vectors (p q r β1 β2 γ1 γ2 : Vec3)
    (hpp : dot p p = 1) (hqq : dot q q = 1) (hrr : dot r r = 1)
    (hpq : dot p q = 0) (hpr : dot p r = 0) (hqr : dot q r = 0)
    (par : ∀ x y, dot p x * dot p y + dot q x * dot q y + dot r x * dot r y = dot x y)
    (b11 : dot β1 β1 = 1) (b22 : dot β2 β2 = 1) (b12 : dot β1 β2 = 0)
    (pb1 : dot p β1 = 0) (pb2 : dot p β2 = 0)
    (c11 : dot γ1 γ1 = 1) (c22 : dot γ2 γ2 = 1) (c12 : dot γ1 γ2 = 0)
    (qc1 : dot q γ1 = 0) (qc2 : dot q γ2 = 0)
    (nu : dot r β1 ≠ 0) (nw : dot r β2 ≠ 0) (ng : dot r γ1 ≠ 0) (nh : dot r γ2 ≠ 0) :
    ∃ X : Vec3, 
      (0 < dot p X ∧ 0 < dot q X ∧ 0 < dot r X ∧ 0 < dot β1 X ∧ 0 < dot β2 X) ∨
      (0 < dot p X ∧ 0 < dot q X ∧ 0 < dot r X ∧ 0 < dot γ1 X ∧ 0 < dot γ2 X) ∨
      (0 < dot p X ∧ 0 < dot β1 X ∧ 0 < dot β2 X ∧ 0 < dot q X ∧ 0 < dot γ1 X ∧ 0 < dot γ2 X) ∨
      (0 < dot p X ∧ 0 < dot β1 X ∧ 0 < dot β2 X ∧ dot q X < 0 ∧ dot γ1 X < 0 ∧
        dot γ2 X < 0) := by
  have e11 := par β1 β1
  have e22 := par β2 β2
  have e12 := par β1 β2
  have f11 := par γ1 γ1
  have f22 := par γ2 γ2
  have f12 := par γ1 γ2
  simp only [pb1, pb2, b11, b22, b12] at e11 e22 e12
  simp only [qc1, qc2, c11, c22, c12] at f11 f22 f12
  obtain ⟨x1, x2, x3, H⟩ := ssm_core (dot q β1) (dot r β1) (dot q β2) (dot r β2)
    (dot p γ1) (dot r γ1) (dot p γ2) (dot r γ2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    nu nw ng nh
  refine ⟨x1 • p + x2 • q + x3 • r, ?_⟩
  have ep : dot p (x1 • p + x2 • q + x3 • r) = x1 := by
    rw [dot_comb, hpp, dcomm q p, hpq, dcomm r p, hpr]; ring
  have eq' : dot q (x1 • p + x2 • q + x3 • r) = x2 := by
    rw [dot_comb, hpq, hqq, dcomm r q, hqr]; ring
  have er : dot r (x1 • p + x2 • q + x3 • r) = x3 := by
    rw [dot_comb, hpr, hqr, hrr]; ring
  have eb1 : dot β1 (x1 • p + x2 • q + x3 • r) = x2 * dot q β1 + x3 * dot r β1 := by
    rw [dot_comb, pb1]; ring
  have eb2 : dot β2 (x1 • p + x2 • q + x3 • r) = x2 * dot q β2 + x3 * dot r β2 := by
    rw [dot_comb, pb2]; ring
  have ec1 : dot γ1 (x1 • p + x2 • q + x3 • r) = x1 * dot p γ1 + x3 * dot r γ1 := by
    rw [dot_comb, qc1]; ring
  have ec2 : dot γ2 (x1 • p + x2 • q + x3 • r) = x1 * dot p γ2 + x3 * dot r γ2 := by
    rw [dot_comb, qc2]; ring
  rw [ep, eq', er, eb1, eb2, ec1, ec2]
  unfold inA inB inC inNC at H
  rcases H with ⟨⟨a1, a2, a3⟩, b0, b1, b2⟩ | ⟨⟨a1, a2, a3⟩, c0, c1, c2⟩ |
      ⟨⟨b0, b1, b2⟩, c0, c1, c2⟩ | ⟨⟨b0, b1, b2⟩, c0, c1, c2⟩
  · exact Or.inl ⟨a1, a2, a3, b1, b2⟩
  · exact Or.inr (Or.inl ⟨a1, a2, a3, c1, c2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b0, b1, b2, c0, c1, c2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨b0, b1, b2, c0, c1, c2⟩))

/-! ### From cones to the packing -/

lemma lift_cone {N : ℕ} (P : RP2Packing N 0) (i : Fin N) (s : Bool) (x : Vec3)
    (h : ∀ m, 0 < sgn s * dot ((P.triangles i).v m) x) :
    ∀ m, 0 < dot ((P.lift (i, s)).v m) x := by
  cases s
  · intro m; have := h m; simpa [RP2Packing.lift, sgn] using this
  · have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [sgn, ite_true] at h0 h1 h2
    intro m
    fin_cases m
    · show 0 < dot ((neg (P.triangles i)).v 0) x
      rw [neg_v0, dot_neg_left]; linarith
    · show 0 < dot ((neg (P.triangles i)).v 1) x
      rw [neg_v1, dot_neg_left]; linarith
    · show 0 < dot ((neg (P.triangles i)).v 2) x
      rw [neg_v2, dot_neg_left]; linarith

/-- Lifts of two different triangles of an optimal packing have disjoint open cones. -/
lemma cone_contra {N : ℕ} (P : RP2Packing N 0) {i j : Fin N} (hij : i ≠ j) (s t : Bool)
    (x : Vec3) (h1 : ∀ m, 0 < sgn s * dot ((P.triangles i).v m) x)
    (h2 : ∀ m, 0 < sgn t * dot ((P.triangles j).v m) x) : False := by
  have hne : ((i, s) : Fin N × Bool) ≠ (j, t) := fun h => hij (congrArg Prod.fst h)
  have hd := openCone_disjoint (P.lift_disjoint hne)
  exact Set.disjoint_left.1 hd
    ((mem_openCone_iff (P.lift_equilateral (i, s)) x).2 (lift_cone P i s x h1))
    ((mem_openCone_iff (P.lift_equilateral (j, t)) x).2 (lift_cone P j t x h2))

lemma cover_sgn {T : SphericalTriangle} (s : Bool) {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (X : Vec3) (ha : 0 < dot (sgn s • T.v a) X) (hb : 0 < dot (sgn s • T.v b) X)
    (hc : 0 < dot (sgn s • T.v c) X) : ∀ m, 0 < sgn s * dot (T.v m) X :=
  fin3_cover hab hac hbc (Q := fun m => 0 < sgn s * dot (T.v m) X)
    (by rw [← dot_smul_left']; exact ha) (by rw [← dot_smul_left']; exact hb)
    (by rw [← dot_smul_left']; exact hc)

lemma dot_sgn_not (s : Bool) (v X : Vec3) : dot (sgn (!s) • v) X = -dot (sgn s • v) X := by
  rw [dot_smul_left', dot_smul_left', sgn_not]; ring

/-- **No SSM.** In an optimal RP² packing, if `Tᵢ` shares an RP² vertex with `Tⱼ` and with `Tₖ`,
    then `Tⱼ` and `Tₖ` share one too. -/
theorem no_SSM {N : ℕ} (P : RP2Packing N 0) {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (h1 : SharesVertex (P.triangles i) (P.triangles j))
    (h2 : SharesVertex (P.triangles i) (P.triangles k)) :
    SharesVertex (P.triangles j) (P.triangles k) := by
  by_contra h3
  have nsh : ∀ m n, dot ((P.triangles j).v m) ((P.triangles k).v n) ^ 2 ≠ 1 :=
    fun m n h => h3 (sharesVertex_iff.2 ⟨m, n, h⟩)
  have hA := P.equilateral i
  have hB := P.equilateral j
  have hC := P.equilateral k
  obtain ⟨a, b, hab⟩ := h1
  obtain ⟨a', c, hac⟩ := h2
  have haa : a ≠ a' := by
    rintro rfl
    exact nsh b c (dot_sq_of_pm ((P.triangles k).unit_vertices c) (pm_trans (pm_symm hab) hac))
  obtain ⟨a'', ha1, ha2⟩ := exists_third a a' haa
  obtain ⟨sB, hsB⟩ := sgn_of_pm hab
  obtain ⟨sC, hsC⟩ := sgn_of_pm hac
  obtain ⟨b1, b2, hb1, hb2, hb12⟩ := exists_two b
  obtain ⟨c1, c2, hc1, hc2, hc12⟩ := exists_two c
  -- notation
  set A := P.triangles i with hAdef
  set B := P.triangles j with hBdef
  set C := P.triangles k with hCdef
  have par := parseval3 hA haa ha1 ha2
  have uA := A.unit_vertices
  -- facts about the wedge vectors
  have pb1 : dot (A.v a) (sgn sB • B.v b1) = 0 := by rw [hsB, sdot, oct_orth hB hb1]; ring
  have pb2 : dot (A.v a) (sgn sB • B.v b2) = 0 := by rw [hsB, sdot, oct_orth hB hb2]; ring
  have qc1 : dot (A.v a') (sgn sC • C.v c1) = 0 := by rw [hsC, sdot, oct_orth hC hc1]; ring
  have qc2 : dot (A.v a') (sgn sC • C.v c2) = 0 := by rw [hsC, sdot, oct_orth hC hc2]; ring
  have b12 : dot (sgn sB • B.v b1) (sgn sB • B.v b2) = 0 := by
    rw [sdot, oct_orth hB hb12]; ring
  have c12 : dot (sgn sC • C.v c1) (sgn sC • C.v c2) = 0 := by
    rw [sdot, oct_orth hC hc12]; ring
  -- non-sharing: the wedge vectors are not `±q` (for `B`) and not `±p` (for `C`)
  have nzB : ∀ m, b ≠ m → dot (A.v a'') (sgn sB • B.v m) ≠ 0 := by
    intro m hbm h0
    have e := par (sgn sB • B.v m) (sgn sB • B.v m)
    rw [unit_sgn sB (B.unit_vertices m), h0, hsB, sdot, oct_orth hB hbm] at e
    apply nsh m c
    have hq : dot (A.v a') (sgn sB • B.v m) ^ 2 = 1 := by nlinarith
    rw [hsC, sq_sdot, dcomm] at hq
    exact hq
  have nzC : ∀ m, c ≠ m → dot (A.v a'') (sgn sC • C.v m) ≠ 0 := by
    intro m hcm h0
    have e := par (sgn sC • C.v m) (sgn sC • C.v m)
    rw [unit_sgn sC (C.unit_vertices m), h0, hsC, sdot, oct_orth hC hcm] at e
    apply nsh b m
    have hp : dot (A.v a) (sgn sC • C.v m) ^ 2 = 1 := by nlinarith
    rw [hsB, sq_sdot] at hp
    exact hp
  obtain ⟨X, hX⟩ := ssm_vectors (A.v a) (A.v a') (A.v a'') (sgn sB • B.v b1) (sgn sB • B.v b2)
    (sgn sC • C.v c1) (sgn sC • C.v c2) (uA a) (uA a') (uA a'') (oct_orth hA haa)
    (oct_orth hA ha1) (oct_orth hA ha2) par (unit_sgn sB (B.unit_vertices b1))
    (unit_sgn sB (B.unit_vertices b2)) b12 pb1 pb2 (unit_sgn sC (C.unit_vertices c1))
    (unit_sgn sC (C.unit_vertices c2)) c12 qc1 qc2
    (nzB b1 hb1) (nzB b2 hb2) (nzC c1 hc1) (nzC c2 hc2)
  have coneA : ∀ X : Vec3, 0 < dot (A.v a) X → 0 < dot (A.v a') X → 0 < dot (A.v a'') X →
      ∀ m, 0 < sgn false * dot (A.v m) X := fun X h0 h1 h2 =>
    cover_sgn false haa ha1 ha2 X (by rw [sgn_false_smul]; exact h0)
      (by rw [sgn_false_smul]; exact h1) (by rw [sgn_false_smul]; exact h2)
  have coneB : ∀ X : Vec3, 0 < dot (A.v a) X → 0 < dot (sgn sB • B.v b1) X →
      0 < dot (sgn sB • B.v b2) X → ∀ m, 0 < sgn sB * dot (B.v m) X := fun X h0 h1 h2 =>
    cover_sgn sB hb1 hb2 hb12 X (by rw [← hsB]; exact h0) h1 h2
  have coneC : ∀ X : Vec3, 0 < dot (A.v a') X → 0 < dot (sgn sC • C.v c1) X →
      0 < dot (sgn sC • C.v c2) X → ∀ m, 0 < sgn sC * dot (C.v m) X := fun X h0 h1 h2 =>
    cover_sgn sC hc1 hc2 hc12 X (by rw [← hsC]; exact h0) h1 h2
  have coneN : ∀ X : Vec3, dot (A.v a') X < 0 → dot (sgn sC • C.v c1) X < 0 →
      dot (sgn sC • C.v c2) X < 0 → ∀ m, 0 < sgn (!sC) * dot (C.v m) X := fun X h0 h1 h2 =>
    cover_sgn (!sC) hc1 hc2 hc12 X (by rw [dot_sgn_not, ← hsC]; linarith)
      (by rw [dot_sgn_not]; linarith) (by rw [dot_sgn_not]; linarith)
  rcases hX with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ |
      ⟨h0, h1, h2, h3, h4, h5⟩
  · exact cone_contra P hij false sB X (coneA X h0 h1 h2) (coneB X h0 h3 h4)
  · exact cone_contra P hik false sC X (coneA X h0 h1 h2) (coneC X h1 h3 h4)
  · exact cone_contra P hjk sB sC X (coneB X h0 h1 h2) (coneC X h3 h4 h5)
  · exact cone_contra P hjk sB (!sC) X (coneB X h0 h1 h2) (coneN X h3 h4 h5)


/-! ### The classification -/

/-- **Conjecture 10.7 (now a theorem).** Every optimal RP² packing of three triangles is a fan,
    a hybrid, or a pinwheel. -/
theorem rp2_n3_classification (P : RP2Packing 3 0) : IsFan P ∨ IsHybrid P ∨ IsPinwheel P := by
  by_cases s01 : SharesVertex (P.triangles 0) (P.triangles 1) <;>
    by_cases s02 : SharesVertex (P.triangles 0) (P.triangles 2) <;>
    by_cases s12 : SharesVertex (P.triangles 1) (P.triangles 2)
  · left
    obtain ⟨p, hA, hB, hC⟩ :=
      sss_fan (P.equilateral 0) (P.equilateral 1) (P.equilateral 2) s01 s02 s12
    refine ⟨p, fun i => ?_⟩
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
  · exact absurd (no_SSM P (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) s01 s02) s12
  · exact absurd (sharesVertex_symm (no_SSM P (i := 1) (j := 0) (k := 2) (by decide) (by decide)
      (by decide) (sharesVertex_symm s01) s12)) (fun h => s02 (sharesVertex_symm h))
  · exact Or.inr (Or.inl (Or.inl ⟨s01, s02, s12⟩))
  · exact absurd (no_SSM P (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
      (sharesVertex_symm s02) (sharesVertex_symm s12)) s01
  · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨s01, s02, s12⟩)))
  · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨s01, s02, s12⟩)))
  · exact Or.inr (Or.inr ⟨s01, s02, s12⟩)

/-- The three types are mutually exclusive. -/
theorem rp2_n3_types_exclusive (P : RP2Packing 3 0) :
    (IsFan P → ¬IsHybrid P ∧ ¬IsPinwheel P) ∧ (IsHybrid P → ¬IsPinwheel P) := by
  have fs : IsFan P → ∀ i j : Fin 3, SharesVertex (P.triangles i) (P.triangles j) := by
    rintro ⟨p, hp⟩ i j
    obtain ⟨k, hk⟩ := hp i
    obtain ⟨l, hl⟩ := hp j
    exact ⟨k, l, pm_trans hk (pm_symm hl)⟩
  refine ⟨fun hF => ⟨?_, ?_⟩, ?_⟩
  · rintro (⟨-, h, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩)
    · exact h (fs hF 0 2)
    · exact h (fs hF 0 1)
    · exact h (fs hF 0 1)
  · rintro ⟨h, -, -⟩; exact h (fs hF 0 1)
  · rintro (⟨h, -, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩) ⟨h1, h2, h3⟩
    · exact h1 h
    · exact h2 h
    · exact h3 h

/-! ### Existence of all three types -/

/-- A fan: three of the four upper octants (all contain the vertex `e₃`). -/
noncomputable def n3Fan : RP2Packing 3 0 :=
  n4Octahedron.restrict (fun i => Fin.castSucc i) (Fin.castSucc_injective 3)

theorem n3Fan_isFan : IsFan n3Fan := by
  refine ⟨![0, 0, 1], fun i => ?_⟩
  fin_cases i
  · exact ⟨2, Or.inl (by
      funext t; fin_cases t <;> simp [n3Fan, n4Octahedron, rp2_of_pairwise_quarters, RP2Packing.restrict, octUpper, oct4, octTri, octV, sg])⟩
  · exact ⟨1, Or.inl (by
      funext t; fin_cases t <;> simp [n3Fan, n4Octahedron, rp2_of_pairwise_quarters, RP2Packing.restrict, octUpper, oct4, octTri, octV, sg])⟩
  · exact ⟨2, Or.inl (by
      funext t; fin_cases t <;> simp [n3Fan, n4Octahedron, rp2_of_pairwise_quarters, RP2Packing.restrict, octUpper, oct4, octTri, octV, sg])⟩

theorem pinwheel_isPinwheel : IsPinwheel pinwheel := by
  have h : ∀ i j : Fin 3, i ≠ j → ¬SharesVertex (pinwheel.triangles i) (pinwheel.triangles j) := by
    rintro i j hij ⟨k, l, hkl⟩
    rcases hkl with h | h
    · exact (pinwheel_not_fan i j hij k l).1 h
    · exact (pinwheel_not_fan i j hij k l).2 h
  exact ⟨h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩

/-! #### An exact rational hybrid

`T₁ = (e₁, e₂, e₃)`, `T₂ = (e₁, (0, -8, -15)/17, (0, 15, -8)/17)` (shares `e₁` with `T₁`), and
`T₃` with columns `(-495/1073, 0, -952/1073)`, `(-56/65, 264/1105, 99/221)`,
`(14784/69745, 1073/1105, -26136/237133)`. -/

/-- Vertices of the hybrid: triangle `i`, vertex `k`. -/
noncomputable def hv : Fin 3 → Fin 3 → Vec3 :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![1, 0, 0], ![0, -8/17, -15/17], ![0, 15/17, -8/17]],
    ![![-495/1073, 0, -952/1073], ![-56/65, 264/1105, 99/221],
      ![14784/69745, 1073/1105, -26136/237133]]]

lemma hv_dot (i k l : Fin 3) : dot (hv i k) (hv i l) = if k = l then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> fin_cases l <;> norm_num [hv, dot]

lemma hv_det (i : Fin 3) : det3 (hv i 0) (hv i 1) (hv i 2) = 1 := by
  fin_cases i <;> norm_num [hv, det3, dot, cross]

noncomputable def hybT (i : Fin 3) : SphericalTriangle where
  v := hv i
  unit_vertices k := by rw [hv_dot]; simp
  pos_oriented := by rw [hv_det]; norm_num

lemma hybT_equilateral (i : Fin 3) : (hybT i).IsEquilateralWithEdgeCos 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [hybT, hv_dot] <;> simp

lemma hyb_sep (i j : Fin 3) (n : Vec3) (hn : dot n n ≠ 0)
    (hi : ∀ k, 0 ≤ dot n (hv i k)) (hj : ∀ k, dot n (hv j k) ≤ 0) :
    DisjointInteriors (hybT i) (hybT j) :=
  disjoint_of_weak_sep _ _ n hn hi hj

lemma hyb_sep_neg (i j : Fin 3) (n : Vec3) (hn : dot n n ≠ 0)
    (hi : ∀ k, 0 ≤ dot n (hv i k)) (hj : ∀ k, 0 ≤ dot n (hv j k)) :
    DisjointInteriors (hybT i) (neg (hybT j)) :=
  disjoint_of_weak_sep _ _ n hn hi (neg_side (T := hybT j) hj)

lemma hyb01 : DisjointInteriors (hybT 0) (hybT 1) :=
  hyb_sep 0 1 ![0, 0, 1] (by norm_num [dot])
    (by intro k; fin_cases k <;> norm_num [hv, dot]) (by intro k; fin_cases k <;> norm_num [hv, dot])
lemma hyb02 : DisjointInteriors (hybT 0) (hybT 2) :=
  hyb_sep 0 2 ![99/221, 0, 56/65] (by norm_num [dot])
    (by intro k; fin_cases k <;> norm_num [hv, dot]) (by intro k; fin_cases k <;> norm_num [hv, dot])
lemma hyb12 : DisjointInteriors (hybT 1) (hybT 2) :=
  hyb_sep 1 2 ![840/1073, -3960/18241, -7425/18241] (by norm_num [dot])
    (by intro k; fin_cases k <;> norm_num [hv, dot]) (by intro k; fin_cases k <;> norm_num [hv, dot])
lemma hyb01n : DisjointInteriors (hybT 0) (neg (hybT 1)) :=
  hyb_sep_neg 0 1 ![1, 0, 0] (by norm_num [dot])
    (by intro k; fin_cases k <;> norm_num [hv, dot]) (by intro k; fin_cases k <;> norm_num [hv, dot])
lemma hyb02n : DisjointInteriors (hybT 0) (neg (hybT 2)) :=
  hyb_sep_neg 0 2 ![0, 1, 0] (by norm_num [dot])
    (by intro k; fin_cases k <;> norm_num [hv, dot]) (by intro k; fin_cases k <;> norm_num [hv, dot])
lemma hyb12n : DisjointInteriors (hybT 1) (neg (hybT 2)) :=
  hyb_sep_neg 1 2 ![0, 15/17, -8/17] (by norm_num [dot])
    (by intro k; fin_cases k <;> norm_num [hv, dot]) (by intro k; fin_cases k <;> norm_num [hv, dot])

/-- **An exact rational hybrid**: an optimal RP² 3-packing in which exactly one pair shares an
    RP² vertex. -/
noncomputable def n3Hybrid : RP2Packing 3 0 where
  triangles := hybT
  equilateral := hybT_equilateral
  disjoint i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hyb01
    · exact hyb02
    · exact hyb01.symm
    · exact absurd rfl hij
    · exact hyb12
    · exact hyb02.symm
    · exact hyb12.symm
    · exact absurd rfl hij
  disjoint_neg i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hyb01n
    · exact hyb02n
    · exact disjoint_neg_comm hyb01n
    · exact absurd rfl hij
    · exact hyb12n
    · exact disjoint_neg_comm hyb02n
    · exact disjoint_neg_comm hyb12n
    · exact absurd rfl hij

lemma hyb_not_shares (i j : Fin 3)
    (h : ∀ k l, dot (hv i k) (hv j l) ^ 2 ≠ 1) : ¬SharesVertex (hybT i) (hybT j) := by
  intro hs
  obtain ⟨k, l, hkl⟩ := sharesVertex_iff.1 hs
  exact h k l hkl

theorem n3Hybrid_isHybrid : IsHybrid n3Hybrid := by
  refine Or.inl ⟨⟨0, 0, Or.inl rfl⟩, ?_, ?_⟩
  · exact hyb_not_shares 0 2 (by intro k l; fin_cases k <;> fin_cases l <;> norm_num [hv, dot])
  · exact hyb_not_shares 1 2 (by intro k l; fin_cases k <;> fin_cases l <;> norm_num [hv, dot])

/-- **All three types occur.** -/
theorem rp2_n3_types_exist :
    (∃ P : RP2Packing 3 0, IsFan P) ∧ (∃ P : RP2Packing 3 0, IsHybrid P) ∧
      (∃ P : RP2Packing 3 0, IsPinwheel P) :=
  ⟨⟨n3Fan, n3Fan_isFan⟩, ⟨n3Hybrid, n3Hybrid_isHybrid⟩, ⟨pinwheel, pinwheel_isPinwheel⟩⟩

end RP2

end SphereTriangles
