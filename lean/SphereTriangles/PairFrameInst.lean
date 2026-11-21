/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  PairFrame, part 2: the concrete frame. A configuration assigns each triangle a pose `P c i`
  (a rotation with a two-sided inverse `Pi c i`), the triangle being `(P c i).tri T0star`.
  For a pair (i, j) the relative rotation `Pi c i ∘ P c j` is written rotZ a ∘ rotY d ∘ rotZ b
  (`euler`); then β = -a, σ = b, and cos d = ⟨P_i e₂, P_j e₂⟩. Disjointness transfers both ways
  (`Rot.disjoint_iff`). The distance range is the only remaining hypothesis.
-/
module

public import SphereTriangles.RotEuler
public meta import SphereTriangles.RotEuler
public import SphereTriangles.FarG1Link
public meta import SphereTriangles.FarG1Link
public import SphereTriangles.FarCoords
public meta import SphereTriangles.FarCoords


@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.AtomGlue

lemma tri_ext (Q R : Rot) (h : ∀ x, Q.app x = R.app x) (T : SphericalTriangle) :
    Q.tri T = R.tri T := by
  have : Q = R := by cases Q; cases R; congr; funext x; exact h x
  rw [this]

lemma tri_id (Q : Rot) (h : ∀ x, Q.app x = x) (T : SphericalTriangle) : Q.tri T = T := by
  cases T; simp only [Rot.tri, h]

lemma tri_comp (Q R : Rot) (T : SphericalTriangle) : (Q.comp R).tri T = Q.tri (R.tri T) := by
  cases T; rfl

variable {n : ℕ} {Cfg : Type}

/-- Poses with two-sided inverses. -/
structure Poses (Cfg : Type) (n : ℕ) where
  P : Cfg → Fin n → Rot
  Pi : Cfg → Fin n → Rot
  left : ∀ c i x, (Pi c i).app ((P c i).app x) = x
  right : ∀ c i x, (P c i).app ((Pi c i).app x) = x

namespace Poses
variable (S : Poses Cfg n)

def rel (c : Cfg) (i j : Fin n) : Rot := (S.Pi c i).comp (S.P c j)

noncomputable def ang (c : Cfg) (i j : Fin n) : ℝ × ℝ × ℝ :=
  let h := euler (S.rel c i j)
  (Classical.choose h, Classical.choose (Classical.choose_spec h),
    Classical.choose (Classical.choose_spec (Classical.choose_spec h)))

lemma ang_spec (c : Cfg) (i j : Fin n) :
    0 ≤ (S.ang c i j).2.1 ∧ (S.ang c i j).2.1 ≤ Real.pi ∧
    Real.cos (S.ang c i j).2.1 = (S.rel c i j).app (ev 2) 2 ∧
    ∀ x, (S.rel c i j).app x =
      (rotZ (S.ang c i j).1).app ((rotY (S.ang c i j).2.1).app ((rotZ (S.ang c i j).2.2).app x)) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (euler (S.rel c i j))))

def disj (c : Cfg) (i j : Fin n) : Prop :=
  DisjointInteriors ((S.P c i).tri T0star) ((S.P c j).tri T0star)

/-- cos d is the dot product of the two poses' z-axes. -/
lemma cos_d (c : Cfg) (i j : Fin n) :
    Real.cos (S.ang c i j).2.1 = dot ((S.P c i).app (ev 2)) ((S.P c j).app (ev 2)) := by
  rw [(S.ang_spec c i j).2.2.1]
  show (S.Pi c i).app ((S.P c j).app (ev 2)) 2 = _
  rw [← (S.Pi c i).dot_app, S.left c i, show ∀ y : Vec3, dot (ev 2) y = dot y (ev 2) from
    fun y => by unfold dot; ring, dot_ev]

lemma d_eq (c : Cfg) (i j : Fin n) :
    (S.ang c i j).2.1 = Real.arccos (dot ((S.P c i).app (ev 2)) ((S.P c j).app (ev 2))) := by
  rw [← S.cos_d, Real.arccos_cos (S.ang_spec c i j).1 (S.ang_spec c i j).2.1]

theorem frame (c : Cfg) (i j : Fin n) :
    S.disj c i j ↔ DisjointInteriors ((rotZ (-(S.ang c i j).1)).tri T0star)
      ((rotY (S.ang c i j).2.1).tri ((rotZ (S.ang c i j).2.2).tri T0star)) := by
  obtain ⟨-, -, -, he⟩ := S.ang_spec c i j
  set a := (S.ang c i j).1; set d := (S.ang c i j).2.1; set b := (S.ang c i j).2.2
  unfold disj
  -- step 1: pull back by P_i
  rw [← Rot.disjoint_iff (S.Pi c i) (S.P c i) (S.right c i), ← tri_comp, ← tri_comp,
    tri_ext ((S.Pi c i).comp (S.P c i)) (rotZ 0) (fun x => by
      show (S.Pi c i).app ((S.P c i).app x) = _; rw [S.left]; funext k; fin_cases k <;> simp [rotZ]),
    ← tri_comp]
  rw [tri_ext ((S.Pi c i).comp (S.P c j)) ((rotZ a).comp ((rotY d).comp (rotZ b))) he]
  -- step 2: apply rotZ(-a)
  rw [← Rot.disjoint_iff (rotZ (-a)) (rotZ a) (fun x => by
      have := rotZ_inv (-a) x; rwa [neg_neg] at this), tri_comp, tri_comp,
    Rot.tri_tri_inv (rotZ a) (rotZ (-a)) (rotZ_inv a),
    tri_id (rotZ 0) (fun x => by funext k; fin_cases k <;> simp [rotZ]) T0star]

/-- The concrete `PairFrame`, given the distance range for distinct pairs. -/
noncomputable def toFrame
    (hd : ∀ c i j, i ≠ j →
      1.3 * Real.arcsin (Real.sqrt (3 / 7)) ≤
        Real.arccos (dot ((S.P c i).app (ev 2)) ((S.P c j).app (ev 2))) ∧
      Real.arccos (dot ((S.P c i).app (ev 2)) ((S.P c j).app (ev 2))) ≤ 2 * Real.pi / 3) :
    PairFrame Cfg n where
  β c i j := -(S.ang c i j).1
  d c i j := (S.ang c i j).2.1
  σ c i j := (S.ang c i j).2.2
  disj := S.disj
  frame c i j _ := S.frame c i j
  drange c i j h := by
    show _ ≤ (S.ang c i j).2.1 ∧ (S.ang c i j).2.1 ≤ _
    rw [S.d_eq]; exact hd c i j h

end Poses
end SphereTriangles.Far.G1

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.Far

/-- d-range, lower half: if the poses' z-axes are the centres of a normalized configuration and
    t₁ ≥ 1.3·r, every pair's frame distance is ≥ 1.3·r. (The upper half, d ≤ 2π/3, is the
    replay's per-pair `dm < dmax` guard; pairs beyond it are not tested.) -/
theorem drange_lower {Cfg : Type} (S : Poses Cfg 5) (x : Cfg → Fin 8 → ℝ)
    (hz : ∀ c i, (S.P c i).app (ev 2) = centre (x c) i) (hx : ∀ c, Normalized (x c))
    (ht : ∀ c, 1.3 * Real.arcsin (Real.sqrt (3 / 7)) ≤ x c 0) (c : Cfg) (i j : Fin 5) (h : i ≠ j) :
    1.3 * Real.arcsin (Real.sqrt (3 / 7)) ≤ (S.ang c i j).2.1 := by
  rw [S.d_eq, hz, hz]
  exact le_trans (ht c) ((hx c).pin i j h)

end SphereTriangles.Far.G1
