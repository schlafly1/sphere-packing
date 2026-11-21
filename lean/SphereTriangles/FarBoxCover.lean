/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 1 (perturbation lemmas). The d-coordinate of a pair frame is the spherical
  distance of the two centres (`Poses.d_eq`), so moving the centres by at most Dᵢ, Dⱼ from their
  reference positions moves d by at most Dᵢ + Dⱼ (`sdist_pert`, `d_pert`).
-/
module

public import SphereTriangles.PairFrameInst
public meta import SphereTriangles.PairFrameInst


@[expose] public section

namespace SphereTriangles.Far
open SphereTriangles

theorem sdist_pert {a b a' b' : Vec3} (ha : dot a a = 1) (hb : dot b b = 1) (ha' : dot a' a' = 1)
    (hb' : dot b' b' = 1) :
    |sdist a b - sdist a' b'| ≤ sdist a a' + sdist b b' := by
  have t1 := sdist_triangle ha ha' hb
  have t2 := sdist_triangle ha' hb' hb
  have t3 := sdist_triangle ha' ha hb'
  have t4 := sdist_triangle ha hb hb'
  have e1 : sdist a' a = sdist a a' := sdist_comm _ _
  have e2 : sdist b' b = sdist b b' := sdist_comm _ _
  rw [abs_le]; constructor <;> linarith

end SphereTriangles.Far

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.Far

/-- The frame distance of a pair is within Dᵢ + Dⱼ of the reference centre distance. -/
theorem d_pert {Cfg : Type} {n : ℕ} (S : Poses Cfg n) (C : Fin n → Vec3) (D : Fin n → ℝ)
    (hC : ∀ i, dot (C i) (C i) = 1) (c : Cfg) (i j : Fin n)
    (hD : ∀ k, sdist ((S.P c k).app (ev 2)) (C k) ≤ D k) :
    |(S.ang c i j).2.1 - sdist (C i) (C j)| ≤ D i + D j := by
  have hu : ∀ k, dot ((S.P c k).app (ev 2)) ((S.P c k).app (ev 2)) = 1 := fun k => by
    rw [(S.P c k).dot_app]; simp [dot, ev]
  rw [S.d_eq]
  show |sdist _ _ - sdist _ _| ≤ _
  exact le_trans (sdist_pert (hu i) (hu j) (hC i) (hC j)) (by linarith [hD i, hD j])

end SphereTriangles.Far.G1
