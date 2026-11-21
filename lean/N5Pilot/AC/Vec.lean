/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.Inst
import N5Pilot.Geom.EulerLink
/-! Item 1, layer 4: the exact polynomial vectors used by the AC certificate are the pose numerators of the
Lean geometry: for triangle n ≥ 1 with half-angle tangents (ta, tb, tc),
`evalV (vecP n k i) ![ta, tb, tc] = f • numPose n ta tb tc (baseV n k i)`, and
`(1 + ta²)(1 + tb²)(1 + tc²) • poseR n x v = numPose n ta tb tc v` (angles in (-π, π)).
Vertices: base = vtx n i, f = 8; outward normals: base = -(vtx n i × vtx n (i+1)), f = 64. -/
namespace N5Pilot.AC
open N5Pilot N5Pilot.Geom
noncomputable section
def RzN (t : ℝ) (v : V3 ℝ) : V3 ℝ := ⟨(1 - t^2) * v.x - 2*t * v.y, 2*t * v.x + (1 - t^2) * v.y, (1 + t^2) * v.z⟩
def RyN (t : ℝ) (v : V3 ℝ) : V3 ℝ := ⟨(1 - t^2) * v.x + 2*t * v.z, (1 + t^2) * v.y, -2*t * v.x + (1 - t^2) * v.z⟩
def RxN (t : ℝ) (v : V3 ℝ) : V3 ℝ := ⟨(1 + t^2) * v.x, (1 - t^2) * v.y - 2*t * v.z, 2*t * v.y + (1 - t^2) * v.z⟩
def numPose (n : ℕ) (ta tb tc : ℝ) (v : V3 ℝ) : V3 ℝ := if n = 0 then v else axis n (RzN ta (RyN tb (RxN tc (axisT n v))))
def comp (v : V3 ℝ) : Fin 3 → ℝ := ![v.x, v.y, v.z]
def nB (n i : ℕ) : V3 ℝ := smul (-1) (cross (vtx n i) (vtx n ((i + 1) % 3)))

def P0v0 : Fin 3 → Dense := ![[(6, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]]
def P0v1 : Fin 3 → Dense := ![[(-6, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]]
def P0v2 : Fin 3 → Dense := ![[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, -4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]]
def P0n0 : Fin 3 → Dense := ![[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(48, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, -24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]]
def P0n1 : Fin 3 → Dense := ![[(0, -24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(-24, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, -24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]]
def P0n2 : Fin 3 → Dense := ![[(0, 24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(-24, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, -24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]]
def P1v0 : Fin 3 → Dense := ![[(6, 0), (0, 0), (6, 0), (-8, 0), (0, 8), (8, 0), (-6, 0), (0, 0), (-6, 0), (0, -4), (-16, 0), (0, 4), (0, 0), (0, 0), (0, 0), (0, -4), (-16, 0), (0, 4), (-6, 0), (0, 0), (-6, 0), (8, 0), (0, -8), (-8, 0), (6, 0), (0, 0), (6, 0)], [(0, 2), (8, 0), (0, -2), (0, 0), (0, 0), (0, 0), (0, 2), (8, 0), (0, -2), (12, 0), (0, 0), (12, 0), (-16, 0), (0, 16), (16, 0), (-12, 0), (0, 0), (-12, 0), (0, -2), (-8, 0), (0, 2), (0, 0), (0, 0), (0, 0), (0, -2), (-8, 0), (0, 2)], [(-4, 0), (0, 4), (4, 0), (-12, 0), (0, 0), (-12, 0), (4, 0), (0, -4), (-4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-4, 0), (0, 4), (4, 0), (-12, 0), (0, 0), (-12, 0), (4, 0), (0, -4), (-4, 0)]]
def P1v1 : Fin 3 → Dense := ![[(0, 0), (0, 0), (0, 0), (-8, 0), (0, -16), (8, 0), (0, 0), (0, 0), (0, 0), (0, 8), (-16, 0), (0, -8), (0, 0), (0, 0), (0, 0), (0, 8), (-16, 0), (0, -8), (0, 0), (0, 0), (0, 0), (8, 0), (0, 16), (-8, 0), (0, 0), (0, 0), (0, 0)], [(0, -4), (8, 0), (0, 4), (0, 0), (0, 0), (0, 0), (0, -4), (8, 0), (0, 4), (0, 0), (0, 0), (0, 0), (-16, 0), (0, -32), (16, 0), (0, 0), (0, 0), (0, 0), (0, 4), (-8, 0), (0, -4), (0, 0), (0, 0), (0, 0), (0, 4), (-8, 0), (0, -4)], [(-4, 0), (0, -8), (4, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 8), (-4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-4, 0), (0, -8), (4, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 8), (-4, 0)]]
def P1v2 : Fin 3 → Dense := ![[(-6, 0), (0, 0), (-6, 0), (-8, 0), (0, 8), (8, 0), (6, 0), (0, 0), (6, 0), (0, -4), (-16, 0), (0, 4), (0, 0), (0, 0), (0, 0), (0, -4), (-16, 0), (0, 4), (6, 0), (0, 0), (6, 0), (8, 0), (0, -8), (-8, 0), (-6, 0), (0, 0), (-6, 0)], [(0, 2), (8, 0), (0, -2), (0, 0), (0, 0), (0, 0), (0, 2), (8, 0), (0, -2), (-12, 0), (0, 0), (-12, 0), (-16, 0), (0, 16), (16, 0), (12, 0), (0, 0), (12, 0), (0, -2), (-8, 0), (0, 2), (0, 0), (0, 0), (0, 0), (0, -2), (-8, 0), (0, 2)], [(-4, 0), (0, 4), (4, 0), (12, 0), (0, 0), (12, 0), (4, 0), (0, -4), (-4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-4, 0), (0, 4), (4, 0), (12, 0), (0, 0), (12, 0), (4, 0), (0, -4), (-4, 0)]]
def P1n0 : Fin 3 → Dense := ![[(0, 24), (0, 0), (0, 24), (0, 48), (-96, 0), (0, -48), (0, -24), (0, 0), (0, -24), (48, 0), (0, 96), (-48, 0), (0, 0), (0, 0), (0, 0), (48, 0), (0, 96), (-48, 0), (0, -24), (0, 0), (0, -24), (0, -48), (96, 0), (0, 48), (0, 24), (0, 0), (0, 24)], [(-24, 0), (0, -48), (24, 0), (0, 0), (0, 0), (0, 0), (-24, 0), (0, -48), (24, 0), (0, 48), (0, 0), (0, 48), (0, 96), (-192, 0), (0, -96), (0, -48), (0, 0), (0, -48), (24, 0), (0, 48), (-24, 0), (0, 0), (0, 0), (0, 0), (24, 0), (0, 48), (-24, 0)], [(0, 24), (-48, 0), (0, -24), (0, -48), (0, 0), (0, -48), (0, -24), (48, 0), (0, 24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 24), (-48, 0), (0, -24), (0, -48), (0, 0), (0, -48), (0, -24), (48, 0), (0, 24)]]
def P1n1 : Fin 3 → Dense := ![[(0, -24), (0, 0), (0, -24), (0, 48), (-96, 0), (0, -48), (0, 24), (0, 0), (0, 24), (48, 0), (0, 96), (-48, 0), (0, 0), (0, 0), (0, 0), (48, 0), (0, 96), (-48, 0), (0, 24), (0, 0), (0, 24), (0, -48), (96, 0), (0, 48), (0, -24), (0, 0), (0, -24)], [(-24, 0), (0, -48), (24, 0), (0, 0), (0, 0), (0, 0), (-24, 0), (0, -48), (24, 0), (0, -48), (0, 0), (0, -48), (0, 96), (-192, 0), (0, -96), (0, 48), (0, 0), (0, 48), (24, 0), (0, 48), (-24, 0), (0, 0), (0, 0), (0, 0), (24, 0), (0, 48), (-24, 0)], [(0, 24), (-48, 0), (0, -24), (0, 48), (0, 0), (0, 48), (0, -24), (48, 0), (0, 24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 24), (-48, 0), (0, -24), (0, 48), (0, 0), (0, 48), (0, -24), (48, 0), (0, 24)]]
def P1n2 : Fin 3 → Dense := ![[(0, 0), (0, 0), (0, 0), (0, 48), (192, 0), (0, -48), (0, 0), (0, 0), (0, 0), (-96, 0), (0, 96), (96, 0), (0, 0), (0, 0), (0, 0), (-96, 0), (0, 96), (96, 0), (0, 0), (0, 0), (0, 0), (0, -48), (-192, 0), (0, 48), (0, 0), (0, 0), (0, 0)], [(48, 0), (0, -48), (-48, 0), (0, 0), (0, 0), (0, 0), (48, 0), (0, -48), (-48, 0), (0, 0), (0, 0), (0, 0), (0, 96), (384, 0), (0, -96), (0, 0), (0, 0), (0, 0), (-48, 0), (0, 48), (48, 0), (0, 0), (0, 0), (0, 0), (-48, 0), (0, 48), (48, 0)], [(0, 24), (96, 0), (0, -24), (0, 0), (0, 0), (0, 0), (0, -24), (-96, 0), (0, 24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 24), (96, 0), (0, -24), (0, 0), (0, 0), (0, 0), (0, -24), (-96, 0), (0, 24)]]
def P2v0 : Fin 3 → Dense := ![[(4, 0), (0, 0), (4, 0), (0, 0), (0, 16), (0, 0), (-4, 0), (0, 0), (-4, 0), (0, -8), (0, 0), (0, 8), (0, 0), (0, 0), (0, 0), (0, -8), (0, 0), (0, 8), (-4, 0), (0, 0), (-4, 0), (0, 0), (0, -16), (0, 0), (4, 0), (0, 0), (4, 0)], [(0, 4), (0, 0), (0, -4), (0, 0), (0, 0), (0, 0), (0, 4), (0, 0), (0, -4), (8, 0), (0, 0), (8, 0), (0, 0), (0, 32), (0, 0), (-8, 0), (0, 0), (-8, 0), (0, -4), (0, 0), (0, 4), (0, 0), (0, 0), (0, 0), (0, -4), (0, 0), (0, 4)], [(0, 0), (0, 8), (0, 0), (-8, 0), (0, 0), (-8, 0), (0, 0), (0, -8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 8), (0, 0), (-8, 0), (0, 0), (-8, 0), (0, 0), (0, -8), (0, 0)]]
def P2v1 : Fin 3 → Dense := ![[(4, 0), (0, 0), (4, 0), (12, 0), (0, -8), (-12, 0), (-4, 0), (0, 0), (-4, 0), (0, 4), (24, 0), (0, -4), (0, 0), (0, 0), (0, 0), (0, 4), (24, 0), (0, -4), (-4, 0), (0, 0), (-4, 0), (-12, 0), (0, 8), (12, 0), (4, 0), (0, 0), (4, 0)], [(0, -2), (-12, 0), (0, 2), (0, 0), (0, 0), (0, 0), (0, -2), (-12, 0), (0, 2), (8, 0), (0, 0), (8, 0), (24, 0), (0, -16), (-24, 0), (-8, 0), (0, 0), (-8, 0), (0, 2), (12, 0), (0, -2), (0, 0), (0, 0), (0, 0), (0, 2), (12, 0), (0, -2)], [(6, 0), (0, -4), (-6, 0), (-8, 0), (0, 0), (-8, 0), (-6, 0), (0, 4), (6, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6, 0), (0, -4), (-6, 0), (-8, 0), (0, 0), (-8, 0), (-6, 0), (0, 4), (6, 0)]]
def P2v2 : Fin 3 → Dense := ![[(4, 0), (0, 0), (4, 0), (-12, 0), (0, -8), (12, 0), (-4, 0), (0, 0), (-4, 0), (0, 4), (-24, 0), (0, -4), (0, 0), (0, 0), (0, 0), (0, 4), (-24, 0), (0, -4), (-4, 0), (0, 0), (-4, 0), (12, 0), (0, 8), (-12, 0), (4, 0), (0, 0), (4, 0)], [(0, -2), (12, 0), (0, 2), (0, 0), (0, 0), (0, 0), (0, -2), (12, 0), (0, 2), (8, 0), (0, 0), (8, 0), (-24, 0), (0, -16), (24, 0), (-8, 0), (0, 0), (-8, 0), (0, 2), (-12, 0), (0, -2), (0, 0), (0, 0), (0, 0), (0, 2), (-12, 0), (0, -2)], [(-6, 0), (0, -4), (6, 0), (-8, 0), (0, 0), (-8, 0), (6, 0), (0, 4), (-6, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-6, 0), (0, -4), (6, 0), (-8, 0), (0, 0), (-8, 0), (6, 0), (0, 4), (-6, 0)]]
def P2n0 : Fin 3 → Dense := ![[(0, -24), (0, 0), (0, -24), (0, 48), (96, 0), (0, -48), (0, 24), (0, 0), (0, 24), (-48, 0), (0, 96), (48, 0), (0, 0), (0, 0), (0, 0), (-48, 0), (0, 96), (48, 0), (0, 24), (0, 0), (0, 24), (0, -48), (-96, 0), (0, 48), (0, -24), (0, 0), (0, -24)], [(24, 0), (0, -48), (-24, 0), (0, 0), (0, 0), (0, 0), (24, 0), (0, -48), (-24, 0), (0, -48), (0, 0), (0, -48), (0, 96), (192, 0), (0, -96), (0, 48), (0, 0), (0, 48), (-24, 0), (0, 48), (24, 0), (0, 0), (0, 0), (0, 0), (-24, 0), (0, 48), (24, 0)], [(0, 24), (48, 0), (0, -24), (0, 48), (0, 0), (0, 48), (0, -24), (-48, 0), (0, 24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 24), (48, 0), (0, -24), (0, 48), (0, 0), (0, 48), (0, -24), (-48, 0), (0, 24)]]
def P2n1 : Fin 3 → Dense := ![[(0, -24), (0, 0), (0, -24), (0, 0), (-192, 0), (0, 0), (0, 24), (0, 0), (0, 24), (96, 0), (0, 0), (-96, 0), (0, 0), (0, 0), (0, 0), (96, 0), (0, 0), (-96, 0), (0, 24), (0, 0), (0, 24), (0, 0), (192, 0), (0, 0), (0, -24), (0, 0), (0, -24)], [(-48, 0), (0, 0), (48, 0), (0, 0), (0, 0), (0, 0), (-48, 0), (0, 0), (48, 0), (0, -48), (0, 0), (0, -48), (0, 0), (-384, 0), (0, 0), (0, 48), (0, 0), (0, 48), (48, 0), (0, 0), (-48, 0), (0, 0), (0, 0), (0, 0), (48, 0), (0, 0), (-48, 0)], [(0, 0), (-96, 0), (0, 0), (0, 48), (0, 0), (0, 48), (0, 0), (96, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-96, 0), (0, 0), (0, 48), (0, 0), (0, 48), (0, 0), (96, 0), (0, 0)]]
def P2n2 : Fin 3 → Dense := ![[(0, -24), (0, 0), (0, -24), (0, -48), (96, 0), (0, 48), (0, 24), (0, 0), (0, 24), (-48, 0), (0, -96), (48, 0), (0, 0), (0, 0), (0, 0), (-48, 0), (0, -96), (48, 0), (0, 24), (0, 0), (0, 24), (0, 48), (-96, 0), (0, -48), (0, -24), (0, 0), (0, -24)], [(24, 0), (0, 48), (-24, 0), (0, 0), (0, 0), (0, 0), (24, 0), (0, 48), (-24, 0), (0, -48), (0, 0), (0, -48), (0, -96), (192, 0), (0, 96), (0, 48), (0, 0), (0, 48), (-24, 0), (0, -48), (24, 0), (0, 0), (0, 0), (0, 0), (-24, 0), (0, -48), (24, 0)], [(0, -24), (48, 0), (0, 24), (0, 48), (0, 0), (0, 48), (0, 24), (-48, 0), (0, -24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, -24), (48, 0), (0, 24), (0, 48), (0, 0), (0, 48), (0, 24), (-48, 0), (0, -24)]]
def P3v0 : Fin 3 → Dense := ![[(-8, 0), (0, 0), (4, 0), (0, 0), (0, -8), (0, 0), (-4, 0), (0, 0), (8, 0), (0, 0), (0, 0), (0, -8), (0, 0), (-48, 0), (0, 0), (0, 8), (0, 0), (0, 0), (8, 0), (0, 0), (-4, 0), (0, 0), (0, 8), (0, 0), (4, 0), (0, 0), (-8, 0)], [(0, 0), (0, 0), (0, 4), (0, 0), (24, 0), (0, 0), (0, -4), (0, 0), (0, 0), (-16, 0), (0, 0), (8, 0), (0, 0), (0, -16), (0, 0), (-8, 0), (0, 0), (16, 0), (0, 0), (0, 0), (0, -4), (0, 0), (-24, 0), (0, 0), (0, 4), (0, 0), (0, 0)], [(0, 0), (0, 8), (0, 0), (-8, 0), (0, 0), (-8, 0), (0, 0), (0, -8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 8), (0, 0), (-8, 0), (0, 0), (-8, 0), (0, 0), (0, -8), (0, 0)]]
def P3v1 : Fin 3 → Dense := ![[(1, 0), (0, 6), (-5, 0), (-6, 0), (0, 4), (6, 0), (5, 0), (0, 6), (-1, 0), (0, -6), (-12, 0), (0, -2), (0, -12), (24, 0), (0, 12), (0, 2), (-12, 0), (0, 6), (-1, 0), (0, -6), (5, 0), (6, 0), (0, -4), (-6, 0), (-5, 0), (0, -6), (1, 0)], [(0, 3), (6, 0), (0, 1), (0, 6), (-12, 0), (0, -6), (0, -1), (6, 0), (0, -3), (2, 0), (0, 12), (-10, 0), (-12, 0), (0, 8), (12, 0), (10, 0), (0, 12), (-2, 0), (0, -3), (-6, 0), (0, -1), (0, -6), (12, 0), (0, 6), (0, 1), (-6, 0), (0, 3)], [(6, 0), (0, -4), (-6, 0), (-8, 0), (0, 0), (-8, 0), (-6, 0), (0, 4), (6, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6, 0), (0, -4), (-6, 0), (-8, 0), (0, 0), (-8, 0), (-6, 0), (0, 4), (6, 0)]]
def P3v2 : Fin 3 → Dense := ![[(1, 0), (0, -6), (-5, 0), (6, 0), (0, 4), (-6, 0), (5, 0), (0, -6), (-1, 0), (0, -6), (12, 0), (0, -2), (0, 12), (24, 0), (0, -12), (0, 2), (12, 0), (0, 6), (-1, 0), (0, 6), (5, 0), (-6, 0), (0, -4), (6, 0), (-5, 0), (0, 6), (1, 0)], [(0, 3), (-6, 0), (0, 1), (0, -6), (-12, 0), (0, 6), (0, -1), (-6, 0), (0, -3), (2, 0), (0, -12), (-10, 0), (12, 0), (0, 8), (-12, 0), (10, 0), (0, -12), (-2, 0), (0, -3), (6, 0), (0, -1), (0, 6), (12, 0), (0, -6), (0, 1), (6, 0), (0, 3)], [(-6, 0), (0, -4), (6, 0), (-8, 0), (0, 0), (-8, 0), (6, 0), (0, 4), (-6, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-6, 0), (0, -4), (6, 0), (-8, 0), (0, 0), (-8, 0), (6, 0), (0, 4), (-6, 0)]]
def P3n0 : Fin 3 → Dense := ![[(0, 0), (72, 0), (0, 24), (0, -24), (-48, 0), (0, 24), (0, -24), (72, 0), (0, 0), (96, 0), (0, -48), (48, 0), (-144, 0), (0, -96), (144, 0), (-48, 0), (0, -48), (-96, 0), (0, 0), (-72, 0), (0, -24), (0, 24), (48, 0), (0, -24), (0, 24), (-72, 0), (0, 0)], [(-48, 0), (0, 24), (-24, 0), (72, 0), (0, 48), (-72, 0), (24, 0), (0, 24), (48, 0), (0, 0), (144, 0), (0, 48), (0, -48), (-96, 0), (0, 48), (0, -48), (144, 0), (0, 0), (48, 0), (0, -24), (24, 0), (-72, 0), (0, -48), (72, 0), (-24, 0), (0, -24), (-48, 0)], [(0, 24), (48, 0), (0, -24), (0, 48), (0, 0), (0, 48), (0, -24), (-48, 0), (0, 24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 24), (48, 0), (0, -24), (0, 48), (0, 0), (0, 48), (0, -24), (-48, 0), (0, 24)]]
def P3n1 : Fin 3 → Dense := ![[(0, 36), (0, 0), (0, -12), (0, 0), (96, 0), (0, 0), (0, 12), (0, 0), (0, -36), (24, 0), (0, 0), (120, 0), (0, 0), (0, 192), (0, 0), (-120, 0), (0, 0), (-24, 0), (0, -36), (0, 0), (0, 12), (0, 0), (-96, 0), (0, 0), (0, -12), (0, 0), (0, 36)], [(-12, 0), (0, 0), (-60, 0), (0, 0), (0, -96), (0, 0), (60, 0), (0, 0), (12, 0), (0, 72), (0, 0), (0, -24), (0, 0), (192, 0), (0, 0), (0, 24), (0, 0), (0, -72), (12, 0), (0, 0), (60, 0), (0, 0), (0, 96), (0, 0), (-60, 0), (0, 0), (-12, 0)], [(0, 0), (-96, 0), (0, 0), (0, 48), (0, 0), (0, 48), (0, 0), (96, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-96, 0), (0, 0), (0, 48), (0, 0), (0, 48), (0, 0), (96, 0), (0, 0)]]
def P3n2 : Fin 3 → Dense := ![[(0, 0), (-72, 0), (0, 24), (0, 24), (-48, 0), (0, -24), (0, -24), (-72, 0), (0, 0), (96, 0), (0, 48), (48, 0), (144, 0), (0, -96), (-144, 0), (-48, 0), (0, 48), (-96, 0), (0, 0), (72, 0), (0, -24), (0, -24), (48, 0), (0, 24), (0, 24), (72, 0), (0, 0)], [(-48, 0), (0, -24), (-24, 0), (-72, 0), (0, 48), (72, 0), (24, 0), (0, -24), (48, 0), (0, 0), (-144, 0), (0, 48), (0, 48), (-96, 0), (0, -48), (0, -48), (-144, 0), (0, 0), (48, 0), (0, 24), (24, 0), (72, 0), (0, -48), (-72, 0), (-24, 0), (0, 24), (-48, 0)], [(0, -24), (48, 0), (0, 24), (0, 48), (0, 0), (0, 48), (0, 24), (-48, 0), (0, -24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, -24), (48, 0), (0, 24), (0, 48), (0, 0), (0, 48), (0, 24), (-48, 0), (0, -24)]]
def P4v0 : Fin 3 → Dense := ![[(4, 0), (0, 0), (-8, 0), (0, 0), (0, -8), (0, 0), (8, 0), (0, 0), (-4, 0), (0, 8), (0, 0), (0, 0), (0, 0), (48, 0), (0, 0), (0, 0), (0, 0), (0, -8), (-4, 0), (0, 0), (8, 0), (0, 0), (0, 8), (0, 0), (-8, 0), (0, 0), (4, 0)], [(0, -4), (0, 0), (0, 0), (0, 0), (-24, 0), (0, 0), (0, 0), (0, 0), (0, 4), (8, 0), (0, 0), (-16, 0), (0, 0), (0, -16), (0, 0), (16, 0), (0, 0), (-8, 0), (0, 4), (0, 0), (0, 0), (0, 0), (24, 0), (0, 0), (0, 0), (0, 0), (0, -4)], [(0, 0), (0, 8), (0, 0), (-8, 0), (0, 0), (-8, 0), (0, 0), (0, -8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 8), (0, 0), (-8, 0), (0, 0), (-8, 0), (0, 0), (0, -8), (0, 0)]]
def P4v1 : Fin 3 → Dense := ![[(-5, 0), (0, -6), (1, 0), (-6, 0), (0, 4), (6, 0), (-1, 0), (0, -6), (5, 0), (0, 2), (-12, 0), (0, 6), (0, 12), (-24, 0), (0, -12), (0, -6), (-12, 0), (0, -2), (5, 0), (0, 6), (-1, 0), (6, 0), (0, -4), (-6, 0), (1, 0), (0, 6), (-5, 0)], [(0, -1), (6, 0), (0, -3), (0, -6), (12, 0), (0, 6), (0, 3), (6, 0), (0, 1), (-10, 0), (0, -12), (2, 0), (-12, 0), (0, 8), (12, 0), (-2, 0), (0, -12), (10, 0), (0, 1), (-6, 0), (0, 3), (0, 6), (-12, 0), (0, -6), (0, -3), (-6, 0), (0, -1)], [(6, 0), (0, -4), (-6, 0), (-8, 0), (0, 0), (-8, 0), (-6, 0), (0, 4), (6, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6, 0), (0, -4), (-6, 0), (-8, 0), (0, 0), (-8, 0), (-6, 0), (0, 4), (6, 0)]]
def P4v2 : Fin 3 → Dense := ![[(-5, 0), (0, 6), (1, 0), (6, 0), (0, 4), (-6, 0), (-1, 0), (0, 6), (5, 0), (0, 2), (12, 0), (0, 6), (0, -12), (-24, 0), (0, 12), (0, -6), (12, 0), (0, -2), (5, 0), (0, -6), (-1, 0), (-6, 0), (0, -4), (6, 0), (1, 0), (0, -6), (-5, 0)], [(0, -1), (-6, 0), (0, -3), (0, 6), (12, 0), (0, -6), (0, 3), (-6, 0), (0, 1), (-10, 0), (0, 12), (2, 0), (12, 0), (0, 8), (-12, 0), (-2, 0), (0, 12), (10, 0), (0, 1), (6, 0), (0, 3), (0, -6), (-12, 0), (0, 6), (0, -3), (6, 0), (0, -1)], [(-6, 0), (0, -4), (6, 0), (-8, 0), (0, 0), (-8, 0), (6, 0), (0, 4), (-6, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-6, 0), (0, -4), (6, 0), (-8, 0), (0, 0), (-8, 0), (6, 0), (0, 4), (-6, 0)]]
def P4n0 : Fin 3 → Dense := ![[(0, 24), (-72, 0), (0, 0), (0, -24), (-48, 0), (0, 24), (0, 0), (-72, 0), (0, -24), (-48, 0), (0, -48), (-96, 0), (144, 0), (0, 96), (-144, 0), (96, 0), (0, -48), (48, 0), (0, -24), (72, 0), (0, 0), (0, 24), (48, 0), (0, -24), (0, 0), (72, 0), (0, 24)], [(24, 0), (0, 24), (48, 0), (-72, 0), (0, -48), (72, 0), (-48, 0), (0, 24), (-24, 0), (0, 48), (-144, 0), (0, 0), (0, -48), (-96, 0), (0, 48), (0, 0), (-144, 0), (0, -48), (-24, 0), (0, -24), (-48, 0), (72, 0), (0, 48), (-72, 0), (48, 0), (0, -24), (24, 0)], [(0, 24), (48, 0), (0, -24), (0, 48), (0, 0), (0, 48), (0, -24), (-48, 0), (0, 24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 24), (48, 0), (0, -24), (0, 48), (0, 0), (0, 48), (0, -24), (-48, 0), (0, 24)]]
def P4n1 : Fin 3 → Dense := ![[(0, -12), (0, 0), (0, 36), (0, 0), (96, 0), (0, 0), (0, -36), (0, 0), (0, 12), (-120, 0), (0, 0), (-24, 0), (0, 0), (0, -192), (0, 0), (24, 0), (0, 0), (120, 0), (0, 12), (0, 0), (0, -36), (0, 0), (-96, 0), (0, 0), (0, 36), (0, 0), (0, -12)], [(60, 0), (0, 0), (12, 0), (0, 0), (0, 96), (0, 0), (-12, 0), (0, 0), (-60, 0), (0, -24), (0, 0), (0, 72), (0, 0), (192, 0), (0, 0), (0, -72), (0, 0), (0, 24), (-60, 0), (0, 0), (-12, 0), (0, 0), (0, -96), (0, 0), (12, 0), (0, 0), (60, 0)], [(0, 0), (-96, 0), (0, 0), (0, 48), (0, 0), (0, 48), (0, 0), (96, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-96, 0), (0, 0), (0, 48), (0, 0), (0, 48), (0, 0), (96, 0), (0, 0)]]
def P4n2 : Fin 3 → Dense := ![[(0, 24), (72, 0), (0, 0), (0, 24), (-48, 0), (0, -24), (0, 0), (72, 0), (0, -24), (-48, 0), (0, 48), (-96, 0), (-144, 0), (0, 96), (144, 0), (96, 0), (0, 48), (48, 0), (0, -24), (-72, 0), (0, 0), (0, -24), (48, 0), (0, 24), (0, 0), (-72, 0), (0, 24)], [(24, 0), (0, -24), (48, 0), (72, 0), (0, -48), (-72, 0), (-48, 0), (0, -24), (-24, 0), (0, 48), (144, 0), (0, 0), (0, 48), (-96, 0), (0, -48), (0, 0), (144, 0), (0, -48), (-24, 0), (0, 24), (-48, 0), (-72, 0), (0, 48), (72, 0), (48, 0), (0, 24), (24, 0)], [(0, -24), (48, 0), (0, 24), (0, 48), (0, 0), (0, 48), (0, 24), (-48, 0), (0, -24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, -24), (48, 0), (0, 24), (0, 48), (0, 0), (0, 48), (0, 24), (-48, 0), (0, -24)]]

def Pv : ℕ → Fin 3 → Fin 3 → Dense
  | 0 => ![P0v0, P0v1, P0v2]
  | 1 => ![P1v0, P1v1, P1v2]
  | 2 => ![P2v0, P2v1, P2v2]
  | 3 => ![P3v0, P3v1, P3v2]
  | 4 => ![P4v0, P4v1, P4v2]
  | _ => fun _ _ => []
def Pn : ℕ → Fin 3 → Fin 3 → Dense
  | 0 => ![P0n0, P0n1, P0n2]
  | 1 => ![P1n0, P1n1, P1n2]
  | 2 => ![P2n0, P2n1, P2n2]
  | 3 => ![P3n0, P3n1, P3n2]
  | 4 => ![P4n0, P4n1, P4n2]
  | _ => fun _ _ => []
/-- the standard polynomial data of the star N, S - E_0, E_1, E_2. -/
def VDstd : VData := ⟨Pv 1, Pn 1, fun m => Pv (m + 2), fun m => Pn (m + 2), Pv 0, Pn 0⟩

set_option maxHeartbeats 4000000 in
theorem P0v0_eq (ta tb tc : ℝ) : evalV (P0v0) ![ta, tb, tc] = fun c => 8 * comp (numPose 0 ta tb tc (vtx 0 0)) c := by
  funext c; fin_cases c <;>
  · simp only [P0v0, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P0v1_eq (ta tb tc : ℝ) : evalV (P0v1) ![ta, tb, tc] = fun c => 8 * comp (numPose 0 ta tb tc (vtx 0 1)) c := by
  funext c; fin_cases c <;>
  · simp only [P0v1, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P0v2_eq (ta tb tc : ℝ) : evalV (P0v2) ![ta, tb, tc] = fun c => 8 * comp (numPose 0 ta tb tc (vtx 0 2)) c := by
  funext c; fin_cases c <;>
  · simp only [P0v2, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P0n0_eq (ta tb tc : ℝ) : evalV (P0n0) ![ta, tb, tc] = fun c => 64 * comp (numPose 0 ta tb tc (nB 0 0)) c := by
  funext c; fin_cases c <;>
  · simp only [P0n0, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P0n1_eq (ta tb tc : ℝ) : evalV (P0n1) ![ta, tb, tc] = fun c => 64 * comp (numPose 0 ta tb tc (nB 0 1)) c := by
  funext c; fin_cases c <;>
  · simp only [P0n1, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P0n2_eq (ta tb tc : ℝ) : evalV (P0n2) ![ta, tb, tc] = fun c => 64 * comp (numPose 0 ta tb tc (nB 0 2)) c := by
  funext c; fin_cases c <;>
  · simp only [P0n2, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P1v0_eq (ta tb tc : ℝ) : evalV (P1v0) ![ta, tb, tc] = fun c => 8 * comp (numPose 1 ta tb tc (vtx 1 0)) c := by
  funext c; fin_cases c <;>
  · simp only [P1v0, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P1v1_eq (ta tb tc : ℝ) : evalV (P1v1) ![ta, tb, tc] = fun c => 8 * comp (numPose 1 ta tb tc (vtx 1 1)) c := by
  funext c; fin_cases c <;>
  · simp only [P1v1, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P1v2_eq (ta tb tc : ℝ) : evalV (P1v2) ![ta, tb, tc] = fun c => 8 * comp (numPose 1 ta tb tc (vtx 1 2)) c := by
  funext c; fin_cases c <;>
  · simp only [P1v2, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P1n0_eq (ta tb tc : ℝ) : evalV (P1n0) ![ta, tb, tc] = fun c => 64 * comp (numPose 1 ta tb tc (nB 1 0)) c := by
  funext c; fin_cases c <;>
  · simp only [P1n0, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P1n1_eq (ta tb tc : ℝ) : evalV (P1n1) ![ta, tb, tc] = fun c => 64 * comp (numPose 1 ta tb tc (nB 1 1)) c := by
  funext c; fin_cases c <;>
  · simp only [P1n1, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P1n2_eq (ta tb tc : ℝ) : evalV (P1n2) ![ta, tb, tc] = fun c => 64 * comp (numPose 1 ta tb tc (nB 1 2)) c := by
  funext c; fin_cases c <;>
  · simp only [P1n2, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P2v0_eq (ta tb tc : ℝ) : evalV (P2v0) ![ta, tb, tc] = fun c => 8 * comp (numPose 2 ta tb tc (vtx 2 0)) c := by
  funext c; fin_cases c <;>
  · simp only [P2v0, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P2v1_eq (ta tb tc : ℝ) : evalV (P2v1) ![ta, tb, tc] = fun c => 8 * comp (numPose 2 ta tb tc (vtx 2 1)) c := by
  funext c; fin_cases c <;>
  · simp only [P2v1, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P2v2_eq (ta tb tc : ℝ) : evalV (P2v2) ![ta, tb, tc] = fun c => 8 * comp (numPose 2 ta tb tc (vtx 2 2)) c := by
  funext c; fin_cases c <;>
  · simp only [P2v2, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P2n0_eq (ta tb tc : ℝ) : evalV (P2n0) ![ta, tb, tc] = fun c => 64 * comp (numPose 2 ta tb tc (nB 2 0)) c := by
  funext c; fin_cases c <;>
  · simp only [P2n0, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P2n1_eq (ta tb tc : ℝ) : evalV (P2n1) ![ta, tb, tc] = fun c => 64 * comp (numPose 2 ta tb tc (nB 2 1)) c := by
  funext c; fin_cases c <;>
  · simp only [P2n1, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P2n2_eq (ta tb tc : ℝ) : evalV (P2n2) ![ta, tb, tc] = fun c => 64 * comp (numPose 2 ta tb tc (nB 2 2)) c := by
  funext c; fin_cases c <;>
  · simp only [P2n2, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P3v0_eq (ta tb tc : ℝ) : evalV (P3v0) ![ta, tb, tc] = fun c => 8 * comp (numPose 3 ta tb tc (vtx 3 0)) c := by
  funext c; fin_cases c <;>
  · simp only [P3v0, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P3v1_eq (ta tb tc : ℝ) : evalV (P3v1) ![ta, tb, tc] = fun c => 8 * comp (numPose 3 ta tb tc (vtx 3 1)) c := by
  funext c; fin_cases c <;>
  · simp only [P3v1, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P3v2_eq (ta tb tc : ℝ) : evalV (P3v2) ![ta, tb, tc] = fun c => 8 * comp (numPose 3 ta tb tc (vtx 3 2)) c := by
  funext c; fin_cases c <;>
  · simp only [P3v2, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P3n0_eq (ta tb tc : ℝ) : evalV (P3n0) ![ta, tb, tc] = fun c => 64 * comp (numPose 3 ta tb tc (nB 3 0)) c := by
  funext c; fin_cases c <;>
  · simp only [P3n0, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P3n1_eq (ta tb tc : ℝ) : evalV (P3n1) ![ta, tb, tc] = fun c => 64 * comp (numPose 3 ta tb tc (nB 3 1)) c := by
  funext c; fin_cases c <;>
  · simp only [P3n1, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P3n2_eq (ta tb tc : ℝ) : evalV (P3n2) ![ta, tb, tc] = fun c => 64 * comp (numPose 3 ta tb tc (nB 3 2)) c := by
  funext c; fin_cases c <;>
  · simp only [P3n2, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P4v0_eq (ta tb tc : ℝ) : evalV (P4v0) ![ta, tb, tc] = fun c => 8 * comp (numPose 4 ta tb tc (vtx 4 0)) c := by
  funext c; fin_cases c <;>
  · simp only [P4v0, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P4v1_eq (ta tb tc : ℝ) : evalV (P4v1) ![ta, tb, tc] = fun c => 8 * comp (numPose 4 ta tb tc (vtx 4 1)) c := by
  funext c; fin_cases c <;>
  · simp only [P4v1, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P4v2_eq (ta tb tc : ℝ) : evalV (P4v2) ![ta, tb, tc] = fun c => 8 * comp (numPose 4 ta tb tc (vtx 4 2)) c := by
  funext c; fin_cases c <;>
  · simp only [P4v2, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P4n0_eq (ta tb tc : ℝ) : evalV (P4n0) ![ta, tb, tc] = fun c => 64 * comp (numPose 4 ta tb tc (nB 4 0)) c := by
  funext c; fin_cases c <;>
  · simp only [P4n0, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P4n1_eq (ta tb tc : ℝ) : evalV (P4n1) ![ta, tb, tc] = fun c => 64 * comp (numPose 4 ta tb tc (nB 4 1)) c := by
  funext c; fin_cases c <;>
  · simp only [P4n1, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
set_option maxHeartbeats 4000000 in
theorem P4n2_eq (ta tb tc : ℝ) : evalV (P4n2) ![ta, tb, tc] = fun c => 64 * comp (numPose 4 ta tb tc (nB 4 2)) c := by
  funext c; fin_cases c <;>
  · simp only [P4n2, evalV, evalD, dget, Fin.sum_univ_three, numPose, axis, axisT, vtx, nB, cross, smul, RzN, RyN, RxN, zval, comp]
    all_goals (try norm_num)
    all_goals (try ring_nf)
    all_goals (try simp only [s3sq, s3p3, s3p4])
    all_goals (try ring_nf)
theorem Pv_eq (n : ℕ) (hn : n < 5) (i : Fin 3) (ta tb tc : ℝ) :
    evalV (Pv n i) ![ta, tb, tc] = fun c => 8 * comp (numPose n ta tb tc (vtx n i)) c := by
  interval_cases n <;> fin_cases i
  exacts [P0v0_eq ta tb tc, P0v1_eq ta tb tc, P0v2_eq ta tb tc, P1v0_eq ta tb tc, P1v1_eq ta tb tc, P1v2_eq ta tb tc, P2v0_eq ta tb tc, P2v1_eq ta tb tc, P2v2_eq ta tb tc, P3v0_eq ta tb tc, P3v1_eq ta tb tc, P3v2_eq ta tb tc, P4v0_eq ta tb tc, P4v1_eq ta tb tc, P4v2_eq ta tb tc]
theorem Pn_eq (n : ℕ) (hn : n < 5) (i : Fin 3) (ta tb tc : ℝ) :
    evalV (Pn n i) ![ta, tb, tc] = fun c => 64 * comp (numPose n ta tb tc (nB n i)) c := by
  interval_cases n <;> fin_cases i
  exacts [P0n0_eq ta tb tc, P0n1_eq ta tb tc, P0n2_eq ta tb tc, P1n0_eq ta tb tc, P1n1_eq ta tb tc, P1n2_eq ta tb tc, P2n0_eq ta tb tc, P2n1_eq ta tb tc, P2n2_eq ta tb tc, P3n0_eq ta tb tc, P3n1_eq ta tb tc, P3n2_eq ta tb tc, P4n0_eq ta tb tc, P4n1_eq ta tb tc, P4n2_eq ta tb tc]

/-- product of the three half-angle numerators. -/
lemma rot_num (A B C : ℝ) (w : V3 ℝ) :
    smul ((1 + A ^ 2) * (1 + B ^ 2) * (1 + C ^ 2)) (RzT A (RyT B (RxT C w))) = RzN A (RyN B (RxN C w)) := by
  have h1 : (1 + A ^ 2) ≠ 0 := by positivity
  have h2 : (1 + B ^ 2) ≠ 0 := by positivity
  have h3 : (1 + C ^ 2) ≠ 0 := by positivity
  simp only [smul, RzT, RyT, RxT, RzN, RyN, RxN, cT, sT, V3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- the pose numerator: `(1+ta²)(1+tb²)(1+tc²) • poseR n x v = numPose n ta tb tc v` for triangle `n ≥ 1`
with its three Euler angles in `(-π, π)` and `ta = tan(a/2)` etc. -/
theorem poseR_num (n : ℕ) (hn : n ≠ 0) (x : ℕ → ℝ) (v : V3 ℝ)
    (ha : |x (offTab.getD n 0)| < Real.pi) (hb : |x (offTab.getD n 0 + 1)| < Real.pi)
    (hc : |x (offTab.getD n 0 + 2)| < Real.pi) :
    smul ((1 + Real.tan (x (offTab.getD n 0) / 2) ^ 2) * (1 + Real.tan (x (offTab.getD n 0 + 1) / 2) ^ 2)
      * (1 + Real.tan (x (offTab.getD n 0 + 2) / 2) ^ 2)) (poseR n x v)
    = numPose n (Real.tan (x (offTab.getD n 0) / 2)) (Real.tan (x (offTab.getD n 0 + 1) / 2))
        (Real.tan (x (offTab.getD n 0 + 2) / 2)) v := by
  simp only [poseR, numPose, hn, ite_false]
  rw [← RzT_eq _ ha, ← RyT_eq _ hb, ← RxT_eq _ hc, ← axis_smul, rot_num]

end
end N5Pilot.AC
