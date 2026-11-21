/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Icosahedron data: 12 vertices `(0, ±1, ±φ)`, `(±1, ±φ, 0)`, `(±φ, 0, ±1)` (unnormalized,
`|v|² = φ + 2`, adjacent `⟨v, w⟩ = φ`), 20 positively oriented faces, neighbor table, antipodes.
All facts are checked by `simp` + `linarith` from `φ² = φ + 1`, or by `decide` on the index tables.
-/
module

public import RP2.ConeVol
public meta import RP2.ConeVol
public import Mathlib.NumberTheory.Real.GoldenRatio
public meta import Mathlib.NumberTheory.Real.GoldenRatio

@[expose] public section

namespace SphereTriangles

noncomputable section

namespace RP2

/-- The golden ratio, as an opaque constant (so `simp` does not unfold it). -/
def gφ : ℝ := Real.goldenRatio

lemma gφ_sq : gφ ^ 2 = gφ + 1 := Real.goldenRatio_sq
lemma gφ_gt : 1 < gφ := Real.one_lt_goldenRatio
lemma gφ_lt : gφ < 2 := Real.goldenRatio_lt_two
lemma gφ_cube : gφ ^ 3 = 2 * gφ + 1 := by
  have h := gφ_sq; have : gφ ^ 3 = gφ * gφ ^ 2 := by ring
  rw [this, h]; linear_combination h

/-- Unnormalized icosahedron vertices. -/
def iv : Fin 12 → Vec3 :=
  ![![0, 1, gφ], ![0, -1, gφ], ![0, 1, -gφ], ![0, -1, -gφ], ![1, gφ, 0], ![-1, gφ, 0],
    ![1, -gφ, 0], ![-1, -gφ, 0], ![gφ, 0, 1], ![-gφ, 0, 1], ![gφ, 0, -1], ![-gφ, 0, -1]]

/-- Faces (positively oriented vertex triples). -/
def ifc : Fin 20 → Fin 3 → Fin 12 :=
  ![![0, 1, 8], ![0, 9, 1], ![0, 4, 5], ![0, 8, 4], ![0, 5, 9], ![1, 7, 6], ![1, 6, 8],
    ![1, 9, 7], ![2, 10, 3], ![2, 3, 11], ![2, 5, 4], ![2, 4, 10], ![2, 11, 5], ![3, 6, 7],
    ![3, 10, 6], ![3, 7, 11], ![4, 8, 10], ![5, 11, 9], ![6, 10, 8], ![7, 9, 11]]

/-- Neighbor across edge `m` (the edge opposite vertex `m`). -/
def nb : Fin 20 → Fin 3 → Fin 20 :=
  ![![6, 3, 1], ![7, 0, 4], ![10, 4, 3], ![16, 2, 0], ![17, 1, 2], ![13, 6, 7], ![18, 0, 5],
    ![19, 5, 1], ![14, 9, 11], ![15, 12, 8], ![2, 11, 12], ![16, 8, 10], ![17, 10, 9],
    ![5, 15, 14], ![18, 13, 8], ![19, 9, 13], ![18, 11, 3], ![19, 4, 12], ![16, 6, 14],
    ![17, 15, 7]]

def anti : Fin 12 → Fin 12 := ![3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8]

/-- Antipodal face. -/
def af : Fin 20 → Fin 20 := ![9, 8, 13, 15, 14, 10, 12, 11, 1, 0, 5, 7, 6, 2, 4, 3, 19, 18, 17, 16]

/-- One face from each antipodal pair. -/
def sel : Fin 10 → Fin 20 := ![0, 1, 2, 3, 4, 5, 6, 7, 16, 17]

def memb (f : Fin 20) (a : Fin 12) : Bool := ifc f 0 == a || ifc f 1 == a || ifc f 2 == a

def csum (f : Fin 20) : Vec3 := fun i => iv (ifc f 0) i + iv (ifc f 1) i + iv (ifc f 2) i

lemma iv_self (a : Fin 12) : dot (iv a) (iv a) = gφ + 2 := by
  have := gφ_sq
  fin_cases a <;> simp [iv, dot] <;> linarith

lemma face_adj (f : Fin 20) :
    dot (iv (ifc f 0)) (iv (ifc f 1)) = gφ ∧ dot (iv (ifc f 1)) (iv (ifc f 2)) = gφ ∧
      dot (iv (ifc f 2)) (iv (ifc f 0)) = gφ := by
  have := gφ_sq
  fin_cases f <;> refine ⟨?_, ?_, ?_⟩ <;> simp [iv, ifc, dot] <;> linarith

lemma face_det (f : Fin 20) :
    det3 (iv (ifc f 0)) (iv (ifc f 1)) (iv (ifc f 2)) = 2 + 2 * gφ := by
  have := gφ_sq; have := gφ_cube
  fin_cases f <;> simp [iv, ifc, det3, dot, cross] <;> ring_nf <;> linarith

set_option maxHeartbeats 8000000 in
lemma score (f : Fin 20) (a : Fin 12) :
    (memb f a = true → dot (csum f) (iv a) = 3 * gφ + 2) ∧
      (memb f a = false → dot (csum f) (iv a) ≤ gφ) := by
  have := gφ_sq; have := gφ_gt
  fin_cases f <;> fin_cases a <;> simp [memb, ifc, csum, iv, dot] <;> ring_nf <;> linarith

set_option maxHeartbeats 8000000 in
lemma en_csum (f : Fin 20) (m : Fin 3) :
    cross (iv (ifc f (m + 1))) (iv (ifc f (m + 2))) = fun i => csum f i - csum (nb f m) i := by
  have := gφ_sq
  funext i
  fin_cases f <;> fin_cases m <;> fin_cases i <;> simp [ifc, nb, csum, iv, cross] <;> ring_nf <;>
    linarith

lemma iv_anti (a : Fin 12) : iv (anti a) = -iv a := by
  funext i; fin_cases a <;> fin_cases i <;> simp [iv, anti]

lemma memb_self (f : Fin 20) (k : Fin 3) : memb f (ifc f k) = true := by
  revert f k; decide

lemma memb_ne (f g : Fin 20) (h : f ≠ g) : ∃ k, memb g (ifc f k) = false := by
  revert f g; decide

lemma anti_mem (f : Fin 20) (k : Fin 3) : memb (af f) (anti (ifc f k)) = true := by
  revert f k; decide

lemma sel_inj : Function.Injective sel := by
  intro i j; revert i j; decide

lemma sel_anti (i j : Fin 10) : sel i ≠ af (sel j) := by
  revert i j; decide

end RP2

end

end SphereTriangles
