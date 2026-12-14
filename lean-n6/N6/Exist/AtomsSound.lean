/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The atom enclosures at the antiprism parameters (from `atoms_ok`), and the interval facts
about the antiprism's incidences used by the existence proof.
-/
import N6.Exist.Atoms

namespace N6.Exist

open Real SphereTriangles Interval64.KF RealFP RealFP.Roots N6.Center Matrix

set_option linter.concreteInstances false

section
variable [ExtTbl] [ExtSem]

theorem atomE_denote (θ t φ : ℝ) : atomE.map (fun e => e.denote [θ, t, φ]) =
    atomList (√((1 - edgeCosOfAngle θ) * 2 / 3)) (√(1 - √((1 - edgeCosOfAngle θ) * 2 / 3) ^ 2))
      (R0 t φ) (c2Axis θ t φ 0) (c2Axis θ t φ 1) := by
  have hR : dm [θ, t, φ] R0E = R0 t φ := by
    rw [R0E, matMulE_denote, rotYE_denote, rotZE_denote]; rfl
  have hR' : ∀ i j, (R0E i j).denote [θ, t, φ] = R0 t φ i j := fun i j => by
    rw [← hR]; rfl
  have hn : dv [θ, t, φ] nE = R0 t φ *ᵥ cross (refVerts θ 2) (refVerts θ 0) := by
    rw [nE, mulVecE_denote, hR, crossE_denote, refE_denote, refE_denote]
  have hn' : ∀ i, (nE i).denote [θ, t, φ] = (R0 t φ *ᵥ cross (refVerts θ 2) (refVerts θ 0)) i :=
    fun i => by rw [← hn]; rfl
  simp only [atomE, atomList, List.map_cons, List.map_nil, hR']
  refine List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, ?_⟩⟩
  · simp [srE, caE, vθ, IExpr.denote, edgeCosOfAngle]
  · simp [crE, srE, caE, vθ, IExpr.denote, edgeCosOfAngle]
  · simp [u0E, u1E, ρE, IExpr.denote, hn', c2Axis, neg_div]
end

theorem atomsS_eq : atomsS = atomE.map (fun e => e.denote [starParam.1, starParam.2.1, starParam.2.2]) := by
  rw [atomE_denote]; rfl

theorem atomsS_inBoxes : InBoxes atomsS atomBox := by
  have hxs : InBoxes [starParam.1, starParam.2.1, starParam.2.2] bs :=
    (inBoxes_iff_starBox starParam).2 starParam_spec.1
  have hok := atoms_ok
  simp only [List.all_eq_true, List.mem_range] at hok
  rw [inBoxes_iff, atomsS_eq]
  refine ⟨by simp [atomE, atomBox], fun j hj => ?_⟩
  have h := hok j (by simpa [atomBox] using hj)
  simp only [atomOK, Bool.and_eq_true] at h
  have hd : (atomE.map (fun e => e.denote [starParam.1, starParam.2.1, starParam.2.2])).getD j 0 =
      (atomE.getD j (.rat 0)).denote [starParam.1, starParam.2.1, starParam.2.2] := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases atomE[j]? <;> simp [IExpr.denote]
  rw [hd]
  exact ⟨prove_ge _ _ _ _ h.1 _ hxs, prove_le _ _ _ _ h.2 _ hxs⟩

/-! ### Incidence facts -/

theorem inc_eq (A : Fin 6) (a b : Fin 3) (B : Fin 6) (q : Fin 3) :
    (incE A a b B q).denote atomsS =
      dot (cross (antiprismVerts A a) (antiprismVerts A b)) (antiprismVerts B q) := by
  rw [atomsS, incE_denote, antiprismVerts_eq, antiprismVerts_eq, antiprismVerts_eq]

theorem plane_eq (A B C : Fin 6) (q : Fin 3) :
    (planeE A B C q).denote atomsS =
      dot ((antiprismVerts A 0 + antiprismVerts A 1 + antiprismVerts A 2) -
        (antiprismVerts B 0 + antiprismVerts B 1 + antiprismVerts B 2)) (antiprismVerts C q) := by
  simp only [atomsS, planeE_denote, antiprismVerts_eq]

theorem neg_of_ok (e : IExpr) (h : checkK e (gLt (KI.ofRat 0).lo) .leaf (boxes atomBox) = true) :
    e.denote atomsS < 0 := by
  simpa using prove_lt e atomBox 0 .leaf h atomsS atomsS_inBoxes

theorem pos_of_ok (e : IExpr) (h : checkK e (gGt (KI.ofRat 0).hi) .leaf (boxes atomBox) = true) :
    0 < e.denote atomsS := by
  simpa using prove_gt e atomBox 0 .leaf h atomsS atomsS_inBoxes

/-- Strictly negative incidences: dot(n, v) < 0 for an edge normal n of A and a vertex v of B. -/
def negIncs : List (Fin 6 × Fin 3 × Fin 3 × Fin 6 × Fin 3) :=
  [(1, 1, 2, 0, 0), (1, 1, 2, 0, 2), (0, 1, 2, 2, 0), (0, 1, 2, 2, 2), (2, 1, 2, 1, 0), (2, 1, 2, 1, 2),
   (3, 1, 2, 4, 0), (3, 1, 2, 4, 2), (5, 1, 2, 3, 0), (5, 1, 2, 3, 2), (4, 1, 2, 5, 0), (4, 1, 2, 5, 2),
   (0, 2, 0, 3, 1), (1, 2, 0, 4, 1), (2, 2, 0, 5, 1),
   (0, 0, 1, 4, 2), (1, 0, 1, 5, 2), (2, 0, 1, 3, 2)]

def farPairs : List (Fin 6 × Fin 6) := [(0, 5), (1, 3), (2, 4)]

def incOK : Bool :=
  negIncs.all (fun x => checkK (incE x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (gLt (KI.ofRat 0).lo) .leaf
    (boxes atomBox)) &&
  farPairs.all (fun x => (List.finRange 3).all fun q =>
    checkK (planeE x.1 x.2 x.1 q) (gGt (KI.ofRat 0).hi) .leaf (boxes atomBox) &&
    checkK (planeE x.1 x.2 x.2 q) (gLt (KI.ofRat 0).lo) .leaf (boxes atomBox))

theorem incOK_true : incOK = true := by native_decide

theorem inc_neg {A : Fin 6} {a b : Fin 3} {B : Fin 6} {q : Fin 3} (h : (A, a, b, B, q) ∈ negIncs) :
    dot (cross (antiprismVerts A a) (antiprismVerts A b)) (antiprismVerts B q) < 0 := by
  have := incOK_true
  simp only [incOK, Bool.and_eq_true, List.all_eq_true] at this
  have h' := neg_of_ok _ (this.1 (A, a, b, B, q) h)
  rwa [inc_eq] at h'

theorem plane_sep {A B : Fin 6} (h : (A, B) ∈ farPairs) (q : Fin 3) :
    0 < dot ((antiprismVerts A 0 + antiprismVerts A 1 + antiprismVerts A 2) -
        (antiprismVerts B 0 + antiprismVerts B 1 + antiprismVerts B 2)) (antiprismVerts A q) ∧
    dot ((antiprismVerts A 0 + antiprismVerts A 1 + antiprismVerts A 2) -
        (antiprismVerts B 0 + antiprismVerts B 1 + antiprismVerts B 2)) (antiprismVerts B q) < 0 := by
  have := incOK_true
  simp only [incOK, Bool.and_eq_true, List.all_eq_true] at this
  have h2 := this.2 (A, B) h q (List.mem_finRange q)
  have p1 := pos_of_ok _ h2.1
  have p2 := neg_of_ok _ h2.2
  rw [plane_eq] at p1 p2
  exact ⟨p1, p2⟩

end N6.Exist
