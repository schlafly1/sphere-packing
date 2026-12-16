/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
b4, data: rational enclosures (width about 4e-9) of the 18 × 15 body Jacobian J at q*(6),
each checked by realfp over a tightened atom box (atoms checked over StarBox).
-/
import N6.Flex.Dsym

namespace N6.Flex

open Real SphereTriangles Matrix N6.Exist N6.Center Interval64.KF RealFP RealFP.Roots

set_option linter.concreteInstances false

def lqQ : Fin 3 → Fin 3 → Fin 3 → ℚ :=
  ![![![0, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]],
    ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]]

def LqE (q : Fin 3) : Fin 3 → Fin 3 → IExpr := fun a b => .rat (lqQ q a b)

theorem LqE_dm (xs : List ℝ) (q : Fin 3) : dm xs (LqE q) = Lq q := by
  ext a b; fin_cases q <;> fin_cases a <;> fin_cases b <;> simp [LqE, lqQ, Lq, dm, IExpr.denote]

/-! ### Tighter atom enclosures (width about 6e-11) -/

def atomBox2Z : List (ℤ × ℤ) :=
  [(8542597269310, 8542597269911), (5198464377690, 5198464378291), (4642558657258, 4642558657859),
   (-2267005013782, -2267005013181), (8561970414270, 8561970414871), (4387898084794, 4387898085395),
   (8985897305746, 8985897306347), (-300, 300), (-7693698688575, -7693698687974),
   (3756905358373, 3756905358974), (5166494228867, 5166494229468), (8972152472298, 8972152472899),
   (-4415934783384, -4415934782783)]

def atomBox2 : List (ℚ × ℚ) := atomBox2Z.map fun z => ((z.1 : ℚ) / 10 ^ 13, (z.2 : ℚ) / 10 ^ 13)

def atomOK2 (k : Nat) : Bool :=
  checkK (atomE.getD k (.rat 0)) (gGe (KI.ofRat (atomBox2.getD k (0, 0)).1).hi) .leaf (boxes bs) &&
  checkK (atomE.getD k (.rat 0)) (gLe (KI.ofRat (atomBox2.getD k (0, 0)).2).lo) .leaf (boxes bs)

theorem atoms_ok2 : (List.range 13).all atomOK2 = true := by native_decide

theorem atomsS_inBoxes2 : InBoxes atomsS atomBox2 := by
  have hxs : InBoxes [starParam.1, starParam.2.1, starParam.2.2] bs :=
    (inBoxes_iff_starBox starParam).2 starParam_spec.1
  have hok := atoms_ok2
  simp only [List.all_eq_true, List.mem_range] at hok
  rw [RealFP.Roots.inBoxes_iff, atomsS_eq]
  refine ⟨by simp [atomE, atomBox2, atomBox2Z], fun j hj => ?_⟩
  have h := hok j (by simpa [atomBox2, atomBox2Z] using hj)
  simp only [atomOK2, Bool.and_eq_true] at h
  have hd : (atomE.map (fun e => e.denote [starParam.1, starParam.2.1, starParam.2.2])).getD j 0 =
      (atomE.getD j (.rat 0)).denote [starParam.1, starParam.2.1, starParam.2.2] := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases atomE[j]? <;> simp [IExpr.denote]
  rw [hd]
  exact ⟨prove_ge _ _ _ _ h.1 _ hxs, prove_le _ _ _ _ h.2 _ hxs⟩

/-! ### J in the atoms -/

def N0AE (a : Fin 3) : Fin 3 → IExpr := crossE (refAE a) (refAE (a + 1))

/-- J_m,(b,q) as an expression in the atoms. -/
def JE (m : Fin 18) (b : Fin 5) (q : Fin 3) : IExpr :=
  .add (if b.succ = (incs m).1 then dotE (mulVecE (frameE (incs m).2.2.1) (N0AE (incs m).2.2.2))
      (mulVecE (frameE (incs m).1) (mulVecE (LqE q) (refAE (incs m).2.1))) else .rat 0)
    (if b.succ = (incs m).2.2.1 then
      dotE (mulVecE (frameE (incs m).2.2.1) (mulVecE (LqE q) (N0AE (incs m).2.2.2)))
        (mulVecE (frameE (incs m).1) (refAE (incs m).2.1)) else .rat 0)

theorem frameE_S (k : Fin 6) : dm atomsS (frameE k) = RD3 k := frameE_denote _ _ _ _ _ k

theorem refAE_S (p : Fin 3) : dv atomsS (refAE p) = V0 p := refAE_denote _ _ _ _ _ p

theorem N0AE_S (a : Fin 3) : dv atomsS (N0AE a) = N0 a := by
  rw [N0AE, crossE_denote, refAE_S, refAE_S]; rfl

theorem JE_S (m : Fin 18) (b : Fin 5) (q : Fin 3) : (JE m b q).denote atomsS = Jb m b q := by
  simp only [JE, Jb, Jf, IExpr.denote]
  congr 1 <;> split_ifs <;>
    simp only [IExpr.denote, dotE_denote, mulVecE_denote, frameE_S, LqE_dm, refAE_S, N0AE_S,
      Rat.cast_zero]

def Jtab : List (List (ℤ × ℤ)) := [
  [(20218786127, 20218790128), (-995002024504, -995002020503), (-24607658555, -24607654554), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (519574572078, 519574576079), (722813348861, 722813352862), (-445675312878, -445675308877), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-871806424369, -871806420368), (479991025099, 479991029100), (-24607658555, -24607654554), (0, 0), (0, 0), (0, 0)],
  [(-891104373440, -891104369439), (-263563946249, -263563942248), (-357085996452, -357085992451), (20218786127, 20218790128), (-995002024504, -995002020503), (-24607658555, -24607654554), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(813836358993, 813836362994), (-70015325668, -70015321667), (569044454009, 569044458010), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (519574572078, 519574576079), (722813348861, 722813352862), (-445675312878, -445675308877), (0, 0), (0, 0), (0, 0)],
  [(-346283133547, -346283129546), (739810622978, 739810626979), (569044454009, 569044458010), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-871806424369, -871806420368), (479991025099, 479991029100), (-24607658555, -24607654554)],
  [(0, 0), (0, 0), (0, 0), (-891104373440, -891104369439), (-263563946249, -263563942248), (-357085996452, -357085992451), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (-346283133547, -346283129546), (739810622978, 739810626979), (569044454009, 569044458010), (-871806424369, -871806420368), (479991025099, 479991029100), (-24607658555, -24607654554), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (813836358993, 813836362994), (-70015325668, -70015321667), (569044454009, 569044458010), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (519574572078, 519574576079), (722813348861, 722813352862), (-445675312878, -445675308877)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (813836358993, 813836362994), (-70015325668, -70015321667), (569044454009, 569044458010), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (-871806424369, -871806420368), (479991025099, 479991029100), (-24607658555, -24607654554), (-346283133547, -346283129546), (739810622978, 739810626979), (569044454009, 569044458010), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-891104373440, -891104369439), (-263563946249, -263563942248), (-357085996452, -357085992451), (0, 0), (0, 0), (0, 0), (20218786127, 20218790128), (-995002024504, -995002020503), (-24607658555, -24607654554)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-346283133547, -346283129546), (739810622978, 739810626979), (569044454009, 569044458010), (0, 0), (0, 0), (0, 0)],
  [(519574572078, 519574576079), (722813348861, 722813352862), (-445675312878, -445675308877), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (813836358993, 813836362994), (-70015325668, -70015321667), (569044454009, 569044458010), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20218786127, 20218790128), (-995002024504, -995002020503), (-24607658555, -24607654554), (-891104373440, -891104369439), (-263563946249, -263563942248), (-357085996452, -357085992451), (0, 0), (0, 0), (0, 0)],
  [(-871806424369, -871806420368), (479991025099, 479991029100), (-24607658555, -24607654554), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-346283133547, -346283129546), (739810622978, 739810626979), (569044454009, 569044458010)],
  [(0, 0), (0, 0), (0, 0), (519574572078, 519574576079), (722813348861, 722813352862), (-445675312878, -445675308877), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (813836358993, 813836362994), (-70015325668, -70015321667), (569044454009, 569044458010)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20218786127, 20218790128), (-995002024504, -995002020503), (-24607658555, -24607654554), (-891104373440, -891104369439), (-263563946249, -263563942248), (-357085996452, -357085992451)]]

/-- Lower and upper bounds (numerators over 10^12). -/
def Jlo (m r : ℕ) : ℚ := (((Jtab.getD m []).getD r (0, 0)).1 : ℚ) / 10 ^ 12
def Jhi (m r : ℕ) : ℚ := (((Jtab.getD m []).getD r (0, 0)).2 : ℚ) / 10 ^ 12

def jEntryOK (m : Fin 18) (b : Fin 5) (q : Fin 3) : Bool :=
  checkK (JE m b q) (gGe (KI.ofRat (Jlo m (3 * b.val + q.val))).hi) .leaf (boxes atomBox2) &&
  checkK (JE m b q) (gLe (KI.ofRat (Jhi m (3 * b.val + q.val))).lo) .leaf (boxes atomBox2)

def jOK : Bool :=
  (List.finRange 18).all fun m => (List.finRange 5).all fun b => (List.finRange 3).all fun q =>
    jEntryOK m b q

theorem j_ok : jOK = true := by native_decide

theorem Jb_bounds (m : Fin 18) (b : Fin 5) (q : Fin 3) :
    (Jlo m (3 * b.val + q.val) : ℝ) ≤ Jb m b q ∧ Jb m b q ≤ Jhi m (3 * b.val + q.val) := by
  have h := j_ok
  simp only [jOK, List.all_eq_true, List.mem_finRange, true_implies] at h
  have h2 := h m b q
  simp only [jEntryOK, Bool.and_eq_true] at h2
  rw [← JE_S]
  exact ⟨prove_ge _ _ _ _ h2.1 _ atomsS_inBoxes2, prove_le _ _ _ _ h2.2 _ atomsS_inBoxes2⟩

end N6.Flex
