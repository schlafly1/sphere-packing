/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.Gen
/-!
# The fused generator + checker `gc` (trusted skeleton; soundness in `N5Native.Sound`)

`gc fuel s box dom` asks the untrusted proposer `plan` what to do at the node and decides the proposal with the
proved `N5F64` functions only: `inCollar`, `killOKd (kdata ·)` (= `killOK`, `killOKd_eq`), `runStepsK`
(= `runSteps`, `runStepsK_eq`). If a proposed leaf is rejected the node is split instead (fallback), so a wrong
`Float` proposal can only cost time, never soundness. No tree is built: `gc = true` implies that an accepting
`N5F64.Tree` *exists* (`N5Native.gc_sound`).
-/
namespace N5Native
open N5F64

def finOK : Option Nat → Dom → Bool
  | some i, d => decide (1 ≤ i) && decide (i ≤ 4) && (getD' d (i - 1)).isEmpty
  | none, _ => false

def gc : Nat → Bool → Box → Dom → Bool
  | 0, _, _, _ => false
  | f + 1, s, box, dom =>
    if inCollar box then true else
    match plan s box dom with
    | .fail => false
    | .kill r a b d m =>
      killOKd (kdata box) box r a b ||
        (decide (d < 8) && gc f s (setHi box d m) dom && gc f s (setLo box d m) dom)
    | .shave d m low r a b =>
      decide (d < 8) &&
        (if low then
          (killOKd (kdata (setHi box d m)) (setHi box d m) r a b || gc f s (setHi box d m) dom) &&
            gc f s (setLo box d m) dom
        else
          gc f s (setHi box d m) dom &&
            (killOKd (kdata (setLo box d m)) (setLo box d m) r a b || gc f s (setLo box d m) dom))
    | .ac steps fin d m =>
      (runStepsK s box dom steps).2.2 && finOK fin (runStepsK s box dom steps).2.1 ||
        (decide (d < 8) && gc f s (setHi box d m) (runStepsK s box dom steps).2.1 &&
          gc f s (setLo box d m) (runStepsK s box dom steps).2.1)
    | .split d m => decide (d < 8) && gc f s (setHi box d m) dom && gc f s (setLo box d m) dom

/-- a far-search unit: its exact `Int64` box and frame flag -/
structure UnitB where
  south : Bool
  box : Box

/-- fuel: a depth bound (rfar's deepest unit among the test units is 940) -/
def FUEL : Nat := 20000

/-- **the fused generator + checker for one unit** -/
def genAndChk (u : UnitB) : Bool := gc FUEL u.south u.box dom0s

/-! ## delegation (sharding): `gcD` = `gc` that accepts the listed boxes as given (proved elsewhere) -/

/-- exact box equality -/
def boxEq : Box → Box → Bool
  | [], [] => true
  | I :: a, J :: b => I.lo == J.lo && I.hi == J.hi && boxEq a b
  | _, _ => false

/-- `gc` with a list `dl` of delegated sub-units: a node whose box is (exactly) the box of a listed unit is a
`.fresh` leaf whose subtree is that unit's own theorem -/
def gcD (dl : List UnitB) : Nat → Bool → Box → Dom → Bool
  | 0, _, _, _ => false
  | f + 1, s, box, dom =>
    if dl.any (fun u => boxEq u.box box) then true else
    if inCollar box then true else
    match plan s box dom with
    | .fail => false
    | .kill r a b d m =>
      killOKd (kdata box) box r a b ||
        (decide (d < 8) && gcD dl f s (setHi box d m) dom && gcD dl f s (setLo box d m) dom)
    | .shave d m low r a b =>
      decide (d < 8) &&
        (if low then
          (killOKd (kdata (setHi box d m)) (setHi box d m) r a b || gcD dl f s (setHi box d m) dom) &&
            gcD dl f s (setLo box d m) dom
        else
          gcD dl f s (setHi box d m) dom &&
            (killOKd (kdata (setLo box d m)) (setLo box d m) r a b || gcD dl f s (setLo box d m) dom))
    | .ac steps fin d m =>
      (runStepsK s box dom steps).2.2 && finOK fin (runStepsK s box dom steps).2.1 ||
        (decide (d < 8) && gcD dl f s (setHi box d m) (runStepsK s box dom steps).2.1 &&
          gcD dl f s (setLo box d m) (runStepsK s box dom steps).2.1)
    | .split d m => decide (d < 8) && gcD dl f s (setHi box d m) dom && gcD dl f s (setLo box d m) dom

/-- a shard: unit `u` with delegated sub-units `dl` -/
def shardOK (u : UnitB) (dl : List UnitB) : Bool := gcD dl FUEL u.south u.box dom0s

end N5Native
