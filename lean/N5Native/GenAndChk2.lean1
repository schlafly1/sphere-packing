/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.GenAndChk
/-!
# `gc2`: the fused generator + checker with a second-chance planner (trusted skeleton; soundness in
`N5Native.Sound2`)

Identical to `gc` except at the two places where `gc` gives up or blindly splits:
* a proposed kill that `killOKd` rejects: first try the arc-consistency rounds of `acRounds` (decided by
  `runStepsK` + `finOK`), then split (children continue from the AC-reduced domain);
* `plan = .fail` (an rfar survivor at `MINSIZE`): try the AC rounds, then split the widest (scaled) coordinate
  at its midpoint anyway (`splitNoMin`, no `MINSIZE` floor; depth bounded by the fuel).
The extra proposals are untrusted like `plan`: every leaf is still decided by `inCollar` / `killOKd` / `runStepsK`.
-/
namespace N5Native
open N5F64

/-- `splitChoice` without the `MINSIZE` survivor test (collar clip, else widest scaled coordinate at midpoint) -/
def splitNoMin (box : Box) (south4 : Bool) : Nat × Int64 := Id.run do
  let b := fbox box
  let sc := scAll b
  let mut best : Float := -1
  let mut bd := 0
  for j in [0:8] do
    let mut w := b.h j - b.l j
    if j % 2 == 1 then
      let i := j / 2
      let mut s := sc[2 * i]!.1.hi
      if i == 3 && south4 then s := max s (2 * (scIv (kHalf * b.l 6) (kHalf * b.h 6)).2.hi)
      w := w * s
    if w > best then best := w; bd := j
  let I := getB box bd
  return (bd, fdiv (I.lo + I.hi) 2)

/-- the AC steps / emptied triangle the planner would propose at `box` from `dom` -/
def acP (s : Bool) (box : Box) (dom : Dom) : List Step × Option Nat := acRounds (fbox box) s dom

def gc2 : Nat → Bool → Box → Dom → Bool
  | 0, _, _, _ => false
  | f + 1, s, box, dom =>
    if inCollar box then true else
    match plan s box dom with
    | .fail =>
      (runStepsK s box dom (acP s box dom).1).2.2 && finOK (acP s box dom).2 (runStepsK s box dom (acP s box dom).1).2.1 ||
        (decide ((splitNoMin box s).1 < 8) &&
          ((getB box (splitNoMin box s).1).lo < (splitNoMin box s).2 && (splitNoMin box s).2 < (getB box (splitNoMin box s).1).hi) &&
          gc2 f s (setHi box (splitNoMin box s).1 (splitNoMin box s).2) (runStepsK s box dom (acP s box dom).1).2.1 &&
          gc2 f s (setLo box (splitNoMin box s).1 (splitNoMin box s).2) (runStepsK s box dom (acP s box dom).1).2.1)
    | .kill r a b d m =>
      killOKd (kdata box) box r a b ||
        ((runStepsK s box dom (acP s box dom).1).2.2 && finOK (acP s box dom).2 (runStepsK s box dom (acP s box dom).1).2.1 ||
          (decide (d < 8) && gc2 f s (setHi box d m) (runStepsK s box dom (acP s box dom).1).2.1 &&
            gc2 f s (setLo box d m) (runStepsK s box dom (acP s box dom).1).2.1))
    | .shave d m low r a b =>
      decide (d < 8) &&
        (if low then
          (killOKd (kdata (setHi box d m)) (setHi box d m) r a b || gc2 f s (setHi box d m) dom) &&
            gc2 f s (setLo box d m) dom
        else
          gc2 f s (setHi box d m) dom &&
            (killOKd (kdata (setLo box d m)) (setLo box d m) r a b || gc2 f s (setLo box d m) dom))
    | .ac steps fin d m =>
      (runStepsK s box dom steps).2.2 && finOK fin (runStepsK s box dom steps).2.1 ||
        (decide (d < 8) && gc2 f s (setHi box d m) (runStepsK s box dom steps).2.1 &&
          gc2 f s (setLo box d m) (runStepsK s box dom steps).2.1)
    | .split d m => decide (d < 8) && gc2 f s (setHi box d m) dom && gc2 f s (setLo box d m) dom

/-- **the second-chance fused generator + checker for one unit** -/
def genAndChk2 (u : UnitB) : Bool := gc2 FUEL u.south u.box dom0s

end N5Native
