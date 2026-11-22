/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.UnitFile
import N5Native.GenAndChk2
import Lean.Data.Json

/-!
# `n5shard`: budgeted dry run of the fused search that cuts a unit into shards (UNTRUSTED tooling)

`gcB` mirrors `gcD` branch for branch (same `plan`, same trusted decisions `inCollar`/`killOKd`/`runStepsK`, same
short-circuit order). After `budget` nodes every further non-collar node it meets becomes a *delegated* child
(its exact `Int64` box is recorded and the node returns `true`). The children are cut the same way, worklist order.
Because the boxes are recorded from the very `setHi`/`setLo` values that `gcD` computes, `boxEq` matches exactly
when `shardOK u dl` is later evaluated (a mismatch would only cost time: the node would be explored instead).

Usage: `n5shard BUDGET OUT.jsonl UNIT.unit [--maxshards N]`
Output (one JSON line per shard): id, south, box [[lo,hi]×8], kids [ids], nodes, sec, ok.
-/
namespace N5Native
open N5F64

instance : Inhabited UnitB := ⟨⟨false, []⟩⟩

structure SB where
  nodes : Nat := 0
  kids : Array Box := #[]
  hits : Nat := 0
  fb : Nat := 0
  stepFail : Nat := 0
  fails : Nat := 0
  failBox : Array Box := #[]
  fbBox : Array Box := #[]

def gcB (budget : Nat) (dl : List UnitB) : Nat → Bool → Bool → Box → Dom → StateM SB Bool
  | 0, _, _, _, _ => return false
  | f + 1, root, s, box, dom => do
    if dl.any (fun u => boxEq u.box box) then modify fun st => { st with hits := st.hits + 1 }; return true
    if inCollar box then return true
    if !root && (← get).nodes ≥ budget then
      modify fun st => { st with kids := st.kids.push box }; return true
    modify fun st => { st with nodes := st.nodes + 1 }
    match plan s box dom with
    | .fail => modify (fun st => { st with fails := st.fails + 1, failBox := st.failBox.push box }); return false
    | .kill r a b d m =>
      if killOKd (kdata box) box r a b then return true
      modify fun st => { st with fb := st.fb + 1, fbBox := st.fbBox.push box }
      if !decide (d < 8) then return false
      if !(← gcB budget dl f false s (setHi box d m) dom) then return false
      gcB budget dl f false s (setLo box d m) dom
    | .shave d m low r a b =>
      if !decide (d < 8) then return false
      if low then
        if !killOKd (kdata (setHi box d m)) (setHi box d m) r a b then
          modify fun st => { st with fb := st.fb + 1 }
          if !(← gcB budget dl f false s (setHi box d m) dom) then return false
        gcB budget dl f false s (setLo box d m) dom
      else
        if !(← gcB budget dl f false s (setHi box d m) dom) then return false
        if killOKd (kdata (setLo box d m)) (setLo box d m) r a b then return true
        modify fun st => { st with fb := st.fb + 1 }
        gcB budget dl f false s (setLo box d m) dom
    | .ac steps fin d m =>
      let R := runStepsK s box dom steps
      if !R.2.2 then modify fun st => { st with stepFail := st.stepFail + 1 }
      if R.2.2 && finOK fin R.2.1 then return true
      if fin.isSome then modify fun st => { st with fb := st.fb + 1 }
      if !decide (d < 8) then return false
      if !(← gcB budget dl f false s (setHi box d m) R.2.1) then return false
      gcB budget dl f false s (setLo box d m) R.2.1
    | .split d m =>
      if !decide (d < 8) then return false
      if !(← gcB budget dl f false s (setHi box d m) dom) then return false
      gcB budget dl f false s (setLo box d m) dom

def jBox (b : Box) : String := "[" ++ ",".intercalate (b.map fun I => s!"[{I.lo},{I.hi}]") ++ "]"

/-- `--verify OUT.jsonl`: re-run every shard as `gcD` would (its children as `dl`, no budget) and check that each
child box is hit exactly once and the node count is unchanged -/
def verifyMain (fn : String) : IO UInt32 := do
  let ls := (← IO.FS.lines fn).filter (· ≠ "")
  let mut boxes : Std.HashMap String UnitB := {}
  let mut recs : Array (String × List String × Nat) := #[]
  for l in ls do
    let some j := (Lean.Json.parse l).toOption | return 3
    let id := (j.getObjValAs? String "id").toOption.get!
    let south := (j.getObjValAs? Bool "south").toOption.get!
    let bx := (j.getObjValAs? (List (List Int)) "box").toOption.get!
    let kids := (j.getObjValAs? (List String) "kids").toOption.get!
    let nodes := (j.getObjValAs? Nat "nodes").toOption.get!
    boxes := boxes.insert id ⟨south, bx.map fun p => ⟨Int64.ofInt p[0]!, Int64.ofInt p[1]!⟩⟩
    recs := recs.push (id, kids, nodes)
  let mut bad := 0
  for (id, kids, nodes) in recs do
    let u := boxes[id]!
    let dl := kids.map (boxes[·]!)
    let (ok, st) := (gcB 1000000000000 dl FUEL true u.south u.box dom0s).run {}
    if !ok || st.hits != kids.length || st.nodes != nodes then
      bad := bad + 1; IO.println s!"MISMATCH {id}: ok {ok} hits {st.hits}/{kids.length} nodes {st.nodes}/{nodes}"
  IO.println s!"verified {recs.size} shards, mismatches {bad}"
  return (if bad == 0 then 0 else 1)

/-- `--top D UNIT.unit`: the planner's own split points for the top `D` levels (with the AC-refined domains, as
`gc` would see them), printed as a top tree in JSON: {"s":d,"m":m,"l":…,"r":…} or {"leaf":box}. Kill/collar/AC
leaves above depth D become leaves too. Cost: at most 2^D plan calls. -/
partial def topJ (D : Nat) (dep : Nat) (s : Bool) (box : Box) (dom : Dom) : String :=
  let leaf := s!"\{\"leaf\":{jBox box}}"
  if dep ≥ D || inCollar box then leaf else
  let sp' (d : Nat) (m : Int64) (dom' : Dom) (dl dr : Nat) : String :=
    if d < 8 then s!"\{\"s\":{d},\"m\":{m},\"l\":{topJ D dl s (setHi box d m) dom'},\"r\":{topJ D dr s (setLo box d m) dom'}}" else leaf
  let sp (d : Nat) (m : Int64) (dom' : Dom) : String := sp' d m dom' (dep+1) (dep+1)
  match plan s box dom with
  | .fail => leaf
  | .kill .. => leaf
  | .shave d m low _ _ _ => if low then sp' d m dom D dep else sp' d m dom dep D  -- sliver = leaf, survivor keeps depth
  | .ac steps fin d m =>
    let R := runStepsK s box dom steps
    if R.2.2 && finOK fin R.2.1 then leaf else sp d m R.2.1
  | .split d m => sp d m dom

def parseCell (l : String) : Option (String × UnitB) := do
  let j ← (Lean.Json.parse l).toOption
  let id ← (j.getObjValAs? String "id").toOption
  let south ← (j.getObjValAs? Bool "south").toOption
  let bx ← (j.getObjValAs? (List (List Int)) "box").toOption
  return (id, ⟨south, bx.map fun p => ⟨Int64.ofInt p[0]!, Int64.ofInt p[1]!⟩⟩)

/-- `--trial BUDGET IN.jsonl OUT.jsonl`: budget-capped run of each cell (as `gc` would, children of the cap only
counted): ok (no `.fail` met), done (finished within the budget), nodes, fallbacks, step failures, seconds -/
def trialMain (budget : Nat) (inp out : String) : IO UInt32 := do
  let h ← IO.FS.Handle.mk out .append
  let mut bad := 0
  for l in (← IO.FS.lines inp) do
    if l.isEmpty then continue
    let some (id, u) := parseCell l | IO.println s!"bad line {l}"; return 3
    let t0 ← IO.monoNanosNow
    let (ok, st) := (gcB budget [] FUEL true u.south u.box dom0s).run {}
    let t1 ← IO.monoNanosNow
    if !ok then bad := bad + 1
    h.putStrLn s!"\{\"id\":\"{id}\",\"ok\":{ok},\"done\":{st.kids.size == 0},\"nodes\":{st.nodes},\"cut\":{st.kids.size},\"fb\":{st.fb},\"stepFail\":{st.stepFail},\"fails\":{st.fails},\"sec\":{(t1 - t0).toFloat / 1e9},\"failBox\":[{",".intercalate (st.failBox.toList.map jBox)}],\"fbBox\":[{",".intercalate (st.fbBox.toList.map jBox)}]}"
    h.flush
  return (if bad == 0 then 0 else 1)


structure SB2 where
  nodes : Nat := 0
  fb : Nat := 0
  acRescue : Nat := 0
  failNodes : Nat := 0
  failRescue : Nat := 0
  deadEnd : Nat := 0
  deadBox : Array Box := #[]

/-- `gc2` with counters and a node budget (budget exceeded = false) -/
def gcB2 (budget : Nat) : Nat → Bool → Box → Dom → StateM SB2 Bool
  | 0, _, _, _ => return false
  | f + 1, s, box, dom => do
    if inCollar box then return true
    if (← get).nodes ≥ budget then return false
    modify fun st => { st with nodes := st.nodes + 1 }
    let acTry : StateM SB2 (Bool × Dom) := do
      let R := runStepsK s box dom (acP s box dom).1
      return (R.2.2 && finOK (acP s box dom).2 R.2.1, R.2.1)
    match plan s box dom with
    | .fail =>
      modify fun st => { st with failNodes := st.failNodes + 1 }
      let (ok, d') ← acTry
      if ok then modify (fun st => { st with failRescue := st.failRescue + 1 }); return true
      let (d, m) := splitNoMin box s
      if !decide (d < 8) then return false
      let I := getB box d
      if !(I.lo < m && m < I.hi) then
        modify fun st => { st with deadEnd := st.deadEnd + 1, deadBox := st.deadBox.push box }; return false
      if !(← gcB2 budget f s (setHi box d m) d') then return false
      gcB2 budget f s (setLo box d m) d'
    | .kill r a b d m =>
      if killOKd (kdata box) box r a b then return true
      modify fun st => { st with fb := st.fb + 1 }
      let (ok, d') ← acTry
      if ok then modify (fun st => { st with acRescue := st.acRescue + 1 }); return true
      if !decide (d < 8) then return false
      if !(← gcB2 budget f s (setHi box d m) d') then return false
      gcB2 budget f s (setLo box d m) d'
    | .shave d m low r a b =>
      if !decide (d < 8) then return false
      if low then
        if !killOKd (kdata (setHi box d m)) (setHi box d m) r a b then
          if !(← gcB2 budget f s (setHi box d m) dom) then return false
        gcB2 budget f s (setLo box d m) dom
      else
        if !(← gcB2 budget f s (setHi box d m) dom) then return false
        if killOKd (kdata (setLo box d m)) (setLo box d m) r a b then return true
        gcB2 budget f s (setLo box d m) dom
    | .ac steps fin d m =>
      let R := runStepsK s box dom steps
      if R.2.2 && finOK fin R.2.1 then return true
      if !decide (d < 8) then return false
      if !(← gcB2 budget f s (setHi box d m) R.2.1) then return false
      gcB2 budget f s (setLo box d m) R.2.1
    | .split d m =>
      if !decide (d < 8) then return false
      if !(← gcB2 budget f s (setHi box d m) dom) then return false
      gcB2 budget f s (setLo box d m) dom

/-- `--trial2 BUDGET IN.jsonl OUT.jsonl` -/
def trial2Main (budget : Nat) (inp out : String) : IO UInt32 := do
  let h ← IO.FS.Handle.mk out .append
  for l in (← IO.FS.lines inp) do
    if l.isEmpty then continue
    let some (id, u) := parseCell l | return 3
    let t0 ← IO.monoNanosNow
    let (ok, st) := (gcB2 budget FUEL u.south u.box dom0s).run {}
    let t1 ← IO.monoNanosNow
    h.putStrLn s!"\{\"id\":\"{id}\",\"ok\":{ok},\"nodes\":{st.nodes},\"fb\":{st.fb},\"acRescue\":{st.acRescue},\"failNodes\":{st.failNodes},\"failRescue\":{st.failRescue},\"deadEnd\":{st.deadEnd},\"sec\":{(t1 - t0).toFloat / 1e9},\"deadBox\":[{",".intercalate ((st.deadBox.toList.take 3).map jBox)}]}"
    h.flush
  return 0

/-- `--try2 IN.jsonl OUT.jsonl`: `genAndChk2` (and `genAndChk`) on each cell, with times -/
def try2Main (inp out : String) : IO UInt32 := do
  let h ← IO.FS.Handle.mk out .append
  for l in (← IO.FS.lines inp) do
    if l.isEmpty then continue
    let some (id, u) := parseCell l | return 3
    let t0 ← IO.monoNanosNow
    let ok2 := genAndChk2 u
    let t1 ← IO.monoNanosNow
    h.putStrLn s!"\{\"id\":\"{id}\",\"ok2\":{ok2},\"sec2\":{(t1 - t0).toFloat / 1e9}}"
    h.flush
  return 0

def shardMain (args : List String) : IO UInt32 := do
  if args[0]! == "--trial2" then return ← trial2Main args[1]!.toNat! args[2]! args[3]!
  if args[0]! == "--try2" then return ← try2Main args[1]! args[2]!
  if args[0]! == "--trial" then return ← trialMain args[1]!.toNat! args[2]! args[3]!
  if args[0]! == "--topbox" then
    -- --topbox D CELLJSON : planner-aligned top tree of one cell
    let some (_, u) := parseCell args[2]! | return 2
    IO.println (topJ args[1]!.toNat! 0 u.south u.box dom0s); return 0
  if args[0]! == "--verify" then return ← verifyMain args[1]!
  if args[0]! == "--top" then
    let some (_, u) := parseUnit ((← IO.FS.readFile args[2]!).replace "\n" "") | return 2
    IO.println (topJ args[1]!.toNat! 0 u.south u.box dom0s); return 0
  let budget := args[0]!.toNat!
  let out := args[1]!
  let fn := args[2]!
  let maxS := ((args.dropWhile (· != "--maxshards")).drop 1).head?.map String.toNat! |>.getD 1000000
  let l := (← IO.FS.readFile fn).replace "\n" ""
  let some (uid, u) := parseUnit l | IO.println s!"bad unit {fn}"; return 2
  let h ← IO.FS.Handle.mk out .write
  let mut work : Array (String × UnitB) := #[(uid, u)]
  let mut i := 0
  let mut bad := 0
  while i < work.size && i < maxS do
    let (id, v) := work[i]!
    i := i + 1
    let t0 ← IO.monoNanosNow
    let (ok, st) := (gcB budget [] FUEL true v.south v.box dom0s).run {}
    let t1 ← IO.monoNanosNow
    if !ok then bad := bad + 1
    let mut kidIds : Array String := #[]
    for k in [0:st.kids.size] do
      let kid := s!"{id}.{k + 1}"
      kidIds := kidIds.push s!"\"{kid}\""
      work := work.push (kid, ⟨v.south, st.kids[k]!⟩)
    h.putStrLn s!"\{\"id\":\"{id}\",\"south\":{v.south},\"box\":{jBox v.box},\"kids\":[{",".intercalate kidIds.toList}],\"nodes\":{st.nodes},\"sec\":{(t1 - t0).toFloat / 1e9},\"ok\":{ok}}"
    h.flush
  IO.println s!"shards {i} (queued {work.size}) bad {bad}"
  return (if bad == 0 && i == work.size then 0 else 1)

end N5Native

def main (args : List String) : IO UInt32 := N5Native.shardMain args
