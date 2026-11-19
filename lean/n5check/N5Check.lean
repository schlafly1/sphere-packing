import N5Far.Comp
/-!
# `n5check`: stream an rfar certificate unit through the Lean checker

Usage: `xz -dc UNIT.cert.xz | n5check [--emit FILE EVERY] [--maxfix D]`

Reads one rfar unit certificate (text) on stdin and prints one JSON line. The certificate is turned into
`N5Far.Tree` pieces on the fly and every piece is decided by the Lean definitions from `N5Far.Comp`:

* `C` → `chkWith … (.collar)`, `K r` → `chkWith … (.kill r a b)` (some pair `a, b`, any rule `r`),
  `A … X i` → `chkWith … (.ac steps (.empty i))`, an internal `A … E S d m` → `runSteps` then `.split`.
* Boxes are the rfar boxes in fixed point (`2^-80`); a coordinate equal to an rfar root bound is replaced by
  the rigorous Lean `rootBox` bound (re-rooting); collar faces are snapped to the exact Lean face.
* Witnesses: `a x y z` is used as is (×2^60) with the ball test; a second-order witness `q w0 u0..u5` becomes
  `Wit.q` (×2^60, re-centred at the current cell centres, with integer norm bounds) and is checked by `qOK`.
* Repairs (all still decided by the same Lean functions): if the steps of an internal node fail they are
  pushed down into both children (`.ac s (.split d m l r)` ≡ `.split d m (.ac s l) (.ac s r)`); if a leaf fails
  its box is bisected (up to `--maxfix` levels) and each half is re-checked with re-evaluated witnesses;
  a failing kill is retried with every rule/pair, then bisected.
* `P id` (a delegated subtree) is a `.fresh s` leaf whose subtree is the child unit; the child's box is
  reported in `deleg` so the assembly step can match it bit for bit with the child's header.
-/
open N5Far N5Far.Iv

namespace Chk

/-! ## exact hex doubles -/

structure Dbl where
  m : Int
  e : Int
deriving Inhabited

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none

def parseHex (s : String) : Option Dbl := Id.run do
  let mut cs := s.toList
  let mut neg := false
  if cs.head? == some '-' then neg := true; cs := cs.tail
  if cs.take 2 != ['0', 'x'] then return none
  cs := cs.drop 2
  let mut m : Nat := 0
  let mut frac : Nat := 0
  let mut afterDot := false
  let mut rest := cs
  for c in cs do
    rest := rest.tail
    if c == '.' then afterDot := true
    else if c == 'p' then break
    else match hexVal c with
      | some v => m := 16 * m + v; if afterDot then frac := frac + 1
      | none => return none
  let mut eneg := false
  if rest.head? == some '-' then eneg := true; rest := rest.tail
  else if rest.head? == some '+' then rest := rest.tail
  let mut ex : Nat := 0
  for c in rest do
    if '0' ≤ c ∧ c ≤ '9' then ex := 10 * ex + (c.toNat - '0'.toNat) else return none
  let e : Int := (if eneg then -(ex : Int) else ex) - 4 * frac
  return some ⟨if neg then -(m : Int) else m, e⟩

/-- `⌊x · 2^k⌋` -/
def fixFloor (d : Dbl) (k : Int) : Int :=
  let s := d.e + k
  if 0 ≤ s then d.m * (2 ^ s.toNat : Nat) else d.m / ((2 ^ (-s).toNat : Nat) : Int)

def dblEq (a b : Dbl) : Bool :=
  let mn := min a.e b.e
  a.m * (2 ^ (a.e - mn).toNat : Nat) == b.m * (2 ^ (b.e - mn).toNat : Nat)

def hx! (s : String) : Dbl := (parseHex s).getD ⟨0, 0⟩

/-! ## re-rooting and fixed-point boxes -/

/-- the rfar root box (`roots_top.txt`, both halves before the `t₄` split) -/
def cppLo : Array Dbl := #[hx! "0x1.6d6d4823d9f25p+0", hx! "0x0p+0", hx! "0x1.6d6d4823d9f25p+0", hx! "0x0p+0",
  hx! "0x1.6d6d4823d9f25p+0", hx! "0x0p+0", hx! "0x1.6d6d4823d9f25p+0", hx! "0x0p+0"]
def cppHi : Array Dbl := #[hx! "0x1.921fb54442d20p+0", hx! "0x1.0c152382d736ap+0", hx! "0x1.36c4633b4c553p+1",
  hx! "0x1.921fb54442d20p+2", hx! "0x1.36c4633b4c553p+1", hx! "0x1.921fb54442d20p+2", hx! "0x1.921fb54442d20p+1",
  hx! "0x1.921fb54442d20p+2"]
def cSymDeg : Array Int := #[90, 30, 90, 150, 90, 270, 180]

/-- fixed-point value of an rfar split point / box bound in coordinate `j` -/
def conv (j : Nat) (v : Dbl) : Int :=
  if dblEq v cppLo[j]! then (getB rootBox j).lo
  else if dblEq v cppHi[j]! then (getB rootBox j).hi
  else
    let V := fixFloor v 80
    if j < 7 then
      let q := cSymDeg[j]!
      let fLo := (q - 6) * piIv.lo / 180
      let fHi := (q + 6) * piIv.lo / 180
      let tol : Int := 2 ^ 50
      if V - fLo < tol ∧ fLo - V < tol then cdiv ((q - 6) * piIv.hi) 180
      else if V - fHi < tol ∧ fHi - V < tol then (q + 6) * piIv.lo / 180
      else V
    else V

/-! ## witnesses and steps as read from the certificate -/

/-- a witness as read from the certificate -/
inductive CWit where
  | plain (w : W)
  /-- second order: `w0`, the six `u` columns `(tA ψA φA tB ψB φB)`, and the reference `(t, ψ)` centres -/
  | q (w0 : W) (u : Array W) (rA rB : Int × Int)
deriving Inhabited

inductive PStep where
  | u (i L idx : Nat) (w : CWit)
  | b (i L idx j : Nat) (ws : List CWit)
  | r (i : Nat)
deriving Inhabited

def centre (box : Box) (i : Nat) : Int × Int :=
  if i = 0 then (0, 0) else ((midr (getB box (2 * i - 2))).1, (midr (getB box (2 * i - 1))).1)

def wAdd (a b : W) : W := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def wScale (d : Int) (u : W) : W := (d * u.1 / S, d * u.2.1 / S, d * u.2.2 / S)

/-- `⌈√n⌉` -/
def isqrtC (n : Int) : Int := Id.run do
  if n ≤ 0 then return 0
  let nn := n.toNat
  -- Newton from above
  let mut x : Nat := 2 ^ ((Nat.log2 nn) / 2 + 1)
  repeat
    let y := (x + nn / x) / 2
    if y ≥ x then break
    x := y
  -- now x = ⌊√n⌋ (or close); fix up
  while x * x > nn do x := x - 1
  while (x + 1) * (x + 1) ≤ nn do x := x + 1
  return (if x * x == nn then x else x + 1)

def mkQW (w0 : W) (u : Array W) : QW :=
  let n (w : W) : Int := isqrtC (wn2 w)
  ⟨w0, n w0, ⟨u[0]!, u[1]!, u[2]!⟩, ⟨u[3]!, u[4]!, u[5]!⟩, ⟨n u[0]!, n u[1]!, n u[2]!⟩, ⟨n u[3]!, n u[4]!, n u[5]!⟩⟩

/-- re-centre a witness for cells `iA` (`0` = `T₀`) and `iB` of `box` -/
def inst (box : Box) (iA iB : Nat) : CWit → Wit
  | .plain w => .a w
  | .q w0 u rA rB =>
    let cA := centre box iA
    let cB := centre box iB
    let w := if iA = 0 then w0 else wAdd (wAdd w0 (wScale (cA.1 - rA.1) u[0]!)) (wScale (cA.2 - rA.2) u[1]!)
    .q (mkQW (wAdd (wAdd w (wScale (cB.1 - rB.1) u[3]!)) (wScale (cB.2 - rB.2) u[4]!)) u)

def instStep (box : Box) : PStep → Step
  | .u i L idx w => .u i L idx (inst box 0 i w)
  | .b i L idx j ws => .b i L idx j (ws.map (inst box i j))
  | .r i => .r i

/-! ## parsing -/

def fx60 (s : String) : Int := fixFloor (hx! s) 60

def w3 (a b c : String) : W := (fx60 a, fx60 b, fx60 c)

/-- parse one witness at the head of `ts`; `iA`, `iB` give the reference centres in `box` -/
def parseWit (box : Box) (iA iB : Nat) : List String → Option (CWit × List String)
  | "a" :: x :: y :: z :: rest => some (.plain (w3 x y z), rest)
  | "q" :: rest =>
    let v := rest.take 21
    if v.length < 21 then none else
    let g (k : Nat) : W := w3 v[3 * k]! v[3 * k + 1]! v[3 * k + 2]!
    some (.q (g 0) #[g 1, g 2, g 3, g 4, g 5, g 6] (centre box iA) (centre box iB), rest.drop 21)
  | x :: y :: z :: rest => some (.plain (w3 x y z), rest)
  | _ => none

partial def parseWits (box : Box) (iA iB : Nat) (ts : List String) (acc : Array CWit) : Option (List CWit) :=
  if ts.isEmpty then some acc.toList else
  match parseWit box iA iB ts with
  | some (w, rest) => parseWits box iA iB rest (acc.push w)
  | none => none

/-! ## the streaming checker -/

structure St where
  nodes : Nat := 0
  pieces : Nat := 0
  pushdowns : Nat := 0
  fixLeaves : Nat := 0
  killRetries : Nat := 0
  maxFix : Nat := 0
  kbudget : Nat := 0
  fails : Array String := #[]
  deleg : Array String := #[]
  emitted : Nat := 0

structure Cfg where
  maxfix : Nat := 10
  killfix : Nat := 24
  dbg : Bool := false
  emitEvery : Nat := 0
  emitH : Option IO.FS.Handle := none
  uid : String := ""

abbrev M := ReaderT Cfg (StateT St IO)

def toks (l : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur : List Char := []
  for c in l.toList do
    if c == ' ' || c == '\n' || c == '\r' || c == '\t' then
      if !cur.isEmpty then out := out.push (String.mk cur.reverse); cur := []
    else cur := c :: cur
  if !cur.isEmpty then out := out.push (String.mk cur.reverse)
  return out.toList

def readToks (h : IO.FS.Stream) : M (List String) := do
  let l ← h.getLine
  if l.isEmpty then throw (IO.userError "truncated certificate")
  return toks l

/-! Lean syntax for spot checks -/
def showInt (n : Int) : String := if n < 0 then s!"({n})" else s!"{n}"
def showW (w : W) : String := s!"({showInt w.1}, {showInt w.2.1}, {showInt w.2.2})"
def showBox (b : Box) : String := "[" ++ ", ".intercalate (b.map fun I => s!"⟨{showInt I.lo}, {showInt I.hi}⟩") ++ "]"
def showDom (d : Dom) : String :=
  "[" ++ ", ".intercalate (d.map fun l => "[" ++ ", ".intercalate (l.map fun p => s!"({p.1}, {p.2})") ++ "]") ++ "]"
def showW3 (u : W3) : String := s!"⟨{showW u.t}, {showW u.p}, {showW u.f}⟩"
def showI3 (u : I3) : String := s!"⟨{showInt u.t}, {showInt u.p}, {showInt u.f}⟩"
def showWit : Wit → String
  | .a w => s!"(.a {showW w})"
  | .q Q => s!"(.q ⟨{showW Q.w0}, {showInt Q.nw}, {showW3 Q.uA}, {showW3 Q.uB}, {showI3 Q.nA}, {showI3 Q.nB}⟩)"
def showStep : Step → String
  | .u i L idx w => s!".u {i} {L} {idx} {showWit w}"
  | .b i L idx j ws => s!".b {i} {L} {idx} {j} [" ++ ", ".intercalate (ws.map showWit) ++ "]"
  | .r i => s!".r {i}"
partial def showTree : Tree → String
  | .collar => ".collar"
  | .kill r a b => s!"(.kill {r} {a} {b})"
  | .ac st t => "(.ac [" ++ ", ".intercalate (st.map showStep) ++ "] " ++ showTree t ++ ")"
  | .empty i => s!"(.empty {i})"
  | .split d m l r => s!"(.split {d} {showInt m} {showTree l} {showTree r})"
  | .fresh s t => s!"(.fresh {s} {showTree t})"

/-- decide one leaf piece with `chkWith` (optionally emitting it as a kernel spot check) -/
def piece (s : Bool) (box : Box) (dom : Dom) (t : Tree) : M Bool := do
  let ok := chkWith inCollar killOK s box dom t
  let c ← read
  modify fun st => { st with pieces := st.pieces + 1 }
  if ok && c.emitEvery > 0 then
    let st ← get
    if st.pieces % c.emitEvery == 0 then
      if let some h := c.emitH then
        h.putStrLn s!"-- {c.uid} piece {st.pieces}\ntheorem spot_{st.emitted} : chkWith inCollar killOK {s}\n  {showBox box}\n  {showDom dom}\n  {showTree t} = true := by decide +kernel\n"
        modify fun st => { st with emitted := st.emitted + 1 }
  return ok

def widest (box : Box) : Nat := Id.run do
  let mut best := 0
  let mut bw : Int := -1
  for j in [0:8] do
    let I := getB box j
    if I.hi - I.lo > bw then bw := I.hi - I.lo; best := j
  return best

def killCombos (r : Nat) : List (Nat × Nat × Nat) :=
  let pairs := (List.range 5).flatMap fun a => ((List.range 5).filter (a < ·)).map fun b => (a, b)
  let all := [(1, 0, 0)] ++ pairs.map (fun p => (2, p.1, p.2)) ++ pairs.map (fun p => (3, p.1, p.2)) ++
    [(4, 1, 2), (4, 1, 3), (4, 1, 4)]
  all.filter (·.1 == r) ++ all.filter (·.1 != r)

/-- driver heuristic only: how far the kill test `(r, a, b)` is from passing (larger is better) -/
def killMargin (box : Box) (r a b : Nat) : Int :=
  match r with
  | 2 => 7 * (dotI (centreI box a) (centreI box b)).lo - S
  | 3 => (dotI (centreI box a) (centreI box b)).lo - (sincosM (getB box 0)).2.hi
  | 4 => (sincosM (getB box 6)).2.lo - (dotI (centreI box 1) (centreI box b)).hi
  | _ => -(8 * S)

/-- the coordinates the kill test `(r, a, b)` depends on -/
def killDims (r a b : Nat) : List Nat :=
  let cd := fun (n : Nat) => if n = 0 then [] else [2 * n - 2, 2 * n - 1]
  let base := cd a ++ cd b
  if r == 3 then 0 :: base.filter (· != 0) else if r == 4 then 6 :: base.filter (· != 6) else base

/-- choose the split for a failing kill: the most promising test, and the coordinate whose bisection helps it
most (falls back to the widest coordinate) -/
def killSplit (box : Box) : Nat := Id.run do
  let combos := (killCombos 2).filter (·.1 != 1)
  let mut best := (0, 0, 0)
  let mut bm : Int := -(16 * S)
  for (r, a, b) in combos do
    let m := killMargin box r a b
    if m > bm then bm := m; best := (r, a, b)
  let (r, a, b) := best
  let mut bj := widest box
  let mut bv : Int := -(32 * S)
  for j in killDims r a b do
    let I := getB box j
    if I.hi - I.lo > 0 then
      let m := (midr I).1
      let v := min (killMargin (setHi box j m) r a b) (killMargin (setLo box j m) r a b)
      if v > bv then bv := v; bj := j
  return bj

partial def killFix (s : Bool) (box : Box) (dom : Dom) (r depth : Nat) : M Bool := do
  for (r', a, b) in killCombos r do
    if killOK box r' a b then
      if r' != r then modify fun st => { st with killRetries := st.killRetries + 1 }
      return (← piece s box dom (.kill r' a b))
  if depth = 0 then return false
  let j := killSplit box
  let m := (midr (getB box j)).1
  modify fun st => { st with fixLeaves := st.fixLeaves + 1 }
  let c ← read
  modify fun st => { st with maxFix := max st.maxFix (c.killfix - depth + 1) }
  if (← get).kbudget = 0 then return false
  modify fun st => { st with kbudget := st.kbudget - 1 }
  if !(← killFix s (setHi box j m) dom r (depth - 1)) then return false
  killFix s (setLo box j m) dom r (depth - 1)

/-- driver only: the index of the first failing step (or `steps.length`), and the domain before it -/
def firstFail (s : Bool) (box : Box) (dom : Dom) (steps : List Step) : Nat × Dom := Id.run do
  let tab := mkTab s box dom steps
  let mut d := dom
  let mut k := 0
  for st in steps do
    match runStep s box tab d st with
    | some d' => d := d'; k := k + 1
    | none => return (k, d)
  return (k, d)

def stepKind : PStep → String
  | .u _ _ _ (.plain _) => "u.a"
  | .u _ _ _ _ => "u.q"
  | .b _ _ _ _ ws => s!"b.{ws.length}q{(ws.filter fun w => match w with | .plain _ => false | _ => true).length}"
  | .r _ => "r"

/-- driver heuristic: split the widest coordinate of the triangles in the first failing step -/
def acSplit (s : Bool) (box : Box) (dom : Dom) (steps : List PStep) : Nat := Id.run do
  let (k, _) := firstFail s box dom (steps.map (instStep box))
  let tris : List Nat := match steps.getD k (.r 0) with
    | .u i _ _ _ => [i]
    | .b i _ _ j _ => [i, j]
    | .r _ => []
  let dims := tris.flatMap fun i => if 1 ≤ i ∧ i ≤ 4 then [2 * i - 2, 2 * i - 1] else []
  if dims.isEmpty then return widest box
  let mut best := dims.head!
  let mut bw : Int := -1
  for j in dims do
    let I := getB box j
    -- psi widths count half (they move the normals by sin t ≤ 1 but are typically much wider)
    let w := if j % 2 == 1 then (I.hi - I.lo) / 2 else I.hi - I.lo
    if w > bw then bw := w; best := j
  return best

partial def acFix (s : Bool) (box : Box) (dom : Dom) (steps : List PStep) (i depth : Nat) : M Bool := do
  let st := steps.map (instStep box)
  if chkWith inCollar killOK s box dom (.ac st (.empty i)) then
    return (← piece s box dom (.ac st (.empty i)))
  if depth = 0 then return false
  let j := acSplit s box dom steps
  let m := (midr (getB box j)).1
  modify fun st => { st with fixLeaves := st.fixLeaves + 1 }
  let c ← read
  modify fun st => { st with maxFix := max st.maxFix (c.maxfix - depth + 1) }
  if !(← acFix s (setHi box j m) dom steps i (depth - 1)) then return false
  acFix s (setLo box j m) dom steps i (depth - 1)

def fail (msg : String) : M Bool := do
  modify fun st => { st with fails := if st.fails.size < 20 then st.fails.push msg else st.fails }
  return false

/-- check one certificate node. `cbox`: the rfar box as hex strings (for delegation matching);
`pending`: steps pushed down from failing ancestors -/
partial def node (h : IO.FS.Stream) (s : Bool) (box : Box) (cbox : Array String) (dom : Dom)
    (pending : List PStep) : M Bool := do
  modify fun st => { st with nodes := st.nodes + 1 }
  let t ← readToks h
  let cfg ← read
  match t with
  | ["C"] =>
    if ← piece s box dom .collar then return true else fail s!"collar {showBox box}"
  | ["K", r] =>
    modify fun st => { st with kbudget := 4096 }
    if ← killFix s box dom r.toNat! cfg.killfix then return true else fail s!"kill {r} {showBox box}"
  | ["P", id] =>
    modify fun st => { st with deleg := st.deleg.push (id ++ " " ++ " ".intercalate cbox.toList) }
    return true
  | ["S", d, m] => split h s box cbox dom pending d.toNat! m
  | ["A"] =>
    let mut own : Array PStep := #[]
    let mut fin : Option Nat := none
    repeat
      let r ← readToks h
      match r with
      | "u" :: i :: L :: idx :: ws =>
        match parseWit box 0 i.toNat! ws with
        | some (w, _) => own := own.push (.u i.toNat! L.toNat! idx.toNat! w)
        | none => throw (IO.userError "bad u")
      | "b" :: i :: L :: idx :: j :: ws =>
        match parseWits box i.toNat! j.toNat! ws #[] with
        | some w => own := own.push (.b i.toNat! L.toNat! idx.toNat! j.toNat! w)
        | none => throw (IO.userError "bad b")
      | ["R", i] => own := own.push (.r i.toNat!)
      | ["X", i] => fin := some i.toNat!; break
      | ["E"] => break
      | _ => throw (IO.userError s!"bad record {r}")
    let all := pending ++ own.toList
    match fin with
    | some i =>
      if ← acFix s box dom all i cfg.maxfix then return true else fail s!"ac X{i} {showBox box}"
    | none =>
      let nxt ← readToks h
      match nxt with
      | ["U"] => fail "open leaf U"
      | ["S", d, m] =>
        let ist := all.map (instStep box)
        match runSteps s box dom ist with
        | some d' => split h s box cbox d' [] d.toNat! m
        | none =>
          modify fun st => { st with pushdowns := st.pushdowns + 1 }
          let (k, _) := firstFail s box dom ist
          if cfg.dbg then IO.eprintln s!"pushdown at {k}/{all.length}: {stepKind (all.getD k (.r 0))}"
          if k = 0 then split h s box cbox dom all d.toNat! m
          else
            -- run the passing prefix here (decided by `runSteps`), push only the suffix
            match runSteps s box dom (ist.take k) with
            | some d' => split h s box cbox d' (all.drop k) d.toNat! m
            | none => split h s box cbox dom all d.toNat! m
      | _ => throw (IO.userError s!"bad after E {nxt}")
  | _ => throw (IO.userError s!"bad node {t}")
where
  split (h : IO.FS.Stream) (s : Bool) (box : Box) (cbox : Array String) (dom : Dom) (pending : List PStep)
      (d : Nat) (mStr : String) : M Bool := do
    if d ≥ 8 then return (← fail "split d")
    let m := conv d (hx! mStr)
    let l ← node h s (setHi box d m) (cbox.set! (d + 8) mStr) dom pending
    let r ← node h s (setLo box d m) (cbox.set! d mStr) dom pending
    return l && r

def run (args : List String) : IO UInt32 := do
  let mut cfg : Cfg := {}
  let mut a := args
  let mut emitPath : Option String := none
  while !a.isEmpty do
    match a with
    | "--emit" :: p :: n :: rest => emitPath := some p; cfg := { cfg with emitEvery := n.toNat! }; a := rest
    | "--maxfix" :: n :: rest => cfg := { cfg with maxfix := n.toNat! }; a := rest
    | "--dbg" :: rest => cfg := { cfg with dbg := true }; a := rest
    | "--killfix" :: n :: rest => cfg := { cfg with killfix := n.toNat! }; a := rest
    | _ :: rest => a := rest
    | [] => pure ()
  if let some p := emitPath then
    let hh ← IO.FS.Handle.mk p .append
    cfg := { cfg with emitH := some hh }
  let h ← IO.getStdin
  let hdr : List String := toks (← h.getLine)
  if hdr.length < 19 || hdr[0]! != "ROOT" then
    IO.println "{\"ok\":false,\"error\":\"bad header\"}"; return 2
  let uid := hdr[1]!
  cfg := { cfg with uid := uid }
  let vals := (hdr.drop 2).take 16
  -- header is lo0 hi0 lo1 hi1 ...; cbox is lo0..lo7 hi0..hi7
  let cbox : Array String := ((List.range 8).map (fun j => vals[2 * j]!) ++ (List.range 8).map (fun j => vals[2 * j + 1]!)).toArray
  let box : Box := (List.range 8).map fun j => ⟨conv j (hx! cbox[j]!), conv j (hx! cbox[j + 8]!)⟩
  let south := hdr[18]! == "south=1"
  let t0 ← IO.monoMsNow
  let (ok, st) ← try
      (node h south box cbox dom0s []).run cfg |>.run {}
    catch e => pure (false, { fails := #[toString e] })
  let t1 ← IO.monoMsNow
  let q (s : String) := "\"" ++ (s.replace "\\" "\\\\").replace "\"" "'" ++ "\""
  IO.println ("{\"uid\":" ++ q uid ++ s!",\"ok\":{ok},\"south\":{south},\"nodes\":{st.nodes},\"pieces\":{st.pieces}," ++
    s!"\"pushdowns\":{st.pushdowns},\"fix_leaves\":{st.fixLeaves},\"kill_retries\":{st.killRetries},\"max_fix\":{st.maxFix}," ++
    s!"\"sec\":{(t1 - t0).toFloat / 1000.0},\"box\":" ++ q (" ".intercalate cbox.toList) ++
    ",\"deleg\":[" ++ ",".intercalate (st.deleg.toList.map q) ++ "],\"fails\":[" ++ ",".intercalate (st.fails.toList.map q) ++ "]}")
  return (if ok then 0 else 1)

end Chk

def main (args : List String) : IO UInt32 := Chk.run args
