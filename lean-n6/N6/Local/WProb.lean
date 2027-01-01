/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The N=6 local collar problem of math's wleaf certificate (n6/local/wleaf/gen_local.py), rebuilt in
Lean as a realfp extended format-5 problem (RealFPGridX/W.lean). The constructors mirror wexpr.py
(add/sub/mul/neg drop 0 and 1). textW_fnv checks that Lean's problemTextW is the problem text the
certificate was found for (fnv1a64 46c49fbcddc8891d).
-/
import RealFPGridX.W
import RealFPGridX.Shards

namespace N6.LocalW

open Interval64 Interval64.KF RealFP.Grid

/-! ### wexpr.py front-end constructors -/

def isRat (a : IExpr) (q : Rat) : Bool := match a with | .rat r => r == q | _ => false

def eNeg (a : IExpr) : IExpr := if isRat a 0 then .rat 0 else .neg a
def eAdd (a b : IExpr) : IExpr := if isRat a 0 then b else if isRat b 0 then a else .add a b
def eSub (a b : IExpr) : IExpr := if isRat b 0 then a else if isRat a 0 then eNeg b else .sub a b
def eMul (a b : IExpr) : IExpr :=
  if isRat a 0 || isRat b 0 then .rat 0 else if isRat a 1 then b else if isRat b 1 then a else .mul a b

abbrev V3 := List IExpr
abbrev M3 := List (List IExpr)

def g3 (v : List IExpr) (i : Nat) : IExpr := v.getD i (.rat 0)
def adds (xs : List IExpr) : IExpr := xs.foldl eAdd (.rat 0)
def dotE (u v : V3) : IExpr := adds ((List.range 3).map fun i => eMul (g3 u i) (g3 v i))
def crossE (a b : V3) : V3 :=
  [eSub (eMul (g3 a 1) (g3 b 2)) (eMul (g3 a 2) (g3 b 1)),
   eSub (eMul (g3 a 2) (g3 b 0)) (eMul (g3 a 0) (g3 b 2)),
   eSub (eMul (g3 a 0) (g3 b 1)) (eMul (g3 a 1) (g3 b 0))]
def row (M : M3) (r : Nat) : V3 := M.getD r []
def mv (M : M3) (v : V3) : V3 := (List.range 3).map fun r => dotE (row M r) v
def mm (A B : M3) : M3 :=
  (List.range 3).map fun r => (List.range 3).map fun c => dotE (row A r) ((List.range 3).map fun k => g3 (row B k) c)
def RzM (s c : IExpr) : M3 := [[c, eNeg s, .rat 0], [s, c, .rat 0], [.rat 0, .rat 0, .rat 1]]
def RyM (s c : IExpr) : M3 := [[c, .rat 0, s], [.rat 0, .rat 1, .rat 0], [eNeg s, .rat 0, c]]
def rx (a : IExpr) (v : V3) : V3 :=
  [g3 v 0, eSub (eMul (.cos a) (g3 v 1)) (eMul (.sin a) (g3 v 2)),
   eAdd (eMul (.sin a) (g3 v 1)) (eMul (.cos a) (g3 v 2))]
def ry (b : IExpr) (v : V3) : V3 :=
  [eAdd (eMul (.cos b) (g3 v 0)) (eMul (.sin b) (g3 v 2)), g3 v 1,
   eAdd (eNeg (eMul (.sin b) (g3 v 0))) (eMul (.cos b) (g3 v 2))]
def rz (c : IExpr) (v : V3) : V3 :=
  [eSub (eMul (.cos c) (g3 v 0)) (eMul (.sin c) (g3 v 1)),
   eAdd (eMul (.sin c) (g3 v 0)) (eMul (.cos c) (g3 v 1)), g3 v 2]

/-! ### gen_local.py geometry -/

def TH : IExpr := .var 15
def TT : IExpr := .var 16
def PH : IExpr := .var 17
def hE : IExpr := .rat (1 / 2)
def s3 : IExpr := .sqrt (.rat 3)
def s3h : IExpr := eMul s3 hE
def cE : IExpr := .cos TH
def caE : IExpr := .div cE (eSub (.rat 1) cE)
def srE : IExpr := .sqrt (eMul (eSub (.rat 1) caE) (.rat (2 / 3)))
def crE : IExpr := .sqrt (eSub (.rat 1) (eMul srE srE))
def V0 : List V3 :=
  [[srE, .rat 0, crE], [eNeg (eMul hE srE), eMul s3h srE, crE],
   [eNeg (eMul hE srE), eNeg (eMul s3h srE), crE]]
def N0 : List V3 := (List.range 3).map fun a => crossE (V0.getD a []) (V0.getD ((a + 1) % 3) [])
def R0 : M3 := mm (RyM (.sin TT) (.cos TT)) (RzM (.sin PH) (.cos PH))
def nE : V3 := mv R0 (N0.getD 2 [])
def rhoE : IExpr := .sqrt (eAdd (eMul (g3 nE 0) (g3 nE 0)) (eMul (g3 nE 1) (g3 nE 1)))
def uE : V3 := [.div (g3 nE 1) rhoE, eNeg (.div (g3 nE 0) rhoE), .rat 0]
def C2 : M3 := (List.range 3).map fun i => (List.range 3).map fun j =>
  eSub (eMul (.rat 2) (eMul (g3 uE i) (g3 uE j))) (if i == j then .rat 1 else .rat 0)
def R120 : M3 := [[eNeg hE, eNeg s3h, .rat 0], [s3h, eNeg hE, .rat 0], [.rat 0, .rat 0, .rat 1]]
def R240 : M3 := mm R120 R120
def RD3 : List M3 := [R0, mm R120 R0, mm R240 R0, mm C2 R0, mm R120 (mm C2 R0), mm R240 (mm C2 R0)]

def body (k : Nat) (v : V3) : V3 :=
  if k = 0 then mv (RD3.getD 0 []) v
  else mv (RD3.getD k []) (rx (.var (3 * k - 3)) (ry (.var (3 * k - 2)) (rz (.var (3 * k - 1)) v)))

def gexpr (i p j a : Nat) : IExpr := eNeg (dotE (body j (N0.getD a [])) (body i (V0.getD p [])))

/-- The 90 vertex slots (i, p, j), ordered by (i, j, p). -/
def slots : List (Nat × Nat × Nat) :=
  (List.range 6).flatMap fun i => (List.range 6).flatMap fun j =>
    if i = j then [] else (List.range 3).map fun p => (i, p, j)

def STRICT : Rat := -(1 / 2 ^ 1074)
/-- wc = RD(2.5 deg) as a binary64 (3fa657184ae74486). -/
def wcQ : Rat := 3144105667568195 / 72057594037927936

def vinAtom (s : Nat × Nat × Nat) : XAtom :=
  .conj ((List.range 3).map fun a =>
    { e := gexpr s.1 s.2.1 s.2.2 a, upper := true, c := STRICT, ord := 2 })

def hAtom : XAtom :=
  .conj ((List.range 5).flatMap fun k =>
    [{ e := .var (3 * k + 2), upper := true, c := wcQ, ord := 1 },
     { e := .var (3 * k + 2), upper := false, c := -wcQ, ord := 1 }])

def PL : WProb :=
  { d := 18, ds := 15, sr := 1, xas := slots.map vinAtom ++ [hAtom], wleaf := true, xcut := true }

/-! ### The box (binary64 bounds of local25w.problem, as exact rationals) -/

def Wq : Rat := 786026416892049 / 18014398509481984
def C60q : Rat := 2358079250676147 / 2251799813685248
def bsL : List (Rat × Rat) :=
  ((List.range 5).flatMap fun _ => [(-Wq, Wq), (-Wq, Wq), (-C60q, C60q)]) ++
  [(3772935759651095 / 2251799813685248, 7545871519302191 / 4503599627370496),
   (578635620667003 / 562949953421312, 4629084965336025 / 4503599627370496),
   (8183066865430285 / 18014398509481984, 4091533432715143 / 9007199254740992)]

def envL : List Interval64 := (boxes bsL).map toIC

end N6.LocalW
