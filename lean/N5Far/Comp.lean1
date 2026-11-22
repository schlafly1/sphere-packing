/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Computational core of the far-search checker (no Mathlib)

Every definition the checker evaluates lives here, importing only Lean core, so the very same constants are
(a) reasoned about in the proof modules (which import this file) and (b) compiled (the 64-bit version
`N5F64.Comp` builds on it, and runs under `native_decide` in the N = 5 proof). Proofs are in `Iv`, `Trig`, `Cell`, `Ball`, `Tree`, `Main`.
-/
namespace N5Far

/-- the fixed-point scale `S = 2 ^ 80` -/
def S : Int := 1208925819614629174706176

/-- ceiling division `-((-a) / d)` by a positive integer -/
def cdiv (a d : Int) : Int := -((-a) / d)

/-- a fixed-point interval `[lo / S, hi / S]` -/
structure Iv where
  lo : Int
  hi : Int
deriving Repr, DecidableEq

namespace Iv
def add (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩
end Iv

namespace Iv
def neg (I : Iv) : Iv := ⟨-I.hi, -I.lo⟩
end Iv

namespace Iv
def sub (I J : Iv) : Iv := ⟨I.lo - J.hi, I.hi - J.lo⟩
end Iv

namespace Iv
def mul (I J : Iv) : Iv :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) / S,
   cdiv (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))) S⟩
end Iv

namespace Iv
/-- square (tight when the interval straddles 0) -/
def sq (I : Iv) : Iv :=
  if 0 ≤ I.lo then ⟨I.lo * I.lo / S, cdiv (I.hi * I.hi) S⟩
  else if I.hi ≤ 0 then ⟨I.hi * I.hi / S, cdiv (I.lo * I.lo) S⟩
  else ⟨0, cdiv (max (I.lo * I.lo) (I.hi * I.hi)) S⟩
end Iv

namespace Iv
/-- multiplication by an integer -/
def smul (n : Int) (I : Iv) : Iv := if 0 ≤ n then ⟨n * I.lo, n * I.hi⟩ else ⟨n * I.hi, n * I.lo⟩
end Iv

namespace Iv
/-- division by a positive integer (if `d ≤ 0`, the whole line is not representable; we return `I` unchanged
only when `d = 1`, and otherwise a guarded result that `mem_divInt` covers for `0 < d`) -/
def divInt (I : Iv) (d : Int) : Iv := ⟨I.lo / d, cdiv I.hi d⟩
end Iv

namespace Iv
/-- intersection (both arguments contain the point) -/
def meet (I J : Iv) : Iv := ⟨max I.lo J.lo, min I.hi J.hi⟩
end Iv

namespace Iv
/-- widen by `e` units of `1 / S` on each side -/
def widen (I : Iv) (e : Int) : Iv := ⟨I.lo - e, I.hi + e⟩
end Iv

namespace Iv
/-- the point `a / S` -/
def pt (a : Int) : Iv := ⟨a, a⟩
end Iv

namespace Iv
/-- the constant `1` -/
def one : Iv := ⟨S, S⟩
end Iv

namespace Iv
/-- an enclosure of the rational `p / q` (`q > 0`) -/
def ofRat (p q : Int) : Iv := ⟨p * S / q, cdiv (p * S) q⟩
end Iv

open Iv

def P2K : Int := 8388608

/-- one double-angle step on (sin, cos) enclosures -/
def dbl (p : Iv × Iv) : Iv × Iv :=
  (smul 2 (mul p.1 p.2), meet (sub one (smul 2 (sq p.1))) (sub (smul 2 (sq p.2)) one))

def iter : Nat → Iv × Iv → Iv × Iv
  | 0, p => p
  | n + 1, p => iter n (dbl p)

/-- the seed: Taylor enclosures at the reduced point `R a / 2²³` -/
def seed (a : Int) : Iv × Iv :=
  let Y : Iv := ⟨a / P2K, cdiv a P2K⟩
  (widen (sub Y (divInt (mul (sq Y) Y) 6)) 1, widen (sub one (divInt (sq Y) 2)) 1)

/-- enclosures of `sin (R a)`, `cos (R a)` (trivial `[-1, 1]` outside `|R a| ≤ 8`) -/
def sincosPt (a : Int) : Iv × Iv :=
  if -(8 * S) ≤ a ∧ a ≤ 8 * S then iter 23 (seed a) else (⟨-S, S⟩, ⟨-S, S⟩)

/-- enclosures of `sin x`, `cos x` for every `x` in `X` -/
def sincosIv (X : Iv) : Iv × Iv :=
  let m := (X.lo + X.hi) / 2
  let r := max (m - X.lo) (X.hi - m)
  let p := sincosPt m
  let H : Iv := ⟨-r, r⟩
  let CH : Iv := ⟨S - cdiv (r * r) (2 * S), S⟩
  (add (mul p.1 CH) (mul p.2 H), sub (mul p.2 CH) (mul p.1 H))

/-- an enclosure of π -/
def piIv : Iv := ⟨(ofRat 314159265358979323846 (10 ^ 20)).lo, (ofRat 314159265358979323847 (10 ^ 20)).hi⟩

def s3L : Int := 2093920942154385339393396

/-- `√3 / 2` -/
def h3I : Iv := divInt ⟨s3L, s3L + 1⟩ 2

def halfI : Iv := ofRat 1 2

/-- `2π/3` -/
def twoPi3 : Iv := divInt (smul 2 piIv) 3

structure V3I where
  x : Iv
  y : Iv
  z : Iv

def crossI (A B : V3I) : V3I :=
  ⟨sub (mul A.y B.z) (mul A.z B.y), sub (mul A.z B.x) (mul A.x B.z), sub (mul A.x B.y) (mul A.y B.x)⟩

def dotI (A B : V3I) : Iv := add (add (mul A.x B.x) (mul A.y B.y)) (mul A.z B.z)

/-- an integer witness direction -/
abbrev W := Int × Int × Int

def dotW (A : V3I) (w : W) : Iv := add (add (smul w.1 A.x) (smul w.2.1 A.y)) (smul w.2.2 A.z)

structure FrameI where
  south : Bool
  a : Iv
  b : Iv
  c : Iv
  d : Iv

/-- frame enclosures for a triangle with colatitude in `T` and azimuth in `Ψ` -/
def frameI (south : Bool) (T Ψ : Iv) : FrameI :=
  if south then ⟨true, (sincosIv (divInt T 2)).2, (sincosIv (divInt T 2)).1, (sincosIv Ψ).2, (sincosIv Ψ).1⟩
  else ⟨false, (sincosIv T).2, (sincosIv T).1, (sincosIv Ψ).2, (sincosIv Ψ).1⟩

def applyF (F : FrameI) (V : V3I) : V3I :=
  if F.south then
    -- Ms with C = a, S = b, cψ = c, sψ = d
    ⟨add (add (mul (sub (mul (smul 2 (sq F.a)) (sq F.c)) one) V.x)
              (mul (neg (mul (mul (smul 2 (sq F.a)) F.d) F.c)) V.y))
         (mul (mul (mul (smul 2 F.b) F.a) F.c) V.z),
     add (add (mul (mul (mul (smul 2 (sq F.a)) F.d) F.c) V.x)
              (mul (sub one (mul (smul 2 (sq F.a)) (sq F.d))) V.y))
         (mul (mul (mul (smul 2 F.b) F.a) F.d) V.z),
     add (add (mul (neg (mul (mul (smul 2 F.b) F.a) F.c)) V.x)
              (mul (mul (mul (smul 2 F.b) F.a) F.d) V.y))
         (mul (sub (smul 2 (sq F.a)) one) V.z)⟩
  else
    ⟨add (sub (mul (mul F.c F.a) V.x) (mul F.d V.y)) (mul (mul F.c F.b) V.z),
     add (add (mul (mul F.d F.a) V.x) (mul F.c V.y)) (mul (mul F.d F.b) V.z),
     add (mul (neg F.b) V.x) (mul F.a V.z)⟩

def pvI (A : Iv) : V3I := ⟨mul h3I (sincosIv A).2, mul h3I (sincosIv A).1, halfI⟩

/-- vertex `k` of a cell with frame `F` and spin enclosure `Φ` -/
def cellV (F : FrameI) (Φ : Iv) (k : Nat) : V3I := applyF F (pvI (sub Φ (smul k twoPi3)))

/-- the three inner normals of a cell -/
def cellN (F : FrameI) (Φ : Iv) : V3I × V3I × V3I :=
  let v0 := cellV F Φ 0
  let v1 := cellV F Φ 1
  let v2 := cellV F Φ 2
  (crossI v2 v1, crossI v0 v2, crossI v1 v0)

/-- the certified test: every normal has positive dot product with `w` -/
def posN (N : V3I × V3I × V3I) (w : W) : Bool :=
  decide (0 < (dotW N.1 w).lo) && decide (0 < (dotW N.2.1 w).lo) && decide (0 < (dotW N.2.2 w).lo)

def binIv (b : Nat × Nat) : Iv :=
  mul twoPi3 ⟨(b.2 : Int) * S / ((2 ^ b.1 : Nat) : Int), cdiv (((b.2 : Int) + 1) * S) ((2 ^ b.1 : Nat) : Int)⟩

/-- the initial spin domain: 16 bins at level 4 -/
def dom0 : List (Nat × Nat) := (List.range 16).map (fun i => (4, i))

/-- bin refinement -/
def refineB (b : Nat × Nat) : List (Nat × Nat) := [(b.1 + 1, 2 * b.2), (b.1 + 1, 2 * b.2 + 1)]

/-- dyadic midpoint and radius of an interval -/
def midr (I : Iv) : Int × Int := ((I.lo + I.hi) / 2, max ((I.lo + I.hi) / 2 - I.lo) (I.hi - (I.lo + I.hi) / 2))

/-- an upper bound of `|x|` on an interval -/
def iabs (I : Iv) : Int := max (if I.lo < 0 then -I.lo else I.lo) (if I.hi < 0 then -I.hi else I.hi)

/-- the `ψ` factor: `1` (standard frame) or `2 |cos (t₀/2)|` (south frame) -/
def kapI (s : Bool) (mt : Int) : Int := if s then 2 * iabs (sincosIv (divInt (pt mt) 2)).2 else S

/-- the radius `D` of the normals' ball over the cell `T × Ψ × Φ` -/
def ballDK (K : Int) (T Ψ Φ : Iv) : Int :=
  cdiv (127 * ((midr T).2 + cdiv (K * (midr Ψ).2) S)) 128 + cdiv (3 * (midr Φ).2) 4

def ballD (s : Bool) (T Ψ Φ : Iv) : Int := ballDK (kapI s (midr T).1) T Ψ Φ

def wn2 (w : W) : Int := w.1 * w.1 + w.2.1 * w.2.1 + w.2.2 * w.2.2

/-- `w · n > ‖w‖ D` for the centre enclosure `V` of a normal -/
def okV (V : V3I) (w : W) (D : Int) : Bool :=
  decide (0 < (dotW V w).lo) && decide (wn2 w * (D * D) < (dotW V w).lo * (dotW V w).lo)

/-- the cell test: all three normals of the cell `T × Ψ × Φ` (frame `s`) see `w` positively -/
def cellOKc (s : Bool) (T Ψ Φ : Iv) (w : W) : Bool :=
  let N := cellN (frameI s (pt (midr T).1) (pt (midr Ψ).1)) (pt (midr Φ).1)
  let D := ballD s T Ψ Φ
  okV N.1 w D && okV N.2.1 w D && okV N.2.2 w D

def getAt {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, n + 1 => getAt d l n

def setAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: l, 0, x => x :: l
  | a :: l, n + 1, x => a :: setAt l n x

abbrev Box := List Iv

def getB (box : Box) (j : Nat) : Iv := getAt ⟨0, 0⟩ box j

def setHi (box : Box) (d : Nat) (m : Int) : Box := setAt box d ⟨(getB box d).lo, m⟩

def setLo (box : Box) (d : Nat) (m : Int) : Box := setAt box d ⟨m, (getB box d).hi⟩

/-- the ball test for triangle `i ∈ 1..4`, spin bin `b`, in the node's box (south frame for `T₄` if `south`) -/
def cellOK (south : Bool) (box : Box) (i : Nat) (b : Nat × Nat) (w : W) : Bool :=
  cellOKc (south && i == 4) (getB box (2 * i - 2)) (getB box (2 * i - 1)) (binIv b) w

/-- normals of the gauge triangle `T₀` (pole, spin 0) -/
def T0N : V3I × V3I × V3I := cellN (frameI false (pt 0) (pt 0)) (pt 0)

/-! ### second-order moving witnesses (`q`) -/

/-- three integer vectors, one per cell variable `(t, ψ, φ)` -/
structure W3 where
  t : W
  p : W
  f : W
deriving Repr, DecidableEq

structure I3 where
  t : Int
  p : Int
  f : Int
deriving Repr, DecidableEq

/-- a moving witness `w(d) = w₀ + Σ_j d_j u_j` for a pair of cells `A`, `B`, with integer upper bounds of the
Euclidean norms of `w₀` and of the `u_j` -/
structure QW where
  w0 : W
  nw : Int
  uA : W3
  uB : W3
  nA : I3
  nB : I3
deriving Repr, DecidableEq

def QW.swap (q : QW) : QW := ⟨q.w0, q.nw, q.uB, q.uA, q.nB, q.nA⟩

/-- a witness: fixed (`a`, Lipschitz ball test) or moving (`q`, second-order test) -/
inductive Wit where
  | a (w : W)
  | q (Q : QW)
deriving Repr, DecidableEq

def nrmOK (w : W) (n : Int) : Bool := decide (0 ≤ n) && decide (wn2 w ≤ n * n)

/-- the half-widths `(t, ψ, φ)` of a cell around its midpoint -/
def qRad (T Ψ Φ : Iv) : I3 := ⟨(midr T).2, (midr Ψ).2, (midr Φ).2⟩

/-- an upper bound (scaled by `S`) of `(127/128) ρ`, the second-order remainder of `N5Far.q2_std`/`q2_south` -/
def rhoS (s : Bool) (sc : Iv × Iv) (K : Int) (r : I3) : Int :=
  if s then
    let SN := iabs sc.1
    let C1 := S + sc.2.hi
    cdiv (127 * (cdiv (37 * (r.t * r.t + r.f * r.f)) 64 + r.t * r.f + 2 * r.p * r.t + cdiv (K * r.p * r.f) S +
      cdiv (37 * SN * r.p * r.p) (64 * S) + cdiv (C1 * r.p * r.p) S + cdiv (2 * C1 * r.p * r.p * r.p) (3 * S * S)))
      (128 * S)
  else
    cdiv (127 * (cdiv (37 * (r.p * r.p + r.t * r.t + r.f * r.f)) 64 + r.p * r.t + r.p * r.f + r.t * r.f)) (128 * S)

/-- an upper bound (scaled by `S`) of `(127/128) ρ`, the second-order remainder of `N5Far.q2_std`/`q2_south` -/
def rhoI (s : Bool) (mt : Int) (r : I3) : Int := rhoS s (sincosIv (pt mt)) (kapI true mt) r

def addV (A B : V3I) : V3I := ⟨add A.x B.x, add A.y B.y, add A.z B.z⟩
def ezI : V3I := ⟨pt 0, pt 0, pt S⟩
/-- `Rz ψ e_y` -/
def qAt (Ψ : Iv) : V3I := ⟨neg (sincosIv Ψ).1, (sincosIv Ψ).2, pt 0⟩
/-- `Rz ψ Ry t e_z` (the cell centre) -/
def qCen (T Ψ : Iv) : V3I := ⟨mul (sincosIv T).1 (sincosIv Ψ).2, mul (sincosIv T).1 (sincosIv Ψ).1, (sincosIv T).2⟩

/-- the second-order test for one normal `N` (centre enclosure) of the own cell `A`, given the enclosures
`Lk = (At × N, Aψ × N, Aφ × N)` -/
def qNormL (Lk : V3I × V3I × V3I) (r rT : I3) (Q : QW) (rho D : Int) (N : V3I) : Bool :=
  let lin := cdiv (iabs (add (dotW N Q.uA.t) (dotW Lk.1 Q.w0)) * r.t) S +
    cdiv (iabs (add (dotW N Q.uA.p) (dotW Lk.2.1 Q.w0)) * r.p) S +
    cdiv (iabs (add (dotW N Q.uA.f) (dotW Lk.2.2 Q.w0)) * r.f) S +
    cdiv (iabs (dotW N Q.uB.t) * rT.t) S + cdiv (iabs (dotW N Q.uB.p) * rT.p) S +
    cdiv (iabs (dotW N Q.uB.f) * rT.f) S
  let U := Q.nA.t * r.t + Q.nA.p * r.p + Q.nA.f * r.f + Q.nB.t * rT.t + Q.nB.p * rT.p + Q.nB.f * rT.f
  decide (0 < (dotW N Q.w0).lo - lin - Q.nw * rho - cdiv (U * D) S)

def qNorm (At Ap Af : V3I) (r rT : I3) (Q : QW) (rho D : Int) (N : V3I) : Bool :=
  qNormL (crossI At N, crossI Ap N, crossI Af N) r rT Q rho D N

/-- the second-order cell test: the own cell `A = T × Ψ × Φ` (frame `s`); the other cell has half-widths `rT` -/
def qOK (s : Bool) (T Ψ Φ : Iv) (rT : I3) (Q : QW) : Bool :=
  let mt := (midr T).1
  let mp := (midr Ψ).1
  let N := cellN (frameI s (pt mt) (pt mp)) (pt (midr Φ).1)
  let C := qCen (pt mt) (pt mp)
  let At := qAt (pt mp)
  let Ap := if s then addV ezI C else ezI
  let r := qRad T Ψ Φ
  let rho := rhoI s mt r
  let D := ballD s T Ψ Φ
  nrmOK Q.w0 Q.nw && nrmOK Q.uA.t Q.nA.t && nrmOK Q.uA.p Q.nA.p && nrmOK Q.uA.f Q.nA.f &&
    nrmOK Q.uB.t Q.nB.t && nrmOK Q.uB.p Q.nB.p && nrmOK Q.uB.f Q.nB.f &&
    qNorm At Ap C r rT Q rho D N.1 && qNorm At Ap C r rT Q rho D N.2.1 && qNorm At Ap C r rT Q rho D N.2.2

/-- the frame data of one cell (shared by all spin bins of a triangle in a node) -/
structure FD where
  st : Iv × Iv
  F : FrameI
  C : V3I
  At : V3I
  Ap : V3I
  K : Int

def fdata (s : Bool) (mt mp : Int) : FD :=
  let st := sincosIv (pt mt)
  let sp := sincosIv (pt mp)
  let sh := if s then sincosIv (divInt (pt mt) 2) else st
  let C : V3I := ⟨mul st.1 sp.2, mul st.1 sp.1, st.2⟩
  ⟨st, if s then ⟨true, sh.2, sh.1, sp.2, sp.1⟩ else ⟨false, st.2, st.1, sp.2, sp.1⟩, C, ⟨neg sp.1, sp.2, pt 0⟩,
    if s then addV ezI C else ezI, if s then 2 * iabs sh.2 else S⟩

/-- the three unrotated vertex enclosures of a spin `Φ` (box independent) -/
def pvB (Φ : Iv) : V3I × V3I × V3I :=
  (pvI (sub Φ (smul ((0 : Nat) : Int) twoPi3)), pvI (sub Φ (smul ((1 : Nat) : Int) twoPi3)),
    pvI (sub Φ (smul ((2 : Nat) : Int) twoPi3)))

/-- everything the witness tests need from one cell (computed once per cell and node) -/
structure CD where
  N : V3I × V3I × V3I
  L : Thunk ((V3I × V3I × V3I) × (V3I × V3I × V3I) × (V3I × V3I × V3I))
  r : I3
  rho : Int
  D : Int

def cdataF (s : Bool) (fd : FD) (pv : V3I × V3I × V3I) (T Ψ Φ : Iv) : CD :=
  let v0 := applyF fd.F pv.1
  let v1 := applyF fd.F pv.2.1
  let v2 := applyF fd.F pv.2.2
  let N : V3I × V3I × V3I := (crossI v2 v1, crossI v0 v2, crossI v1 v0)
  let r := qRad T Ψ Φ
  ⟨N, Thunk.mk fun _ => ((crossI fd.At N.1, crossI fd.Ap N.1, crossI fd.C N.1),
      (crossI fd.At N.2.1, crossI fd.Ap N.2.1, crossI fd.C N.2.1),
      (crossI fd.At N.2.2, crossI fd.Ap N.2.2, crossI fd.C N.2.2)),
    r, rhoS s fd.st fd.K r, ballDK fd.K T Ψ Φ⟩

/-- the cell data, sharing the trigonometric evaluations (equal to the separate definitions: `N5Far.cdata_eq`) -/
def cdata (s : Bool) (T Ψ Φ : Iv) : CD :=
  cdataF s (fdata s (midr T).1 (midr Ψ).1) (pvB (pt (midr Φ).1)) T Ψ Φ

def qOKd (d : CD) (rT : I3) (Q : QW) : Bool :=
  nrmOK Q.w0 Q.nw && nrmOK Q.uA.t Q.nA.t && nrmOK Q.uA.p Q.nA.p && nrmOK Q.uA.f Q.nA.f &&
    nrmOK Q.uB.t Q.nB.t && nrmOK Q.uB.p Q.nB.p && nrmOK Q.uB.f Q.nB.f &&
    qNormL d.L.get.1 d.r rT Q d.rho d.D d.N.1 && qNormL d.L.get.2.1 d.r rT Q d.rho d.D d.N.2.1 &&
    qNormL d.L.get.2.2 d.r rT Q d.rho d.D d.N.2.2

def cellOKd (d : CD) (w : W) : Bool := okV d.N.1 w d.D && okV d.N.2.1 w d.D && okV d.N.2.2 w d.D

abbrev Dom := List (List (Nat × Nat))

def getD' (dom : Dom) (i : Nat) : List (Nat × Nat) := getAt [] dom i

inductive Step where
  /-- remove bin `(L, idx)` of triangle `i`: it overlaps `T₀` (witness `w`) -/
  | u (i L idx : Nat) (w : Wit)
  /-- remove bin `(L, idx)` of triangle `i`: it overlaps every live bin of triangle `j` (one witness per bin, in
  domain order) -/
  | b (i L idx j : Nat) (ws : List Wit)
  /-- split every live bin of triangle `i` in two -/
  | r (i : Nat)

def cellR (box : Box) (i : Nat) (b : Nat × Nat) : I3 := qRad (getB box (2 * i - 2)) (getB box (2 * i - 1)) (binIv b)

def cellQ (south : Bool) (box : Box) (i : Nat) (b : Nat × Nat) (rT : I3) (Q : QW) : Bool :=
  qOK (south && i == 4) (getB box (2 * i - 2)) (getB box (2 * i - 1)) (binIv b) rT Q

def cdataOf (south : Bool) (box : Box) (i : Nat) (b : Nat × Nat) : CD :=
  cdata (south && i == 4) (getB box (2 * i - 2)) (getB box (2 * i - 1)) (binIv b)

/-- lookup in a list of lazily evaluated values, with a fallback -/
def findT {α β : Type} [BEq α] (l : List (α × Thunk β)) (a : α) (d : Unit → β) : β :=
  match l.find? (fun e => e.1 == a) with
  | some e => e.2.get
  | none => d ()

def fdataOf (south : Bool) (box : Box) (i : Nat) : FD :=
  fdata (south && i == 4) (midr (getB box (2 * i - 2))).1 (midr (getB box (2 * i - 1))).1

def pvOf (b : Nat × Nat) : V3I × V3I × V3I := pvB (pt (midr (binIv b)).1)

/-- a global lazy cache of `pvOf` for the bins of levels `< 16` (a binary tree of thunks, keyed for safety) -/
inductive PT where
  | leaf
  | node (k : Nat × Nat) (v : Thunk (V3I × V3I × V3I)) (l r : PT)

def mkPT (L idx : Nat) : Nat → PT
  | 0 => .leaf
  | d + 1 => .node (L, idx) (Thunk.mk fun _ => pvOf (L, idx)) (mkPT (L + 1) (2 * idx) d) (mkPT (L + 1) (2 * idx + 1) d)

def ptFind (b : Nat × Nat) : PT → Option (Thunk (V3I × V3I × V3I))
  | .leaf => none
  | .node k v l r =>
    if b.1 ≤ k.1 then (if k == b then some v else none)
    else if (b.2 >>> (b.1 - k.1 - 1)) % 2 == 0 then ptFind b l else ptFind b r

def pvRoot : PT := mkPT 0 0 16

/-- `pvOf` through the cache (equal to `pvOf`: `N5Far.pvOfC_eq`) -/
def pvOfC (b : Nat × Nat) : V3I × V3I × V3I :=
  match ptFind b pvRoot with
  | some t => t.get
  | none => pvOf b

/-- per-node tables (lazily evaluated): frames by triangle, cell data by cell -/
structure Tab where
  F : List (Nat × Thunk FD)
  C : List ((Nat × (Nat × Nat)) × Thunk CD)

def lookF (south : Bool) (box : Box) (F : List (Nat × Thunk FD)) (i : Nat) : FD :=
  findT F i fun _ => fdataOf south box i

def cdataT (south : Bool) (box : Box) (F : List (Nat × Thunk FD)) (i : Nat) (b : Nat × Nat) : CD :=
  cdataF (south && i == 4) (lookF south box F i) (pvOfC b) (getB box (2 * i - 2)) (getB box (2 * i - 1)) (binIv b)

def look (south : Bool) (box : Box) (tab : Tab) (i : Nat) (b : Nat × Nat) : CD :=
  findT tab.C (i, b) fun _ => cdataT south box tab.F i b

def t0D : CD := cdata false (pt 0) (pt 0) (pt 0)

/-- the pair test for cells `(i, bi)` and `(j, bj)` -/
def pairOK (south : Bool) (box : Box) (tab : Tab) (i : Nat) (bi : Nat × Nat) (j : Nat) (bj : Nat × Nat) :
    Wit → Bool
  | .a w => cellOKd (look south box tab i bi) w && cellOKd (look south box tab j bj) w
  | .q Q => qOKd (look south box tab i bi) (look south box tab j bj).r Q &&
      qOKd (look south box tab j bj) (look south box tab i bi).r Q.swap

/-- the pair test for `T₀` (cell `A`) and `(i, bi)` (cell `B`) -/
def t0OK (south : Bool) (box : Box) (tab : Tab) (i : Nat) (bi : Nat × Nat) : Wit → Bool
  | .a w => posN T0N w && cellOKd (look south box tab i bi) w
  | .q Q => qOKd t0D (look south box tab i bi).r Q && qOKd (look south box tab i bi) t0D.r Q.swap

def allPairs (south : Bool) (box : Box) (tab : Tab) (i : Nat) (bi : Nat × Nat) (j : Nat) :
    List (Nat × Nat) → List Wit → Bool
  | [], [] => true
  | b :: bs, w :: ws => pairOK south box tab i bi j b w && allPairs south box tab i bi j bs ws
  | _, _ => false

def runStep (south : Bool) (box : Box) (tab : Tab) (dom : Dom) : Step → Option Dom
  | .u i L idx w =>
      if (decide (1 ≤ i) && decide (i ≤ 4) && t0OK south box tab i (L, idx) w) = true then
        some (setAt dom (i - 1) ((getD' dom (i - 1)).erase (L, idx)))
      else none
  | .b i L idx j ws =>
      if (decide (1 ≤ i) && decide (i ≤ 4) && decide (1 ≤ j) && decide (j ≤ 4) && !(i == j) &&
          allPairs south box tab i (L, idx) j (getD' dom (j - 1)) ws) = true then
        some (setAt dom (i - 1) ((getD' dom (i - 1)).erase (L, idx)))
      else none
  | .r i =>
      if (decide (1 ≤ i) && decide (i ≤ 4)) = true then
        some (setAt dom (i - 1) ((getD' dom (i - 1)).flatMap refineB))
      else none

def runStepsT (south : Bool) (box : Box) (tab : Tab) : Dom → List Step → Option Dom
  | d, [] => some d
  | d, s :: ss =>
    match runStep south box tab d s with
    | some d' => runStepsT south box tab d' ss
    | none => none

def insKey {α : Type} [BEq α] (k : α) (acc : List α) : List α :=
  if acc.contains k then acc else k :: acc

/-- the cells the steps may look at (a superset; only a cache hint) -/
def stepKeys : Dom → List Step → List (Nat × (Nat × Nat)) → List (Nat × (Nat × Nat))
  | _, [], acc => acc
  | dom, .u i L idx _ :: ss, acc => stepKeys dom ss (insKey (i, (L, idx)) acc)
  | dom, .b i L idx j _ :: ss, acc =>
    stepKeys dom ss ((getD' dom (j - 1)).foldl (fun a b => insKey (j, b) a) (insKey (i, (L, idx)) acc))
  | dom, .r i :: ss, acc => stepKeys (setAt dom (i - 1) ((getD' dom (i - 1)).flatMap refineB)) ss acc

def mkF (south : Bool) (box : Box) (ks : List (Nat × (Nat × Nat))) : List (Nat × Thunk FD) :=
  (ks.foldl (fun a k => insKey k.1 a) []).map fun i => (i, Thunk.mk fun _ => fdataOf south box i)

def mkC (south : Bool) (box : Box) (F : List (Nat × Thunk FD)) (ks : List (Nat × (Nat × Nat))) :
    List ((Nat × (Nat × Nat)) × Thunk CD) :=
  ks.map fun k => (k, Thunk.mk fun _ => cdataT south box F k.1 k.2)

def mkTab (south : Bool) (box : Box) (dom : Dom) (steps : List Step) : Tab :=
  let ks := stepKeys dom steps []
  let F := mkF south box ks
  ⟨F, mkC south box F ks⟩

def runSteps (south : Bool) (box : Box) (dom : Dom) (steps : List Step) : Option Dom :=
  runStepsT south box (mkTab south box dom steps) dom steps

inductive Tree where
  | collar
  | kill (r a b : Nat)
  | ac (steps : List Step) (t : Tree)
  | empty (i : Nat)
  | split (d : Nat) (m : Int) (l r : Tree)
  | fresh (south : Bool) (t : Tree)

/-- the four initial spin domains -/
def dom0s : Dom := [dom0, dom0, dom0, dom0]

/-- the checker, parametrized by the two box-level tests (collar and spin-free kills) -/
def chkWith (inCollar : Box → Bool) (killOK : Box → Nat → Nat → Nat → Bool) :
    Bool → Box → Dom → Tree → Bool
  | _, box, _, .collar => inCollar box
  | _, box, _, .kill r a b => killOK box r a b
  | s, box, dom, .ac steps t =>
    match runSteps s box dom steps with
    | some d => chkWith inCollar killOK s box d t
    | none => false
  | _, _, dom, .empty i => decide (1 ≤ i) && decide (i ≤ 4) && (getD' dom (i - 1)).isEmpty
  | s, box, dom, .split d _m l r =>
    decide (d < 8) && chkWith inCollar killOK s (setHi box d _m) dom l &&
      chkWith inCollar killOK s (setLo box d _m) dom r
  | _, box, _, .fresh s t => chkWith inCollar killOK s box dom0s t

/-- refinement of `sin` on `X` from the loose enclosures `p` (of `sin`, `cos` on `X`) and the endpoint enclosures
`a`, `b`: monotone where `cos` has a sign, else concave/convex where `sin` has a sign -/
def refS (p a b : Iv × Iv) : Iv :=
  if 0 ≤ p.2.lo then ⟨a.1.lo, b.1.hi⟩
  else if p.2.hi ≤ 0 then ⟨b.1.lo, a.1.hi⟩
  else if 0 ≤ p.1.lo then ⟨min a.1.lo b.1.lo, S⟩
  else if p.1.hi ≤ 0 then ⟨-S, max a.1.hi b.1.hi⟩
  else ⟨-S, S⟩

/-- the same for `cos` -/
def refC (p a b : Iv × Iv) : Iv :=
  if 0 ≤ p.1.lo then ⟨b.2.lo, a.2.hi⟩
  else if p.1.hi ≤ 0 then ⟨a.2.lo, b.2.hi⟩
  else if 0 ≤ p.2.lo then ⟨min a.2.lo b.2.lo, S⟩
  else if p.2.hi ≤ 0 then ⟨-S, max a.2.hi b.2.hi⟩
  else ⟨-S, S⟩

/-- tighter enclosures of `sin`, `cos` on wide intervals (`N5Far.mem_sincosM`) -/
def sincosM (X : Iv) : Iv × Iv :=
  let p := sincosIv X
  let a := sincosPt X.lo
  let b := sincosPt X.hi
  (meet p.1 (refS p a b), meet p.2 (refC p a b))

def cenI (T Ψ : Iv) : V3I :=
  let st := sincosM T
  let sp := sincosM Ψ
  ⟨mul st.1 sp.2, mul st.1 sp.1, st.2⟩

def centreI (box : Box) (n : Nat) : V3I :=
  if n = 0 then ⟨pt 0, pt 0, one⟩ else cenI (getB box (2 * n - 2)) (getB box (2 * n - 1))

def colJ (box : Box) (j : Nat) (q : Int) : Bool :=
  decide ((q - 6) * piIv.hi ≤ 180 * (getB box j).lo) && decide (180 * (getB box j).hi ≤ (q + 6) * piIv.lo)

/-- the box lies in the 6° collar around `cSym` (coordinates `0..6`) -/
def inCollar (box : Box) : Bool :=
  colJ box 0 90 && colJ box 1 30 && colJ box 2 90 && colJ box 3 150 && colJ box 4 90 && colJ box 5 270 &&
    colJ box 6 180

/-- the spin-free kills: `1` order, `2` pairdist (`cos > 1/7`), `3` pin (`cos > cos t₁`), `4` far1 (`cos < cos t₄`) -/
def killOK (box : Box) (r a b : Nat) : Bool :=
  match r with
  | 1 => decide ((getB box 2).hi < (getB box 0).lo) || decide ((getB box 4).hi < (getB box 0).lo) ||
         decide ((getB box 6).hi < (getB box 2).lo) || decide ((getB box 6).hi < (getB box 4).lo) ||
         decide ((getB box 5).hi < (getB box 3).lo)
  | 2 => decide (a < b) && decide (b ≤ 4) && decide (S < 7 * (dotI (centreI box a) (centreI box b)).lo)
  | 3 => decide (a < b) && decide (b ≤ 4) &&
         decide ((sincosM (getB box 0)).2.hi < (dotI (centreI box a) (centreI box b)).lo)
  | 4 => decide (2 ≤ b) && decide (b ≤ 4) &&
         decide ((dotI (centreI box 1) (centreI box b)).hi < (sincosM (getB box 6)).2.lo)
  | _ => false

def L2r : Int := 1725679659589481649029406

def Lr : Int := 862839829794738677031055

def rootBox : Box :=
  [⟨L2r, piIv.hi / 2 + 1⟩, ⟨0, piIv.hi / 3 + 1⟩, ⟨L2r, piIv.hi - Lr⟩, ⟨0, 2 * piIv.hi⟩,
   ⟨L2r, piIv.hi - Lr⟩, ⟨0, 2 * piIv.hi⟩, ⟨L2r, piIv.hi⟩, ⟨0, 2 * piIv.hi⟩]

/-- **The checker.** `chk T = true` means: starting from `rootBox` in the standard frame with full spin domains,
every leaf of `T` is either inside the collar, killed by a spin-free test, or has an empty spin domain after the
recorded eliminations. -/
def chk (T : Tree) : Bool := chkWith inCollar killOK false rootBox dom0s T

end N5Far
