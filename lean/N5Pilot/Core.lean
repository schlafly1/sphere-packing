/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Kernel-only checker for one sparse Putinar certificate (N=5 triangles, step 3), version 2.
* A Q(sqrt3) number is an integer pair (a, b) meaning (a + b*sqrt 3)/DELTA (DELTA fixed per slab).
* A monomial y^e (12 variables, each exponent ≤ 6) is its code  sum_i e_i 8^i : monomial product = Nat addition.
* A polynomial is a list of (code, a, b).
* Coefficients are accumulated in a 7-ary trie over the 12 base-8 digits of the code.
All recursion is written with explicit recursors (cheap kernel iota reduction, no brecOn); the
definitions are `noncomputable` only because the code generator does not support recursors. No floats,
no native code: the checks are closed by `decide +kernel`.
-/
namespace N5Pilot

abbrev Poly := List (Nat × Int × Int)

/-- zigzag decoding -/
def zz (n : Nat) : Int := if n % 2 = 0 then Int.ofNat (n / 2) else -Int.ofNat ((n + 1) / 2)

/-- decode `len` zigzag integers packed in base 2^32, least significant first -/
def row (len : Nat) : Nat → List Int :=
  Nat.rec (motive := fun _ => Nat → List Int) (fun _ => [])
    (fun _ ih p => zz (p % 4294967296) :: ih (p / 4294967296)) len

inductive Tr where
  | nil
  | bad
  | lf (a b : Int)
  | nd (c0 c1 c2 c3 c4 c5 c6 : Tr)

def leafUpd (t : Tr) (a b : Int) : Tr :=
  Tr.casesOn (motive := fun _ => Tr) t (.lf a b) .bad (fun x y => .lf (x + a) (y + b))
    (fun _ _ _ _ _ _ _ => .bad)

def setChild (d : Nat) (f : Tr → Tr) (c0 c1 c2 c3 c4 c5 c6 : Tr) : Tr :=
  if d = 0 then .nd (f c0) c1 c2 c3 c4 c5 c6 else
  if d = 1 then .nd c0 (f c1) c2 c3 c4 c5 c6 else
  if d = 2 then .nd c0 c1 (f c2) c3 c4 c5 c6 else
  if d = 3 then .nd c0 c1 c2 (f c3) c4 c5 c6 else
  if d = 4 then .nd c0 c1 c2 c3 (f c4) c5 c6 else
  if d = 5 then .nd c0 c1 c2 c3 c4 (f c5) c6 else
  if d = 6 then .nd c0 c1 c2 c3 c4 c5 (f c6) else .bad

/-- add (a,b) at monomial `code` (depth n trie) -/
def updN (n : Nat) : Tr → Nat → Int → Int → Tr :=
  Nat.rec (motive := fun _ => Tr → Nat → Int → Int → Tr)
    (fun t code a b => if code = 0 then leafUpd t a b else .bad)
    (fun _ ih t code a b =>
      Tr.casesOn (motive := fun _ => Tr) t
        (setChild (code % 8) (fun c => ih c (code / 8) a b) .nil .nil .nil .nil .nil .nil .nil)
        .bad (fun _ _ => .bad)
        (fun c0 c1 c2 c3 c4 c5 c6 => setChild (code % 8) (fun c => ih c (code / 8) a b) c0 c1 c2 c3 c4 c5 c6))
    n

def upd (t : Tr) (code : Nat) (a b : Int) : Tr := updN 12 t code a b

noncomputable def allZero (t : Tr) : Bool :=
  Tr.rec (motive := fun _ => Bool) true false (fun a b => a == 0 && b == 0)
    (fun _ _ _ _ _ _ _ r0 r1 r2 r3 r4 r5 r6 => r0 && r1 && r2 && r3 && r4 && r5 && r6) t

noncomputable def dot (l : List Int) : List Int → Int :=
  List.rec (motive := fun _ => List Int → Int) (fun _ => 0)
    (fun a _ ih m => List.casesOn (motive := fun _ => Int) m 0 (fun b bs => a * b + ih bs)) l

/-- t + c * y^m * p -/
noncomputable def addP (m : Nat) (c : Int) (p : Poly) : Tr → Tr :=
  List.rec (motive := fun _ => Tr → Tr) (fun t => t)
    (fun x _ ih t => ih (upd t (m + x.1) (c * x.2.1) (c * x.2.2))) p

structure Block where
  p : Poly
  basis : List Nat
  L : List (List Int)

/-- off-diagonal Gram entries G_ij = <L_i, L_j> (j earlier) contribute 2 G_ij y^(b_i+b_j) p -/
noncomputable def prevLoop (p : Poly) (bi : Nat) (Li : List Int) (prev : List (Nat × List Int)) : Tr → Tr :=
  List.rec (motive := fun _ => Tr → Tr) (fun t => t)
    (fun x _ ih t => ih (addP (bi + x.1) (2 * dot Li x.2) p t)) prev

/-- p * b^T (L L^T) b, rows processed in order with the list of earlier rows -/
noncomputable def addRows (p : Poly) (rows : List (Nat × List Int)) : List (Nat × List Int) → Tr → Tr :=
  List.rec (motive := fun _ => List (Nat × List Int) → Tr → Tr) (fun _ t => t)
    (fun x _ ih prev t => ih (x :: prev) (prevLoop p x.1 x.2 prev (addP (x.1 + x.1) (dot x.2 x.2) p t))) rows

noncomputable def zip2 (bs : List Nat) (Ls : List (List Int)) : List (Nat × List Int) :=
  List.rec (motive := fun _ => List (List Int) → List (Nat × List Int)) (fun _ => [])
    (fun b _ ih Ls => List.casesOn (motive := fun _ => List (Nat × List Int)) Ls [] (fun L Lr => (b, L) :: ih Lr)) bs Ls

noncomputable def lenN {α : Type} (l : List α) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => ih + 1) l

noncomputable def addBlock (B : Block) (t : Tr) : Tr := addRows B.p (zip2 B.basis B.L) [] t

noncomputable def addBlocks (bl : List Block) : Tr → Tr :=
  List.rec (motive := fun _ => Tr → Tr) (fun t => t) (fun B _ ih t => ih (addBlock B t)) bl

/-- a + b sqrt3 ≥ 0 (exact) -/
def nonneg3 (a b : Int) : Bool :=
  if 0 ≤ a then (if 0 ≤ b then true else decide (3 * b * b ≤ a * a))
  else (if 0 ≤ b then decide (a * a ≤ 3 * b * b) else false)

def abs3 (x : Int × Int) : Int × Int := if nonneg3 x.1 x.2 then x else (-x.1, -x.2)

noncomputable def getN (l : List Nat) (i : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun x _ ih i => Nat.casesOn (motive := fun _ => Nat) i x (fun j => ih j)) l i

/-- E-part of sigma_0 in sparse row form: row i = (diag d_i, [(j, e_ij)] with j > i);
form = sum_i d_i y^(2 b_i) + sum 2 e_ij y^(b_i+b_j).  Off-diagonal loads are accumulated in `ld`
(a list aligned with the rows, row i receiving |e_ij| from the right, carried forward for j). -/
noncomputable def addOff (bs : List Nat) (bi : Nat) (offs : List (Nat × Int × Int)) : Tr → Tr :=
  List.rec (motive := fun _ => Tr → Tr) (fun t => t)
    (fun x _ ih t => ih (upd t (bi + getN bs x.1) (2 * x.2.1) (2 * x.2.2))) offs

structure ERow where
  i : Nat
  d : Int × Int
  offs : List (Nat × Int × Int)

noncomputable def addE (bs : List Nat) (rows : List ERow) : Tr → Tr :=
  List.rec (motive := fun _ => Tr → Tr) (fun t => t)
    (fun r _ ih t => ih (addOff bs (getN bs r.i) r.offs (upd t (getN bs r.i + getN bs r.i) r.d.1 r.d.2))) rows

def add3 (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)

/-- sum of |e| over a list of entries -/
noncomputable def sumAbs (offs : List (Nat × Int × Int)) : Int × Int :=
  List.rec (motive := fun _ => Int × Int) (0, 0) (fun x _ ih => add3 (abs3 (x.2.1, x.2.2)) ih) offs

/-- row-load table: `inc` = list of (row index, |e|) contributions from entries (i,j) seen at row i as column j.
Diagonal dominance is checked with the full list of entries, each entry counted in its row and its column. -/
noncomputable def colLoad (rows : List ERow) (j : Nat) : Int × Int :=
  List.rec (motive := fun _ => Int × Int) (0, 0)
    (fun r _ ih => add3 (sumAbs (r.offs.filter (fun x => x.1 == j))) ih) rows

noncomputable def addPoly (p : Poly) (sgn : Int) : Tr → Tr :=
  List.rec (motive := fun _ => Tr → Tr) (fun t => t)
    (fun x _ ih t => ih (upd t x.1 (sgn * x.2.1) (sgn * x.2.2))) p

/-- rows must be exactly 0, 1, ..., n-1 in order; entries (i, j) with i < j < n; each diagonal dominates
the sum of |e| over its row and column entries (exact Q(sqrt3) sign test). -/
noncomputable def ddOK (n : Nat) (rows : List ERow) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun k => k == n)
    (fun r _ ih k =>
      (r.i == k) && (r.offs.all (fun x => decide (r.i < x.1) && decide (x.1 < n))) &&
      (let l := add3 (sumAbs r.offs) (colLoad rows r.i); nonneg3 (r.d.1 - l.1) (r.d.2 - l.2)) && ih (k + 1)) rows) 0

/-- one clique: blocks + E-form + extra polynomial vanish identically, and the E rows are diagonally dominant -/
noncomputable def checkClique (blocks : List Block) (bs : List Nat) (erows : List ERow) (extra : Poly) : Bool :=
  allZero (addPoly extra 1 (addE bs erows (addBlocks blocks Tr.nil))) && ddOK (lenN bs) erows

/-! ### Generic multiplier polynomials and cheap side checks (degree / carry-freeness) -/

/-- d * (1 - y_i^2) -/
def pBoxG (d i : Nat) : Poly := [(0, (d : Int), 0), (2 * 8 ^ i, -(d : Int), 0)]
/-- s * d * y_k - An  (slab s*y_k >= An/d) -/
def pSlabG (d k : Nat) (s An : Int) : Poly := [(0, -An, 0), (8 ^ k, s * (d : Int), 0)]
/-- the constant d -/
def pOneG (d : Nat) : Poly := [(0, (d : Int), 0)]

def negP (p : Poly) : Poly := p.map (fun x => (x.1, -x.2.1, -x.2.2))

/-- c * p (used for the slab copies of the common contact polynomials) -/
def scaleP (c : Int) (p : Poly) : Poly := p.map (fun x => (x.1, c * x.2.1, c * x.2.2))

/-- digit sum of the first n base-8 digits (= total degree of the monomial) -/
def ds : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, c => c % 8 + ds n (c / 8)

def maxds (l : List Nat) : Nat := l.foldr (fun b m => max (ds 12 b) m) 0

/-- carry-freeness of all products formed for a block: deg(b_i) + deg(b_j) + deg(e) ≤ 7 -/
def blockDeg (B : Block) : Bool :=
  decide (2 * maxds B.basis ≤ 7) && B.p.all (fun x => decide (ds 12 x.1 + 2 * maxds B.basis ≤ 7))

def degOK (blocks : List Block) (bs : List Nat) : Bool :=
  blocks.all blockDeg && decide (2 * maxds bs ≤ 7)

/-- one link of a chain: blocks + E-form + inH - outH vanish identically, E diagonally dominant -/
noncomputable def checkPart (blocks : List Block) (bs : List Nat) (erows : List ERow) (inH outH : Poly) : Bool :=
  checkClique blocks bs erows (inH ++ negP outH)

end N5Pilot
