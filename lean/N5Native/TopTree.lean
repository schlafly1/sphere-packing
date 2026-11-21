/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.GenAndChk
/-!
# Top trees: a fixed split scheme over a unit whose leaves are independent (fresh) units

`topOK t box` checks that the leaves of `t` are exactly (`boxEq`) the boxes obtained from `box` by the listed
splits. Leaves are proved separately (each by `genAndChk`/`shardOK` + `native_decide`); `topT_acc` composes them.
This lets shards be chosen *without* a dry run of the search (e.g. a midpoint grid, refined where a cell is slow).
-/
namespace N5Native
open N5F64

inductive TopT where
  | leaf (u : UnitB)
  | split (d : Nat) (m : Int64) (l r : TopT)

def TopT.leaves : TopT → List UnitB
  | .leaf u => [u]
  | .split _ _ l r => l.leaves ++ r.leaves

def topOK : TopT → Box → Bool
  | .leaf u, box => boxEq u.box box
  | .split d m l r, box => decide (d < 8) && topOK l (setHi box d m) && topOK r (setLo box d m)

end N5Native
