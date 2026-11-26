/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Packed integer lists: `k` signed integers stored in one natural number, `W` bits each, offset `2^(W-1)`.
  (Large list literals are slow to elaborate; a few big numerals are not.)
-/
module

public import Mathlib.Data.Int.Basic

@[expose] public section

namespace SphereTriangles
namespace N19Opt
namespace Kz

/-- Unpack `k` signed `W`-bit integers from `n` (least significant first). -/
def unpackZ (W : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | k + 1, n => (((n % 2 ^ W : ℕ) : ℤ) - 2 ^ (W - 1)) :: unpackZ W k (n / 2 ^ W)

end Kz
end N19Opt
end SphereTriangles
