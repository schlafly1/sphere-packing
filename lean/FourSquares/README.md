# `FourSquares`: the Lean reduction for the certified four-squares bound

This library proves, in Lean 4 with Mathlib, that the facts supplied by the four-squares
certificate imply

    R_opt(4) < R_T,   R_T = 4834344090189339 / 2^52 = 0x1.12ccf7237be1bp+0 ≈ 1.0734400235777517,

and, given the interval fact `R_T ≤ R₀ + 1/100` with `R₀ = arctan √(1 + √5)`, that every
packing of four congruent regular spherical squares has circumradius `< R₀ + 1/100`.
The write-up is
[`../../manuscripts/four-squares-certified/four_squares_certified.pdf`](../../manuscripts/four-squares-certified/four_squares_certified.pdf).

**This is not a `native_decide` proof, and Lean does not check the certificates.**  There is no
`sorry`, no `admit`, no `axiom`, and no `native_decide` in these files.  Everything that the
computation supplies is an explicit field of the structure `FourSquares.CertificateFacts`, or
the explicit hypothesis `hRT` of `circumradius_lt_R0_add`.

| file | contents |
|---|---|
| `Tree.lean` | Boxes in ℝ⁹, certificate trees (`CTree`, leaves `cap`, `minpair`, `overlap`, `pairref`, `survivor`), `CTree.cover` (leaves cover the root for any split points), `PassCertified` and `PassCertified.excluded` (multi-pass soundness) |
| `Packing.lean` | `IsPacking4`, `interior_mono` and `IsPacking4.shrink` (shrinking about the centers keeps a packing), `circumradius` |
| `Gauge.lean` | `R0`, `RT`, `rT`, `sT`, `tT`; the gauge frames and squares (same variable order and frames as `programs/squares_cert/n4_kills.py`, followed by `R_z(π/4)`); `Admissible`; the true domain `trueDomain` |
| `Main.lean` | `CertificateFacts`; `no_packing_at_RT`, `no_packing_of_tan_le`, `circumradius_lt_RT`, `circumradius_lt_R0_add` |
| `Axioms.lean` | `#print axioms` for the main declarations |

## What each field of `CertificateFacts` stands for

| field | status | discharged by |
|---|---|---|
| `gauge` | paper lemma | rotation, reflection, relabeling, closest pair; inscribed cap; Tammes' theorem for four points |
| `root`, `root_contains` | computer, outside Lean | `n4_const.py` enclosures; `n4_chain_check.py` (merged pass-0 roots equal the fresh root box) |
| `certified` | computer, outside Lean | the 5040 `N4CERT01` files, replayed by `n4_replay.py` / `n4_replay_stream.py`; rests on the paper motion lemma and on IEEE 754 and `mpmath.iv` soundness |
| `hRT : RT ≤ R0 + 1/100` | computer, outside Lean | `n4_const.py` (margin ≈ 3.55e-16) |

The lower bound `R₀ ≤ R_opt(4)` (the exact `D₂` packing) is checked in `ℚ(√2, √τ)` by
`programs/squares/n4_upper_exact.py` and is not formalized here.  Exact maximality is open.

## Building

```
cd lean
lake exe cache get
lake build FourSquares
```

`FourSquares` is a light default target; it imports `SphereTriangles.SquaresN3` and
`SphereTriangles.PoseCell`.  Building `FourSquares.Axioms` prints the axioms of the main
theorems, which should be `propext`, `Classical.choice`, and `Quot.sound` only.
