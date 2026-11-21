# Theorem (N = 4 congruent spherical squares): near-optimality to 0.01 rad

> **Status in this repository.** $N=4$ near-optimality is a numerical
> interval branch-and-bound: the interval search finished, `programs/squares/n4_verify_chain.py`
> reports `CHAIN OK`, and the three passes are the files in `results/squares/`.
> There is no per-leaf machine-checked certificate, and exact optimality
> $R_{\mathrm{opt}}=R^*$ remains open. The Lean file `SquaresN3.lean` is for
> $N=3$ only. This note is a development source for `manuscripts/squares.md`.
>
> The local-collar radius originally quoted below as $\rho_w=9.733\times 10^{-3}$
> is outdated. The shipped result `results/squares/n4_local_iv.json` records
> `rho_w = 0.016169038107441098`. The manuscript quotes the JSON value.

Let R_opt(4) be the largest circumradius R such that 4 congruent regular spherical squares of circumradius R
(edges on great circles) can be placed on the unit sphere S² with pairwise disjoint interiors. Let

  R* = arctan √(1+√5),  so cos² R* = √5 − 2  (R* ≈ 1.0634400235777521 rad ≈ 60.9306251163°).

**Theorem.** R* ≤ R_opt(4) < RT, where RT = fl(R*) + 0.01 = 1.0734400235777521 rad ≈ 61.5035829114°.
Here fl(R*) = `np.arctan(np.sqrt(1+np.sqrt(5)))` in IEEE double, and RT is that exact binary number. So
R* ≤ R_opt(4) < R* + 0.01 + 1e-15 rad. In other words, the explicit D2 packing is optimal to within 0.01 rad (0.573°).

* **Lower bound R* ≤ R_opt.** The explicit packing is checked in exact arithmetic (`programs/squares/n4_upper_exact.py`):
  - vertices in Q(√2, √τ), τ = (√5−1)/2, with cos R* = τ√τ;
  - each square is regular with circumradius exactly R*;
  - each of the 6 pairs has an exact separating great circle, with every vertex sign either exactly 0 or decided by a
    200-bit interval enclosure.
  The contacts are edge-to-edge, with 24 active vertex-on-plane contacts.
* **Upper bound R_opt < RT.** An interval-arithmetic branch and bound (`programs/squares/n4_bb_iv.py`, `programs/squares/n4_bb_iv_surv.py`) shows that
  no packing of 4 squares with circumradius RT exists. Monotonicity then rules out every R ≥ RT: shrinking a square
  about its center keeps it inside the original, so a packing at R ≥ RT would give one at RT.
  Compactness: the set of packings is closed, so R_opt is attained. Hence R_opt < RT is strict.
* **Exact optimality R_opt = R*** is **not** proved here. Proven so far:
  - the interval-certified local collar U (`programs/squares/n4_local_iv.py`, ρ_ω = 9.733e-3 rad) contains no packing with R > R*.
  Still open:
  - R* < R < RT with the pose outside U.
  See docs/squares/N4_PROOF.md for the history.

## Method (upper bound)
**Variables** (9-D box): v = (θ1, ψ0, ψ1, θ2, φ2, ψ2, θ3, φ3, ψ3).
- Square 0 is centerd at the north pole with spin ψ0.
- Square 1 is centerd at colatitude θ1 on the meridian φ = 0, with frame Ry(θ1)Rz(ψ1).
- Squares 2 and 3 have frames Rz(φ)Ry(θ)Rz(ψ).

**Symmetry and WLOG reductions** (paper arguments, not machine-checked):
1. Relabel so that (0,1) is a closest pair of centers: d01 = min d_ij.
2. Rotate so that c0 is the north pole and c1 lies on φ = 0. This uses all of SO(3), so ψ0 stays free.
3. Mirror y → −y. It fixes c0 and c1 and maps squares to squares, with spins negated mod 90°. So φ2 ∈ [0, π].
4. Spins are taken mod 90° (4-fold symmetry of a square), so ψ ∈ [0, π/2].
5. Inscribed caps: tan r = tan RT / √2, and disjoint interiors imply d_ij ≥ 2r. So every θ ≥ 2r.
6. Tammes N=4: min d_ij ≤ arccos(−1/3). So θ1 ≤ arccos(−1/3).

Domain: [2r, Tammes] × [0,π/2]² × ([2r,π] × [0,π] × [0,π/2]) × ([2r,π] × [0,2π] × [0,π/2]). Every endpoint is
widened by 1e-12. `programs/squares/n4_verify_chain.py` checks at 200 bits that this contains the true domain.

**Kills** (each is proved in mpmath interval arithmetic, prec 60, by `programs/squares/n4_bb_iv.py`):
- *cap*: some center distance is < 2r throughout the box.
- *minpair*: some d_ij is < θ1,lo throughout the box, contradicting the choice of (0,1) as closest pair.
- *overlap*: a witness point p is interior to both squares with margin > the box motion budget, on every one of the
  8 edge normals.
- *pairref*: pair-local bisection in which every leaf is cap or overlap.

How the interval checks work:
- Center-distance tests use cosines (arccos x < X ⇔ x > cos X), so no interval acos is needed.
- Motion budgets are computed in iv from the float midpoint, using hw = max(c − lo, hi − c), and rounded up to a float.
- Witness points come from a float search. The kill is accepted only if (p·N_e)/|p| > sin(min(s, π/2)) holds for all
  8 edges in iv.

Decisions that never discard a box need no hardening:
- a pair being certainly *free*;
- the choice of split variable.

A box with every pair free would be reported as FEASIBLE. Boxes that hit MINW or the node cap are kept as explicit
survivors. Splits are at the float midpoint and set b1.hi = b2.lo = m exactly, so they partition the box exactly.

## Passes (cyber1, 28 workers, BelowNormal; η = 0.01, RT as above)
| pass | input | boxes | MAXNODES | nodes | survivors | wall time | finished (PST) |
|---|---|---|---|---|---|---|---|
| main `programs/squares/n4_bb_iv.py` | domain, 12 bisections | 4096 chunks | 5e6 | 44,399,176 | 98 | 152,898 s (42.5 h) | 2026-11-02 16:49 |
| tail `programs/squares/n4_bb_iv_surv.py` | 98 main survivors × 2³ | 784 | 1e6 | 25,117,144 | 36 | 85,349 s (23.7 h) | 2026-11-03 19:56 |
| tail2 `programs/squares/n4_bb_iv_surv.py` | 36 tail survivors × 2³ | 288 | 3e6 | 2,793,246 | **0** | 43,045 s (12.0 h) | 2026-11-04 08:32 |

- Total: 72,309,566 interval nodes, about 78 h of wall time. There were 0 FEASIBLE boxes in every pass.
- iv_reject = 0: every float-proposed kill was confirmed in iv.
- Main-pass kill counts:
  - cap 1,010,024
  - pairref 18,934,067
  - overlap 1,927,829
  - minpair 329,618

**Chain check** (`python programs/squares/n4_verify_chain.py`, output `CHAIN OK`; `XCHECK=1` also compares against `n4_bb_iv.chunks`).
The script reimplements the split rule and checks:
- the domain contains the true domain;
- the 4096 chunks are an exact partition tree, and all 4096 are done exactly once;
- each survivor lies in its tagged chunk;
- tail.src = main checkpoint, and tail has 784 = 8·98 exact pre-split boxes, all done;
- every tail survivor lies inside a tail input box;
- tail2.src = tail json, and tail2 has 288 = 8·36 boxes, all done;
- tail2 has 0 survivors;
- no pass has a FEASIBLE box.

## Reproduce (from sphere-squares/, conda env `math`: Python 3.13, numpy 2.4, mpmath 1.4 on cyber1)
```
python -u programs/squares/n4_bb_iv.py 0.01 28                                                   # main  -> n4_bb_iv_ckpt_eta0.01.json, n4_bb_iv_result_eta0.01.json
SRC=n4_bb_iv_ckpt_eta0.01.json PASSNAME=tail  MAXNODES=1e6 python -u programs/squares/n4_bb_iv_surv.py 0.01 28   # -> n4_bb_iv_surv_eta0.01_tail.json
SRC=n4_bb_iv_surv_eta0.01_tail.json PASSNAME=tail2 MAXNODES=3e6 python -u programs/squares/n4_bb_iv_surv.py 0.01 28   # -> n4_bb_iv_surv_eta0.01_tail2.json
python programs/squares/n4_verify_chain.py            # chain check (seconds)
python programs/squares/n4_upper_exact.py             # exact lower bound R* <= R_opt (seconds)
```
(PowerShell: `$env:SRC=...; $env:PASSNAME=...; $env:MAXNODES=...` before the call.) The checkpoints are resume-safe.

## Committed result files (sha256)
```
34cb13bf4046aa01a44718b0a4375d4edb1b01b6943b35dda9430aee2dfc68ae  n4_bb_iv_ckpt_eta0.01.json      (main; 60,690 B)
8341b25c96213ba8bcc034696c7228d1db009418cfb8a244a24a1dc4cc5a5180  n4_bb_iv_result_eta0.01.json
8d17e8301f7d0bace0eb077196a19d6b15a87535883b2b24037d8e0f12cc75f8  n4_bb_iv_eta0.01.log
0c796ab0f5536f5ba4ba82b1208efa05c5bbaf71f4766ac1c05eda135c5b65c2  n4_bb_iv_surv_eta0.01_tail.json
572e8a07807101c8fb62e4b492b507f8bba11c66f4652d18587739011634d1d1  n4_bb_iv_surv_eta0.01_tail.log
a0fc1a0cd8d872e639deb529c9c8cba498cbdf1b2a10119b352e3279bb677796  n4_bb_iv_surv_eta0.01_tail2.json
b844615b8a5829d3fede060792c9ad3ce4983c857566b10fc4dba81695849024  n4_bb_iv_surv_eta0.01_tail2.log
code: programs/squares/n4_bb.py b803ecd0…c7caed, programs/squares/n4_bb_iv.py eb1d53e3…613a24, programs/squares/n4_bb_iv_surv.py aee562c5…1839c4,
      programs/squares/n4_far.py e48091bc…5ad9, programs/squares/n4_pair.py 1d1eda32…ac7c (LF line endings; cyber1 copies differ only in CRLF, git diff empty)
```
No large files were produced. The `*.ckpt.json` files on cyber1 are byte-identical copies of the final pass jsons and are not committed.

## Rigorous vs float vs paper
**Rigorous (machine).**
- Every kill in all three passes, in mpmath interval arithmetic with outward rounding.
- Float↔interval conversions use I(x) = exact iv of a float, and up/dn = nextafter of the interval endpoints.
- The box bookkeeping and the chain, checked by `programs/squares/n4_verify_chain.py`.
- The lower-bound packing, checked by `programs/squares/n4_upper_exact.py`.

**Float, but harmless.**
- Witness search, the 'free' tests, split choices, and float pre-filters before iv confirmation. None of these can
  discard a box.

**Paper lemmas (proved by hand, not machine-checked).**
- the motion lemma: rotating by δ about an axis moves a point at angle a from the axis by at most |δ| sin a, and the
  per-axis budgets add;
- the inscribed-cap inequality d ≥ 2r and the formula tan r = tan R / √2;
- Tammes N=4 (a classical theorem);
- the gauge, mirror and closest-pair WLOG;
- convexity of the squares (R < π/2);
- monotonicity under shrinking, and compactness.

**Trusted.** mpmath's interval library (iv.cos, sin, tan, sqrt, with prec 60), CPython and numpy.

## Gaps found in this review (honest list)
1. **ivsmax argument rounding.** `ivsmax(lo − RT, hi + RT)` forms `lo − RT` and `hi + RT` in float, then clips with
   float π, before the interval sin.
   - This bounds the vertex colatitude range used in the φ-motion budget of squares 2 and 3.
   - A 1-ulp rounding could shrink that range. When π/2 is not within 1e-9 of the range, the max of sin could then be
     underestimated by about 1e-16.
   - Effect: the budget could be low by about hw·1e-16, which is negligible.
   - Even so, it is not formally outward. The fix is a one-line change (widen by nextafter). Re-running is not
     required for confidence, but it is required for a fully formal claim.
2. **Midpoint-only witness checks.** The iv frames are rebuilt at the float midpoint c. This is sound because the
   budgets are measured from that same c.
3. **No independent replay of the kills.** The verifier checks the bookkeeping only. It does not re-run any kill.
   The rigour of the kills rests on reviewing `programs/squares/n4_bb_iv.py` (done in this review).
4. **WLOG and the motion lemma** are paper proofs, written in the docstrings of programs/squares/n4_bb.py and programs/squares/n4_bb_iv.py.

## What a Lean replay would need (not done)
1. A kill certificate per leaf, so Lean checks leaves rather than re-running the search. For each leaf: box, kill type,
   pair (i,j) and, for overlap, witness p. This means re-emitting the tree from a deterministic re-run, since the
   current jsons store only counts and survivors. Size: about 7e7 nodes, so about 3e7 leaves.
2. Formal statements of:
   - spherical squares and their interiors as intersections of 4 open hemispheres;
   - the inscribed cap;
   - the motion lemma for Rz/Ry compositions;
   - the gauge, mirror and closest-pair reduction;
   - Tammes N=4, or an alternative bound θ1 ≤ π, which would enlarge the domain;
   - monotonicity and compactness.
3. Verified interval or rational bounds for sin and cos with outward rounding. Alternatives are Lean's
   `Real.sin` bounds plus rational Taylor enclosures, or exact dyadic arithmetic in a compiled checker, as in the
   hRed / BoxCoverMod pipeline.
4. A partition lemma: the bisection tree covers the domain, including the 3-bisection pre-splits of survivors.
5. The exact lower bound in Q(√2, √τ), which is easy with `norm_num` or `decide` over a number-field encoding.
