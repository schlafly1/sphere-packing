# N5Far: a Lean checker for `FarSearchClaimRoot` (theorems 2 and 3)

Status (2026-11-16, 9 PM PST): the soundness chain is **fully proved, 0 `sorry`**; axioms only `propext`,
`Classical.choice`, `Quot.sound`; no `native_decide`, no floats. The compiled checker (`checker/`, the same
`N5Far.Comp` definitions) is **running distributed** over the 36,415 rfar units (see "Compiled run").
**N = 5 is not proved in Lean.** When the run and the assembly check finish clean, the correct claim is
**"N = 5 modulo the compiled run"** (precise statement below).

Toolchain: Lean v4.35.0-rc2, built against the existing oleans of `/workspace/n5_lean_v2` and mathlib
(`./build.sh`, `./rebuild_all.sh`; lake is used only for the executable in `checker/`).

## What Lean proves vs. what the compiled run establishes

* **Lean (kernel-checked, 0 sorry):** for every `T : Tree`, `chk T = true → FarSearchClaimRoot`
  (`farSearchClaimRoot_of_chk`) and hence the N = 5 conclusion (`n5_of_chk`). `chk T` is
  `chkWith inCollar killOK false rootBox dom0s T`, a total Boolean function on integers.
* **Compiled run (not kernel-checked):** `checker/N5Check.lean` (exe `n5check`) streams each rfar unit
  certificate, builds the corresponding pieces of `T_full` and decides every piece with the *same compiled
  constants* (`chkWith` on leaves, `runSteps` on internal nodes, `killOK`, `inCollar`, `rootBox`).
  `T_full = .split 6 m (.fresh false T_r0) (.fresh true T_r1)` with `m = conv 6 0x1.0c152382d7365p+1`
  (the rfar t4 = 120° split); a delegation record `P id` is the leaf `.fresh s_child T_child`, whose box is
  the child unit's header box (checked bit for bit by `dist/assemble.py`).
* **Trusted for the compiled claim:** the Lean compiler and runtime (GMP big integers), the driver code in
  `N5Check.lean` that composes pieces exactly as `chkWith` does (split → both halves; `.ac s t` → `runSteps`
  then `t`; pushdown `.ac s (.split …) ≡ .split … (.ac s ·) (.ac s ·)`; bisection repairs are extra `.split`s),
  `assemble.py` (root boxes, delegation matching, tree shape), and the cross-compiled aarch64 build.
* **Spot checks:** random leaf pieces are re-decided by the Lean kernel (`decide +kernel`, `spot/`).
  These sample the compiled decisions; they are not a proof of `chk T_full = true`.
* G1 (float-BFS frontier) does not arise: the tree is seeded at the root (`r0`, `r1` = the two t4 halves
  of the rfar root box), re-rooted at the rigorous `rootBox` by `conv` (rfar's double root bounds map to the
  exact `rootBox` bounds).

## Changes since the first version (all proved)

* **Second-order witnesses** (`Q2.lean`, `QChk.lean`): `qOK` checks rfar's moving witnesses
  `w(d) = w0 + Σ d_j u_j` with a proved second-order expansion of the cell normals (std and south frames).
  This replaced bisection for q leaves (q7777 pushdowns 412 → 4).
* **Speed** (~13× vs. the first compiled version): per-node lazy cell tables (`Tab`, `mkTab`, `TabOK`),
  frame trig shared per triangle (`fdata`), a global lazy vertex cache per spin bin (`pvRoot`, `pvOfC_eq`).
* **Kills:** `sincosM` (monotone/concave endpoint enclosures, `mem_sincosM`) for the spin-free kill centres;
  rfar's exact-range interval centres had passed kills the midpoint form could not.
* Driver-only (unverified search, decisions still by Lean): failing node steps are pushed down as a suffix
  only; failing leaves are bisected along the coordinates of the failing step / kill pair.

## Main statements (N5Far/Main.lean, N5Far/Tree.lean)

```lean
def chk (T : Tree) : Bool := chkWith inCollar killOK false rootBox dom0s T
theorem farSearchClaimRoot_of_chk (T : Tree) (h : chk T = true) : FarSearchClaimRoot
theorem n5_of_chk (T : Tree) (h : chk T = true) (P : FiveTrianglePacking (-1/8)) : ∃ P', Congr P P' ∧ …
    -- = n5_from_far_root (farSearchClaimRoot_of_chk T h) P
theorem leaves_cover (T) (box) (xs) : BoxMem box xs → ∃ p ∈ leafBoxes box T, BoxMem p.1 xs   -- (2) coverage
theorem chk_sound …                                                                            -- (3) generic soundness
```

To close N = 5, one must exhibit a `T` and prove `chk T = true` (by `decide +kernel` or by splitting it into
many lemmas).

## Proof structure

| file | content |
|---|---|
| Iv.lean | Fixed-point intervals: `Int` a means a/2^80. Outward rounding uses floor (`/`) and `cdiv`. Includes add/sub/mul/sq/smul/divInt/meet/widen with `mem_*` soundness lemmas. |
| Trig.lean | `sincosPt`: Taylor at x/2^23 with Mathlib's `sin_bound`/`cos_bound`, then 23 double-angle steps. `sincosIv` uses the addition formula about the midpoint. `piIv` is built from `pi_gt_d20`/`pi_lt_d20`. |
| Geo.lean | Far-frame geometry: `pv`, `Fm = Rz ψ·Ry t`, `fvert`, `fnorm`, `Covered`. **`tri_param`**: every equilateral triangle (edge cos −1/8) centred at `Qmap(cen t ψ)` is covered by some spin φ ∈ [0, 2π/3], for any frame offset β. |
| Geo2.lean | `gauge_covered` (T0 is cell (0,0,0)), `not_disjoint` (a common witness contradicts disjoint interiors), and the south frame `Ms = Rz ψ Ry t Rz ψ` with `fvertS = fvert(φ+ψ)`. |
| Cell.lean | Interval vectors, frames and cells (`cellN`); spin bins `(L, idx)`, `dom0` (level 4) and `refineB`. |
| Ball.lean | **Ball witness test** (below): `disp` (displacement bound) and `cellOKc_sound`. |
| Tree.lean | `Step` (u/b/r), `runSteps` (AC elimination on inherited domains), `Tree` (collar/kill/ac/empty/split/fresh), `chkWith`, `split_cover`, `leaves_cover`, `chk_sound`. |
| Main.lean | `rootBox` (rigorous, with constants checked by `decide +kernel`), `mem_rootBox`, the collar test `inCollar` and `colJ_sound`, the spin-free kills `killOK` and `killOK_sound` (order, pairdist via `centre_sep`, pin, far1), and the final composition. |

### Witness test (Ball.lean)

For a cell (t ∈ T, ψ ∈ Ψ, spin bin Φ) with dyadic midpoint x0, the checker evaluates the three normals
n_k(x0) by interval arithmetic at the point. It uses the proved bound

`‖n(t,ψ,φ) − n(x0)‖ ≤ (127/128)(|t−t0| + κ|ψ−ψ0|) + (3/4)|φ−φ0|`

where κ = 1 in the standard frame and κ = 2|cos(t0/2)| in the south frame. It accepts witness `w` if
`l = (w·n_k(x0)).lo > 0` and `‖w‖²·D² < l²` (integers only, no square root).

The proof is elementary:
- n = Rz ψ·Ry t·Rz φ·n0, or Rz ψ·Ry t·Rz ψ·Rz φ·n0 in the south frame.
- Rotations are isometries, and ‖Rz a v − Rz b v‖ ≤ |a−b|·(xy-radius of v).
- The south ψ-step uses an explicit quaternion identity (`south_alg`, coefficients generated with sympy).

This is the same Lipschitz bound as rfar's lemma L1 (slightly tighter: κ is taken at t0, not at t_lo). It
replaced an earlier box-only enclosure that failed **every** AC leaf (the box enclosure is about 1.7× too wide).

## Mapping to the C++ search (rfar.cpp / verify.py)

| rfar certificate | Lean |
|---|---|
| `ROOT … south=s` | `fresh s` (resets domains to dom0, selects the frame of T4) |
| `S d m` split (also shaving `S`) | `split d m l r` with any Int `m`; children `[lo,m]`, `[m,hi]` (`split_cover`) |
| `A` … `E` | `ac steps t`; the domain is inherited by both children, as in rfar |
| `u i L idx w` | `Step.u i L idx w` (vs T0 via `posN T0N`, cell via `cellOK`) |
| `b i L idx j ws` | `Step.b i L idx j ws` (one witness per live bin of j, in domain order) |
| `R i` | `Step.r i` |
| `X i` | `empty i` |
| `K r` | `kill r a b` (the converter supplies the pair a, b) |
| `C` | `collar` |
| `P id` (delegation) | `.fresh s T_child`; boxes matched by `dist/assemble.py` |
| `U` (open) | not representable: the tree must be closed |
| witness `a x y z` | `w = round(2^60·(x,y,z))` (any positive multiple works) |
| witness `q …` (21 doubles) | `Wit.q` checked by `qOK` (second order, proved in QChk) |

Converter: `tools/cert2lean.py` (certificate → `Tree` term, boxes rounded outward to 2^-80).

## Open (honest list)

- **`sorry` count: 0.** Nothing proved is conditional.
- `chk T_full = true` is established only by the compiled run (in progress; see FINDINGS in n5_rfar), not by
  the kernel. The kernel sees only random spot-check pieces.
- The assembly check (`dist/assemble.py`) must pass on the union of all hosts' results.

## Tradeoffs

- The first-order ball test is simpler than rfar's second-order `q` witness. Leaves that need second order
  (near the collar edge in the 3487 valley) may fail and need more splitting or a second-order lemma.
- Each cell is recomputed for every pair (no sharing in the kernel). Caching cells per node in the tree term
  would cut the kernel time per witness several times over.

## Demo and measurements (2026-11-16, box, 1 core)

`demo/*.lean`: real certificate nodes turned into `theorem … : chkWith inCollar killOK s box dom T = true := by decide +kernel`.
`demo/run.sh` reports wall time minus the 5.0 s import baseline (± about 0.3 s noise).

| demo | contents | result | kernel s |
|---|---|---|---|
| r7777_K1..K3 | spin-free kill leaves | PASS | ≈0.1 |
| r7777_X1, X3–X5 | AC leaf, 1 witness | PASS | ≈0–0.3 (X1, the first file run, 3.8) |
| r7777_X2 | AC leaf, 247 witnesses | PASS | 17.6 |
| r7777_T1 | subtree, 7 nodes, 364 witnesses | PASS | 26.6 |
| r7777_T2 | subtree, 31 nodes, 580 witnesses | PASS | 43.6 |
| q7777_X2, X3, K1 | leaves | PASS | ≈0 |
| q7777_X1 | AC leaf, 11 second-order `q` witnesses | FAIL (first order too weak) | – |

Leaf pass rates under `#eval` of the same checker (`tools/evalall.py`), all leaves of each certificate:

| certificate | AC leaves | spin-free kills |
|---|---|---|
| r7777 (`a`-type witnesses) | 1164/1164 | 444/461 |
| q7777 (second-order `q` witnesses, w0 used) | 85/357 | 55/62 |

The failing kills are boxes where Lean's interval centres (`sincosIv` on wide boxes) are looser than the
mpmath re-check. The fix is in the converter: pick another pair, or split once.

### Feasibility

- **Kernel cost** is about 0.07 s per witness (T1: 0.073, T2: 0.075, X2: 0.071), plus about 0.1 s per node.
- **Full search:** rfar's own extrapolation is about 1e9 nodes and 2e10 witnesses; the t4 ≥ 120° half
  alone was 1.7e9 nodes. That is about 1.4e9 s, i.e. about 4e5 core-hours, so **a full kernel check is not
  feasible**. Even a 10× gain from caching cells per node leaves about 4e4 core-hours.
- **Realistic route:**
  - Keep the Lean theorems: coverage, soundness and composition, all proved.
  - Run the same `chkWith` outside the kernel. This means compiled Lean (`#eval`/a binary of the identical
    definitions) or an independent re-implementation, over the converted certificates.
  - Kernel-check only a random sample of nodes as a spot check.
  - The result is then "N=5 modulo a program run". That is not a kernel proof under the Palomar rules.
