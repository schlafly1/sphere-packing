# How to verify the results

This file is for a reader who has not used Lean before. It says what to install, what to run, what the output
means, and which results are fully checked by Lean and which are not.

## What "verified by Lean" means here

Lean is a proof assistant. Every theorem in `lean/` is a statement plus a proof that Lean's *kernel* (a small,
well-studied program) checks step by step. If `lake build` finishes without errors, the kernel has accepted every
proof in the default build. Three things are worth checking beyond that:

1. **Axioms.** A proof may only use the three standard axioms of Lean's mathematics library: `propext`,
   `Classical.choice`, `Quot.sound`. The axiom script below prints the axioms of every main theorem.
2. **No `sorry`.** `sorry` is Lean's placeholder for a missing proof. The default build has none outside the
   `Challenge*.lean` statement files (see below).
3. **No `native_decide`.** `native_decide` asks the compiled Lean program, not the kernel, to evaluate a check.
   It trusts the compiler and adds an axiom (in this Lean version, one auxiliary axiom
   `…_native.native_decide.ax_1_1` per use). The default build does not use it. The results that do — the
   N = 5 uniqueness, bound, and optimality theorems — are in the separate, non-default library `N5NativeProof`
   (section "N = 5" below).

**Why the N = 5 sources end in `.lean1`.** Because the N = 5 proof uses `native_decide`, it is outside the
comparison that the Palomar registry runs (its Comparator accepts only `propext`, `Classical.choice`, and
`Quot.sound`). Palomar also requires every `.lean` file in a submitted repository to use Lean's module system,
and the N = 5 sources (`lean/N5Pilot/`, `lean/N5Far/`, `lean/N5F64/`, `lean/N5Native/`, plus
`n5native/dist/worker_lakefile` and `programs/rp2_n3/axioms_n3class`) do not. They are therefore stored with
the extension `.lean1`, with unchanged contents. To check N = 5, first run

```bash
bash scripts/restore_n5.sh        # renames every .lean1 file back to .lean
# PowerShell (Windows, macOS, Linux):  pwsh -File scripts/restore_n5.ps1      (-Undo to reverse)
```

Both scripts check every target before renaming anything, so a conflict leaves the tree unchanged, and a
restore followed by `--undo` (`-Undo`) leaves `git status` clean. The PowerShell script was tested with
PowerShell 7.5.4 on Linux only (round trip, a second run that renames nothing, the conflict check, and a run from
another directory); it has not been run on Windows. File paths in the N = 5 section below are the restored
`.lean` names. `scripts/restore_n5.sh --undo` renames
them back.

A theorem can also carry a *hypothesis*. For example, the N = 5 bound in `SphereTriangles/Theorem.lean`
takes `hRed : GlobalToLocalReduction` as an argument. `#print axioms` does not list hypotheses, so the table
below says which results are conditional. (For N = 5 the hypothesis is now proved, modulo `native_decide`, by
`N5Native.FullR1.n5_hRed`.)

## Prerequisites

- **elan**, the Lean version manager: <https://github.com/leanprover/elan>. On Linux or macOS:
  `curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh`.
  On Windows, use the installer on that page. elan reads `lean/lean-toolchain` and installs the right Lean
  (`leanprover/lean4:v4.35.0-rc2`) by itself.
- **git**.
- **Disk:** about 10 GB (the Mathlib library download is about 7.5 GB; the project's own build is about 0.8 GB).
- **RAM:** 8 GB is enough for the default build. 16 GB is more comfortable.
- **Network** for the first `lake exe cache get`.

## Build and check

```bash
git clone <this repository> sphere-packing
cd sphere-packing/lean
lake exe cache get      # downloads precompiled Mathlib (about 7.5 GB); once
lake build              # checks every proof in the default build
bash ../docs/print_axioms.sh
# Windows PowerShell:  pwsh -File ..\docs\print_axioms.ps1
```

**Expected time.** `lake exe cache get` is limited by your network (minutes). A build of the project's own
modules from scratch should take well under an hour on a laptop; a rebuild of those modules, with Mathlib
already downloaded, has taken about 15 minutes of wall time on an eight-core machine.

**What success looks like.** `lake build` ends with

```
Build completed successfully (9075 jobs).
```

(the job count can differ slightly). The log also has linter warnings (unused variables, deprecated tactic
names). Warnings are not errors. `Challenge.lean`, `ChallengeNGon.lean`, `ChallengeN19.lean`, and `ChallengeN19Beats.lean` give warnings that declarations use
`sorry`: they hold the theorem *statements* for the Comparator tool, with `sorry` on purpose;
`Solution.lean` and `SolutionNGon.lean` prove the same statements.

**Axiom check.** `docs/print_axioms.sh` prints one line per theorem, for example

```
'SphereTriangles.n3_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
```

and ends with

```
AXIOM CHECK OK: 183 theorems, each uses at most propext, Classical.choice, Quot.sound
```

It exits with an error if any listed theorem uses another axiom (for example a `native_decide`
axiom, or `sorryAx` from `sorry`). If the N = 5 sources have been restored (`scripts/restore_n5.sh`) and the
N = 5 checker libraries built (`lake build N5Comp N5Far N5F64 N5NativeSound`), the script runs Lean a second
time on the 16 checker soundness theorems (below), for 199 theorems in all; otherwise it skips them.

**Greps.** From the repository root:

```bash
cd lean
# native_decide in the default build: expect no output
grep -rn native_decide SphereTriangles RP2 NGonN3 PentagonN3 \
  Solution.lean SolutionNGon.lean SolutionAll.lean NGonN3.lean PentagonN3.lean | grep -v -E ':\s*(--|/-|\*)|`native_decide`'
# sorry/admit outside comments (default build and the N = 5 .lean1 sources): expect no output
grep -rnw -E 'sorry|admit' SphereTriangles RP2 NGonN3 PentagonN3 N5Pilot N5Far N5F64 N5Native \
  Solution.lean SolutionNGon.lean SolutionAll.lean NGonN3.lean PentagonN3.lean | grep -v -E ':\s*(--|/-|\*)|zero `sorry`'
# axiom declarations: expect no output
grep -rn -E '^\s*axiom ' SphereTriangles RP2 NGonN3 PentagonN3 N5Pilot N5Far N5F64 N5Native
```

**Comparator (optional, Linux only).** The Palomar entry is `lean/comparator_all.json`: it
compares the statement file `ChallengeAll.lean` (70 theorems, imports only Mathlib) with the proofs
re-exported by `SolutionAll.lean`. `SolutionAll` is not a default Lake target, but everything it
imports is light (including `N19Opt.Beats`). It leaves out the global N = 5 theorem (`native_decide`)
and the full N = 19 collar theorems (too large for Palomar). The older configurations
`lean/comparator.json`, `lean/comparator_ngon.json`, and `lean/comparator_n19_beats.json` compare
subsets of the same theorems and are offline checks. The full collar
configuration `lean/comparator_n19.json` is an offline check, not a Palomar entry:
`ChallengeN19` and `SolutionN19` are not default Lake targets, because a Palomar-like
16 CPU / 32 GiB build of `SolutionN19` OOMs. `lake comparator` needs Linux with the
bubblewrap sandbox (`bwrap`) and an existing `/run/user` directory:

```bash
sudo apt install bubblewrap      # we used bwrap 0.12.0 on Debian 13, x86-64
sudo mkdir -p /run/user          # without it: "bwrap: Can't create file /run/user: Read-only file system"
cd lean && lake build SolutionAll
lake comparator --config comparator_all.json    # the Palomar entry
# Offline subsets (the last one after `lake build ChallengeN19Beats SolutionN19Beats`):
# lake comparator --config comparator.json && lake comparator --config comparator_ngon.json
# lake comparator --config comparator_n19_beats.json
# Offline full-collar check only (not a Palomar entry; SolutionN19 OOMs at 32 GiB):
# lake comparator --config comparator_n19.json
```

Run it with the pinned toolchain's `bin/` first on `PATH`; each run ends with `Your solution is okay!`. Details,
timings, and the `--paranoid` runs are in [`docs/LEAN.md`](docs/LEAN.md#comparator-configurations).

## Main results

Status key (the same four categories as in `README.md`, plus two notes):

- **Lean, standard axioms** (also written **unconditional**): a Lean theorem with no extra hypothesis, using only
  `propext`, `Classical.choice`, and `Quot.sound`.
- **modulo `native_decide`**: a Lean theorem whose proof uses `native_decide`; see the N = 5 section.
- **numerical**: a floating-point or interval computation, not Lean.
- **conjectured / open**: not proved.
- **paper only**: a written proof, not Lean (not a conjecture).
- **modulo hRed**: a Lean theorem in the default build that assumes `hRed : GlobalToLocalReduction`. For N = 5
  that hypothesis is proved modulo `native_decide` (`N5Native.FullR1.n5_hRed`).

Names are in the namespace `SphereTriangles` unless shown otherwise.

| Result | Lean name | Status |
|---|---|---|
| N = 2 triangles: edge cosine ≥ −1/2, opposite hemispheres | `equilateral_edge_cos_ge_neg_half`, `n2_hemispheres_disjoint_iff`, `n2_triangles_hemispheres` | unconditional |
| N = 3 triangles: θ ≤ 120°, attained | `n3_packing_cos_edge_ge`, `n3_n4_sharp_bound` | unconditional |
| N = 3 triangles: exactly two classes (I, II) | `n3_classification`, `classI_not_map_classII` | unconditional |
| N = 3 triangles: packing-level saddles | `saddle1_not_local_min`, `saddle2_not_local_min`, and the Farkas / contact-derivative / family theorems in `N3Saddles.lean` | unconditional; contact completeness is an exact SymPy check (`programs/n3_saddles/contact_completeness.py`), not Lean |
| N = 4 triangles: θ ≤ 120°, the tetrahedron, unique | `n4_packing_cos_edge_ge`, `n4_uniqueness` | unconditional |
| N = 5 triangles: the K₂,₃ packing exists at cos θ = −1/7 | `n5_existence_at_optimal_angle` | unconditional |
| N = 5 triangles: every packing at cos a = −1/8 is congruent to the K₂,₃ packing (unique) | `N5Native.FullR1.n5_unique`, `N5Native.FullR1.n5` | modulo `native_decide` (8,108 uses), not in the default build; see below |
| N = 5 triangles: nothing better (no packing with cos a < −1/8), and the full theorem | `N5Native.FullR1.n5_no_packing_below`, `N5Native.FullR1.n5_optimal`, `N5Native.FullR1.n5_nonempty_iff` | modulo `native_decide`, not in the default build; see below |
| N = 5 triangles: the `hRed` hypothesis | `N5Native.FullR1.n5_hRed` (and `n5_main`, the theorem below applied to it) | modulo `native_decide` |
| N = 5 triangles: uniqueness and bound in the original `SphereTriangles` statements | `n5_sharp_upper_bound`, `n5_uniqueness_at_optimal_angle`, `n5_equilateral_spherical_triangles_sharp_bound` | modulo hRed |
| N = 5 triangles: shrinking, and optimality from rigid uniqueness | `N5Shrink.exists_shrink`, `N5Opt.no_packing_below`, `N5Opt.sharp_bound_of_rigid`, `N5Opt.globalToLocalReduction_of_rigid` | unconditional |
| N = 5 triangles: soundness of the checkers used by the N = 5 proof | `N5Far.farSearchClaimRoot_of_chk`, `N5F64.farSearchClaimRoot_of_chk`, `N5Native.genAndChk_acc`, `N5Native.genAndChk2_acc` | unconditional; not in the default build (sources stored as `.lean1`, see above) |
| N = 5 triangles: local uniqueness near the optimum | `local_uniqueness_from_positivstellensatz` | unconditional (about a small cube) |
| N = 6 triangles: D₃ local certificate | — | numerical |
| N = 7 triangles: octahedron minus a face | — | conjecture in this repository. External announced proof: [Hexagon:2612.06665v1](https://hexagonmath.org/2612.06665v1) (Hekai Wu, December 23, 2026); Lean 4 sources at [commit `1366b1c`](https://github.com/WHK1453/seven-spherical-triangles/tree/1366b1cf2c3998a816a3e08e4e5e3629ad97d4d5) |
| N = 8 triangles: θ ≤ 90°, octants; every optimum is a twisted octahedron; not unique | `N8.n8_sharp_bound`, `N8.n8_classification`, `N8.n8_not_unique`, `N8.n8_corner_to_corner_octahedron` | unconditional |
| N = 19 triangles: a packing with θ > 72°, so the icosahedron minus a face is not optimal | `N19.n19_exists` | unconditional |
| N = 19 triangles: the exact packing of the collar (edge cosine cFeas < 1/√5, vertex angle > 72°) beats the icosahedron minus a face | `N19Opt.n19opt_beats_ico` | unconditional (`decide +kernel`); non-default library `N19Opt` |
| N = 19 triangles: the icosahedron minus a face is not a local maximum | `N19Local.ico19_not_locally_optimal`, `N19Local.ico19_family` | unconditional (`decide +kernel`) |
| N = 19 triangles: in an explicit collar around the best known packing (θ ≈ 72.0289377397°), no packing has size u < uLow, and an explicit packing in the collar has u = uFeas, with 0 < uFeas − uLow < 5·10⁻²¹ (an ε-bound) | `N19Opt.collar_optimum`, `N19Opt.collar_inf` | unconditional (`decide +kernel`); non-default library `N19Opt`, see below |
| N = 19 triangles: there is a packing w* of the collar with size u* (uLow ≤ u* ≤ uStar) such that every packing of the collar has u ≥ u*, with equality only at w* (up to the gauge w₀ = 0), so every other packing of the collar has u > u* (an isolated strict local maximum within the collar); localization to distance 1.2·10⁻⁹ | `N19Opt.Kz.collar_strict_max`, `N19Opt.Kz.collar_isolated`, `N19Opt.Kz.collar_unique`, `N19Opt.Sh.collar_localized` | unconditional (`decide +kernel`); only inside the collar; non-default library `N19Opt`, see below |
| N = 2 squares | `SquaresN2.n2_squares_antipodal`, `SquaresN2.n2_squares_attained` | unconditional |
| N = 3 squares: cos²R ≥ 1/7, the right prism, with forced spins | `SquaresN3.n3_squares_bound`, `n3_squares_attained`, `n3_squares_equality_centres`, `n3_squares_forced_axis` | unconditional |
| N = 4 squares: R* = arctan √(1+√5) within 0.01 | — | numerical (interval search) |
| N = 4 squares: R_opt(4) < R_T ≤ R0 + 1/100, R_T = 4834344090189339/2^52 | `FourSquares.not_admissible_of_atomCover`, `no_packing_at_RT_realfp`, `circumradius_lt_RT_realfp`, `circumradius_lt_R0_add_realfp` (default build); `FourSqRealfp.circumradius_lt_RT`, `circumradius_lt_R0_add'` (`lean-realfp/`) | conditional on the paper `GaugeLemma`; the `lean/` theorems also take `AtomCover` and the box facts as hypotheses (standard axioms); the `lean-realfp` theorems discharge them, with 11 `native_decide` axioms for `AtomCover` (not in the default build, not in the Palomar entry) |
| N = 5 squares: cos²R ≥ 1/3, cube minus a face | `SquaresN5.n5_squares_bound`, `n5_squares_attained`, `n5_squares_sharp` | unconditional; uniqueness paper only |
| N = 6 squares: the cube, unique | `SquaresN6.n6_squares_bound`, `n6_squares_attained`, `n6_squares_cube`, `n6_squares_unique` | unconditional |
| Three regular n-gons, any n ≥ 3: bound, attainment, classes | `NGonN3.n3_ngon_packing_theorem`, `NGonN3.ngon_bound`, `ngon_attained`, `ngon_even_unique`, `ngon_odd_two_classes` | unconditional |
| Two, four, five, six regular n-gons: N = 2 hemispheres; bounds tan R cos(π/n) ≤ √2 (N = 4), ≤ 1 (N = 5, 6); tetrahedron (3 ∣ n) and cube (4 ∣ n) attained and unique | `NGonN3.two_ngon_hemisphere`, `two_ngon_antipodal`, `two_ngon_attained`, `four_ngon_bound`, `four_ngon_attained`, `four_ngon_optimal_centers`, `four_ngon_unique`, `five_ngon_bound`, `five_ngon_attained`, `six_ngon_bound`, `six_ngon_attained`, `six_ngon_optimal_centers`, `six_ngon_unique` | unconditional |
| Three regular pentagons: R* = arctan 2, two classes | `PentagonN3.n3_regular_pentagon_sharp`, `PentagonN3.n3_equality_classification` | unconditional |
| RP², N = 1, 2, 3, 4, 10: sharp bounds; N = 2, 3 classifications; N = 4 octahedron | `RP2.rp2_n1`, `RP2.rp2_n2_sharp_bound`, `RP2.rp2_n2_classification`, `RP2.rp2_n3_sharp_bound`, `RP2.rp2_n3_classification`, `RP2.rp2_n4_sharp_bound`, `RP2.rp2_n4_octahedron`, `RP2.rp2_n10_sharp_bound` | unconditional |

**Four squares and Palomar.** The `lean-realfp` theorems in the N = 4 squares row above use `native_decide` (11 axioms) and sources that are plain `import`, not Lean modules. The approved Palomar entry is pinned to commit c7ad38e, so later pushes do not affect it. A future Palomar submission would need the `lean-realfp` files converted to modules or excluded. See [`lean-realfp/README.md`](lean-realfp/README.md).

The full list of 199 checked names (183 in the default build, plus 16 N = 5 checker theorems) is in `docs/print_axioms.sh` (including `N19Local.ico19_family` and
`ico19_not_locally_optimal`). More detail per theorem is in
[`docs/LEAN.md`](docs/LEAN.md).

## N = 19: the collar library `N19Opt`

`N19Opt` is not a default target. It has three families of 64 heavy branch modules: `Br/B*` (2–3 minutes, about
4 GB each), `Sh/Br/S*` (2–4 minutes, up to 9 GB each) and `Kz/C/B*` (5–10 minutes, about 10 GB each). Lake has no
job-limit option, so build it with the script (defaults `P=3 PS=1 PK=1` fit in 16 GB and take about 15 hours; on
spark, aarch64 with 128 GB, `P=12 PS=9 PK=9` built the 64 `Kz/C` modules in 293–330 s each, 9 at a time). `STAGE=1`
builds only `collar_optimum` and `collar_inf`.

```bash
P=3 PS=1 PK=1 scripts/build_n19opt.sh
cd lean
printf 'import N19Opt.Kz.Attained\nimport N19Opt.Beats\n#print axioms SphereTriangles.N19Opt.Kz.collar_strict_max\n#print axioms SphereTriangles.N19Opt.Kz.collar_isolated\n#print axioms SphereTriangles.N19Opt.n19opt_beats_ico\n#print axioms SphereTriangles.N19Opt.Kz.collar_unique\n#print axioms SphereTriangles.N19Opt.Sh.collar_localized\n#print axioms SphereTriangles.N19Opt.collar_optimum\n#print axioms SphereTriangles.N19Opt.collar_inf\n' | lake env lean --stdin
```

Expected: every theorem depends on `[propext, Classical.choice, Quot.sound]`; the library contains no `sorry`,
`admit`, or `native_decide`. `collar_strict_max` says: there is a packing `ws` of the collar (`ConfigDisjoint us ws`,
`uLow ≤ us ≤ uStar`) such that every packing of the collar has `u ≥ us`, with equality only at `w = ws` (the gauge
`w 0 = 0` is part of the collar `InNbhd`). `collar_isolated` restates it: every other packing of the collar has
`u > us`, so `ws` is an isolated strict local maximum within the collar. Nothing is proved about packings outside
the collar; global optimality is conjectural. Details in
[`programs/n19_local/README.md`](programs/n19_local/README.md).

## N = 5: the `native_decide` proof

The N = 5 theorem rests on a large computation that Lean runs itself: 8,108 checks of the form
`genAndChk c = true := by native_decide`, one per cell of a partition of the far region. A small, kernel-checked
proof says that the check function is sound; the computation says that it accepts every cell; the kernel checks
that the cells cover the whole region and composes everything into one theorem. Full details:
[`n5native/README.md`](n5native/README.md).

**What is proved** (`lean/N5Native/FullR1/N5.lean`):

```lean
theorem N5Native.FullR1.n5_unique (P : FiveTrianglePacking (-1 / 8)) :
    ∃ P' : FiveTrianglePacking (-1 / 8), Congr P P' ∧
      ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧
        ∀ (n : Fin 5) (p : Fin 3), (P'.triangles (σ n)).v p = toVec (vtx n p)
```

Every packing of five triangles with edge cosine −1/8 is congruent (by an orthogonal map, with relabeling) to the
explicit K₂,₃ configuration `vtx`. With the shrinking argument (`lean/N5Native/Optimal.lean`):

```lean
theorem N5Native.FullR1.n5_no_packing_below (c : ℝ) (hc : c < -1 / 8) :
    IsEmpty (FiveTrianglePacking c)

theorem N5Native.FullR1.n5_optimal :
    Nonempty (FiveTrianglePacking optimalCosEdge) ∧
    (∀ (cos_a : ℝ), cos_a < optimalCosEdge → IsEmpty (FiveTrianglePacking cos_a)) ∧
    (∀ (P : FiveTrianglePacking optimalCosEdge), CongruentPacking P optimalK23Packing)

theorem N5Native.FullR1.n5_hRed : GlobalToLocalReduction
```

Axioms: `propext`, `Classical.choice`, `Quot.sound`, and 8,108 `native_decide` axioms
(`n5native/results/axioms_n5.txt`, `axioms_optimal.txt`).

**What it trusts beyond the kernel:** that compiled code evaluated each of the 8,108 checks correctly (the Lean
compiler, the C compiler, the Lean runtime, and the hardware). The floating-point planner inside `genAndChk` is
not trusted: every step it proposes is re-checked by proved integer code.

All three levels start by restoring the N = 5 sources: `bash scripts/restore_n5.sh` from the repository root.

**Level 1 — minutes.** The kernel checks the soundness of the checkers
(`N5Native.genAndChk_acc`, `N5Native.genAndChk2_acc`, `N5F64.farSearchClaimRoot_of_chk`,
`N5Far.farSearchClaimRoot_of_chk`):

```bash
bash scripts/restore_n5.sh
cd lean && lake build N5Comp N5Far N5F64 N5NativeSound
bash ../docs/print_axioms.sh     # now also checks the 16 checker theorems: 199 in all
```

They use only the standard axioms.

**Level 2 — the whole proof, about 556 core-hours.**

```bash
bash scripts/restore_n5.sh
cd lean && lake build N5NativeProof
```

This builds the N5Pilot chain (about 830 modules; several hours, one module needs about 14.5 GB of RAM) and the
600 cell modules (up to 2.3 CPU-hours and 0.85 GB each; they can run in parallel). `N5.lean` prints the axioms of
`n5` and `n5_unique` at the end, and `Optimal.lean` those of the optimality theorems. The recorded run and the
distributed-build scripts are described in `n5native/README.md`. On 21 November 2026, `leanchecker -v --fresh
N5Native.FullR1.N5` replayed that module's import tree, including the 600 cell modules and the theorems `n5` and
`n5_unique`, through the kernel on one machine (exit 0, about 6 hours 38 minutes, peak 11.00 GiB). The replay
accepts each `native_decide` step as an auxiliary axiom and does not re-execute the compiled checks; see
`n5native/results/lean4checker.txt`. On 22 November 2026, `leanchecker -v --fresh N5Native.Optimal`
replayed the optimality module and its import tree (the cell modules, `n5`, `n5_unique`, `n5_no_packing_below`,
`n5_optimal`, `n5_nonempty_iff`, `n5_hRed`) on a second machine, an ARM64 Linux host (exit 0, about 2 hours
5 minutes, peak 17.59 GiB), with the same treatment of `native_decide`; the log excerpt is
`n5native/results/lean4checker_optimal_spark.log`.

**Level 3 — a sample, under an hour.** Build a few cell modules on their own, for example

```bash
bash scripts/restore_n5.sh
cd lean && lake build N5Native.RootData N5Native.FullR1.C118
```

(`C118`, 14 cells, took about 16 CPU-minutes in our run and 15 minutes when rebuilt in this repository on November
21, 2026; `n5native/results/cells.csv` lists every module.)

Each cell module ends in theorems `ok_i : genAndChk c_i = true := by native_decide`; a cell that failed would stop
the build with "native_decide evaluated that the proposition … is false".

**Scope.** The statements use the definitions of `lean/SphereTriangles/Basic.lean` (`N5Pilot/SP/Basic.lean`
imports them). The shrinking argument and the step from uniqueness to optimality use only the standard axioms;
see `n5native/README.md`.

Earlier routes to N = 5 (a Python far search with a known soundness bug, and a compiled certificate checker) were
removed; see [`docs/HISTORY.md`](docs/HISTORY.md).
