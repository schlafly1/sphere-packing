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
   It trusts the compiler and adds the axiom `Lean.ofReduceBool`. The default build does not use it. The few
   files that do are in the separate library `Experimental` (last section).

A theorem can also carry a *hypothesis*. For example, the main N = 5 bound in `SphereTriangles/Theorem.lean`
takes `hRed : GlobalToLocalReduction` as an argument. `#print axioms` does not list hypotheses, so the table
below says which results are conditional.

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

**Expected time.** `lake exe cache get` is limited by your network (minutes). On our 8-core build machine,
`lake build` rebuilt 150 of the project's modules in about 8 minutes of wall time (about 19 CPU-minutes). A
build from scratch on a laptop should take well under an hour.

**What success looks like.** `lake build` ends with

```
Build completed successfully (9121 jobs).
```

(the job count can differ slightly). The log also has linter warnings (unused variables, deprecated tactic
names). Warnings are not errors. `Challenge.lean` and `ChallengeNGon.lean` give warnings that declarations use
`sorry`: they hold the theorem *statements* for the Comparator tool, with `sorry` on purpose;
`Solution.lean` and `SolutionNGon.lean` prove the same statements.

**Axiom check.** `docs/print_axioms.sh` prints one line per theorem, for example

```
'SphereTriangles.n3_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
```

and ends with

```
AXIOM CHECK OK: 138 theorems, each uses at most propext, Classical.choice, Quot.sound
```

It exits with an error if any listed theorem uses another axiom (for example `Lean.ofReduceBool` from
`native_decide`, or `sorryAx` from `sorry`). The script runs Lean twice, because `N5Far` (below) carries its own
copy of the basic definitions and cannot be imported in the same file as `SphereTriangles`.

**Greps.** From the repository root:

```bash
cd lean
# native_decide in the default build: expect no output
grep -rn native_decide SphereTriangles RP2 NGonN3 PentagonN3 N5Pilot N5Far \
  Solution.lean SolutionNGon.lean NGonN3.lean PentagonN3.lean
# sorry/admit in the default build outside comments: expect no output
grep -rnw -E 'sorry|admit' SphereTriangles RP2 NGonN3 PentagonN3 N5Pilot N5Far \
  Solution.lean SolutionNGon.lean NGonN3.lean PentagonN3.lean | grep -v -E ':\s*(--|/-|\*)|zero `sorry`'
# axiom declarations: expect no output
grep -rn -E '^\s*axiom ' SphereTriangles RP2 NGonN3 PentagonN3 N5Pilot N5Far
```

## Main results

Status key:

- **unconditional**: a Lean theorem with no extra hypothesis, standard axioms only.
- **modulo hRed**: a Lean theorem that assumes `hRed : GlobalToLocalReduction`, a statement backed by a Python
  interval search (`results/n5/`), not by Lean.
- **modulo compiled run**: see the N = 5 section.
- **numerical**: a floating-point or interval computation, not Lean.
- **paper only**: a written proof, not Lean.

Names are in the namespace `SphereTriangles` unless shown otherwise.

| Result | Lean name | Status |
|---|---|---|
| N = 2 triangles: edge cosine ≥ −1/2, opposite hemispheres | `equilateral_edge_cos_ge_neg_half`, `n2_hemispheres_disjoint_iff`, `n2_triangles_hemispheres` | unconditional |
| N = 3 triangles: θ ≤ 120°, attained | `n3_packing_cos_edge_ge`, `n3_n4_sharp_bound` | unconditional |
| N = 3 triangles: exactly two classes (I, II) | `n3_classification`, `classI_not_map_classII` | unconditional |
| N = 4 triangles: θ ≤ 120°, the tetrahedron, unique | `n4_packing_cos_edge_ge`, `n4_uniqueness` | unconditional |
| N = 5 triangles: the K₂,₃ packing exists at cos θ = −1/7 | `n5_existence_at_optimal_angle` | unconditional |
| N = 5 triangles: nothing better, and unique | `n5_sharp_upper_bound`, `n5_uniqueness_at_optimal_angle`, `n5_equilateral_spherical_triangles_sharp_bound` | modulo hRed |
| N = 5 triangles: an accepted certificate tree implies the far-search claim | `N5Far.farSearchClaimRoot_of_chk` | unconditional (the run itself: modulo compiled run, see below) |
| N = 5 triangles: local uniqueness near the optimum | `local_uniqueness_from_positivstellensatz` | unconditional (about a small cube) |
| N = 6 triangles: D₃ local certificate | — | numerical |
| N = 7 triangles: octahedron minus a face | — | conjecture |
| N = 8 triangles: θ ≤ 90°, octants; every optimum is a twisted octahedron; not unique | `N8.n8_sharp_bound`, `N8.n8_classification`, `N8.n8_not_unique`, `N8.n8_corner_to_corner_octahedron` | unconditional |
| N = 19 triangles: a packing with θ > 72°, so the icosahedron minus a face is not optimal | `N19.n19_exists` | unconditional |
| N = 2 squares | `SquaresN2.n2_squares_antipodal`, `SquaresN2.n2_squares_attained` | unconditional |
| N = 3 squares: cos²R ≥ 1/7, the right prism, with forced spins | `SquaresN3.n3_squares_bound`, `n3_squares_attained`, `n3_squares_equality_centres`, `n3_squares_forced_axis` | unconditional |
| N = 4 squares: R* = arctan √(1+√5) within 0.01 | — | numerical (interval search) |
| N = 5 squares: cos²R ≥ 1/3, cube minus a face | `SquaresN5.n5_squares_bound`, `n5_squares_attained`, `n5_squares_sharp` | unconditional; uniqueness paper only |
| N = 6 squares: the cube, unique | `SquaresN6.n6_squares_bound`, `n6_squares_attained`, `n6_squares_cube`, `n6_squares_unique` | unconditional |
| Three regular n-gons, any n ≥ 3: bound, attainment, classes | `NGonN3.n3_ngon_packing_theorem`, `NGonN3.ngon_bound`, `ngon_attained`, `ngon_even_unique`, `ngon_odd_two_classes` | unconditional |
| Three regular pentagons: R* = arctan 2, two classes | `PentagonN3.n3_regular_pentagon_sharp`, `PentagonN3.n3_equality_classification` | unconditional |
| RP², N = 1, 2, 3, 4, 10: sharp bounds; N = 2, 3 classifications; N = 4 octahedron | `RP2.rp2_n1`, `RP2.rp2_n2_sharp_bound`, `RP2.rp2_n2_classification`, `RP2.rp2_n3_sharp_bound`, `RP2.rp2_n3_classification`, `RP2.rp2_n4_sharp_bound`, `RP2.rp2_n4_octahedron`, `RP2.rp2_n10_sharp_bound` | unconditional |

The full list of 138 checked names is in `docs/print_axioms.sh`. More detail per theorem is in
[`docs/LEAN.md`](docs/LEAN.md).

## N = 5: what does the reader have to do?

The N = 5 upper bound and uniqueness rest on a large computer search. Lean checks the search in two parts: a
small *proof* that a check function is correct, and a large *run* of that check function on the search's
certificate. You can verify at three levels.

**Status today (November 18, 2026): the run is in progress (about 80% of units done, 0 failures). We do not yet
claim the N = 5 theorem from it.** Until the run finishes and assembles, the N = 5 bound and uniqueness are
"modulo hRed" as in the table above.

**Level 1 — minutes, part of `lake build`.** The kernel checks
`N5Far.farSearchClaimRoot_of_chk : chk T = true → FarSearchClaimRoot`: if the check function `chk` accepts a
certificate tree `T`, the far-search claim holds (every N = 5 packing at θ* lies in a small collar around the
optimum). Nothing to do beyond `lake build`; `docs/print_axioms.sh` shows it uses only the standard axioms.
The remaining step, from `FarSearchClaimRoot` to "every optimal packing is congruent to the K₂,₃ packing"
(`n5_of_chk` in `n5far/N5FarFinal.lean`, through `N5Pilot.AC.n5_from_far_root`), is proved in the separate
N5Pilot project. That project is about 800 Lean modules (54 MB, mostly generated local certificates; one part
needs about 14.5 GB of RAM) and is not in this repository yet. Only the 37 N5Pilot modules that Level 1 needs
are in `lean/N5Pilot/`.

**Level 2 — the full run, about 150 to 850 core-days.** This checks that `chk T = true` for the actual tree.

1. Download the certificate data: 36,415 units, about 522 GiB as `.xz` files (7 to 10 TB uncompressed; the
   checker streams them and never stores them uncompressed). *Where it will be hosted (GitHub release, Zenodo,
   or a NAS) is not decided yet.*
2. Build the checker: `cd lean/n5check && lake build`. The binary is `lean/n5check/.lake/build/bin/n5check`. It
   is compiled from the same Lean definitions (`lean/N5Far/Comp.lean`) that Level 1 is about. Our build of it
   has SHA-256 `0f647f8f8eb89364353552dcbc393459dc6a84fae9cfffa95dd94336e8408cad`, the same binary as in our run.
3. Run it on every unit. One unit: `xz -dc UNIT.cert.xz | n5check --maxfix 10` prints one JSON line with
   `"ok":true`. To run a directory: put `n5far/dist/run_n5check.py` next to the binary and run
   `python3 run_n5check.py run --certs CERT_DIR -j JOBS` (resumable; `status` reports progress).
   To use several machines, give each one a disjoint subset of the units; collect all `out/` directories.
4. Assemble: `python3 n5far/dist/assemble.py UNITS_JSON_DIR OUT_DIR [OUT_DIR ...]`. It checks that every unit
   was accepted and that the units fit together into one tree rooted at Lean's root box. Success is exit code
   0 and a report with `"units_expected": 36415`, and `"missing"`, `"not_ok"`, `"unreached"`, and
   `"shape_errors"` all `0`. `UNITS_JSON_DIR` is the unit metadata (`*.json`, about 39 MiB) that comes with the
   certificate download.

**Cost.** The search that produced the certificates took 571.5 core-hours. The checker is slower: on our
hosts, which were also running other jobs, a unit took 24 to 57 times its search time (wall time); on a less
loaded machine, 7.6 times. Measured so far: 108.6 core-days of wall time for about 29,000 units. At those
rates the whole run is about 850 core-days on loaded machines, or about 180 core-days on quiet ones.

**Trust.** Level 2 has the trust level of `native_decide`: it trusts the Lean compiler and its big-number
library (GMP), the certificate reader in `lean/n5check/N5Check.lean` (which turns certificate text into Lean
trees, splits failing leaves, and reports where subtrees attach), and `assemble.py` (which checks that the
pieces form the whole tree). It does not trust the original C++ search.

**Level 3 — spot check, about 1 hour.** Re-check random pieces with the Lean *kernel*, independently of the
compiled run:

```bash
n5far/spot/spot_check.sh CERT_DIR 6 20      # 6 random units, 20 kernel theorems each
```

Each piece becomes a theorem `chkWith … = true := by decide +kernel` that the kernel evaluates itself. The
script ends with `SPOT_DONE units=6 rejected=0` on success. Some pieces need up to 12 GB of RAM. Our own spot
check used 40 random units and 1,545 pieces. It took 6.9 hours on one core, and the kernel rejected none
(`n5far/spot/results.txt`; seven pieces first hit Lean's default time limit and passed when rerun without
it). A spot check does not prove the theorem. It tests that the compiled run and the kernel agree.

Sources: `lean/N5Far/` (the checker and its proofs), `lean/N5Pilot/` (definitions), `lean/n5check/` (the
compiled checker), `n5far/` (design notes `DESIGN.md`, driver, assembly, spot check).

## The `Experimental` library

`lean/Experimental/` holds pilot and toy files that use `native_decide`: the first attempts to load search
data into Lean (`Experimental/Certs/`, `EtaTest/`, `TableRows`, `CTDecode`), the toy AC-3 example
(`AC3Example`), and a smoke test for `FarEtaCert` (`FarEtaCertExample`). It is not built by `lake build` and
nothing in the default build imports it. None of the results above depend on it. To build it anyway:

```bash
cd lean && lake build Experimental
```

Its theorems depend on the extra axiom `Lean.ofReduceBool`.
