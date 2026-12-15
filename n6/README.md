# N=6: six congruent equilateral triangles on the sphere: proof write-up and replication

Copyright (c) 2026 Roger Schlafly. Apache-2.0 (see the repository LICENSE).

**Theorem.** Six congruent equilateral spherical triangles with pairwise disjoint interiors have interior angle
at most θ* ≈ 96.0002279457552°. Equality holds only for the D3 antiprism q*(6), up to isometry and relabeling.
The theorem is formalized in Lean 4 in [`../lean-n6`](../lean-n6) as `N6.n6_main`, `N6.n6_nonempty_iff` and
`N6.n6_angle` (file `lean-n6/N6/Statement.lean`). The Lean sources contain no `sorry`. The axioms are
`propext`, `Classical.choice` and `Quot.sound`, plus 823 `native_decide` axioms.

* Manuscript: [`manuscript/n6-triangles.tex`](manuscript/n6-triangles.tex), [`manuscript/n6-triangles.pdf`](manuscript/n6-triangles.pdf)
* Axiom output: [`audit/print_axioms_output.txt`](audit/print_axioms_output.txt), produced by [`audit/Axioms3.lean`](audit/Axioms3.lean)

## What is where

| path | content |
|---|---|
| `../lean-n6/` | the Lean project: statement, proofs, certificate replay (commit 729c3db on branch wip-lean-n6) |
| `manuscript/` | the paper (LaTeX source and PDF) |
| `audit/` | `#print axioms` file and its output (Dec 14, 2026, from the built tree) |
| `checksums/` | SHA-256 of every input: `SHA256SUMS` (main artifacts), `campaign_inputs.sha256` (all 57,778 files read by realfp's campaign generator), `tab_jobs.sha256`, `fine_jobs.sha256`, `local25_arb_tree.sha256`, `wleaf_task_trees.sha256` |
| `global/` | global problem `n6.problem`, `n6_best.json`, `CONVENTIONS.md` with its checks, producer sources (`producer-src/`: `gen_problem.py`, `n6prod*.c`, `mkchunk.py`, self-checks), and the bulk-run summary and manifests (`bulk/`: `SUMMARY.json`, `MANIFESTS.txt`, 187 shard manifests, cap-root and near-root manifests) |
| `local/wleaf/` | local collar certificate: problem generator (`gen_local.py`, `wexpr.py`, `run_gen.py`), task export, C producer `wprod.c`, build script `mk.sh`, run scripts, assembler, `provenance.json` (each task's producer version and flags), check log |
| `local/local25/` | arb local computation: `exact.py` (θ* to about 70 digits), `frames.py`, `psatz.py` (center multiplier; the source for `lean-n6/scripts/b5gen.py`), branch and bound `local_bnb.py`, `run_local.py`, and the independent verifier `verify2/verify_tree2.py` |
| `local/data/` | **the local certificate** `local25w.hex.xz` (18,591,504 B) and **the arb local tree** `local25_arb_tree.tar.xz.part00..02` (42,490,880 B in 3 parts), with `SHA256SUMS` (compressed and decompressed) |
| `scripts/` | `unpack_local_cert.sh` (restore the exact hex Lean checks), `unpack_arb_tree.sh`, `regenerate_local_cert.sh` (rebuild the local certificate from scratch), `fetch_assets.sh` (download and verify the hosted campaign data), `pack_release_assets.sh`, `verify_campaign_inputs.sh` |

### In git (compressed), and what still needs hosting

The local certificate (78,304,248 B, sha256 `1bd88fa23785fe9a17302c1a961930f5a0616cc4b27ed5cd4f13e839993ee88c`)
and the arb local tree (2,052 files, 57,569,280 B as a tar) are committed in `local/data/` as xz streams, with the tree
split into parts under 20 MB. `scripts/unpack_local_cert.sh` and `scripts/unpack_arb_tree.sh` restore them and
check every sha256. They need only Python 3's `lzma` module, not the `xz` tool.

Only the **global campaign data** still need hosting:

| asset | size | sha256 / list |
|---|---|---|
| global campaign data (the `bulk/` files read by `gen_ndfull.py`) | 2,909,688,890 B, 57,778 files | `checksums/campaign_inputs.sha256` |
| `tab_d2.table` + 50 table job files | 23 MB + 16 MB | `SHA256SUMS`, `tab_jobs.sha256` |
| `tab_fine_v2.refine` + 66 fine job files | 31 MB + 16 MB | `SHA256SUMS`, `fine_jobs.sha256` |

**Proposed hosting (not yet created):** a GitHub release of this repository, tag `n6-data-v1`, with the assets
`n6-campaign-part1.tar`, `n6-campaign-part2.tar` (each under GitHub's 2 GiB per-asset limit), `n6-tables.tar` and
`ASSETS.sha256`. `scripts/pack_release_assets.sh` makes them, and `scripts/fetch_assets.sh` downloads them from
`https://github.com/schlafly1/sphere-packing/releases/download/n6-data-v1/` and checks every file against
`checksums/`. A Zenodo deposit would also work and would give a DOI. Until a release exists, these data are only on
the build machine.

Soundness does not depend on the checksums. Every certificate is an *input* to a checker whose result Lean
uses, so a corrupted file makes the build fail; it cannot prove anything false. The checksums are there so that
you rebuild exactly what we built.

## Replicating the Lean proof

Requirements: Linux x86-64, a C compiler, git, Python 3, curl, xz, 16 GB of RAM, and about 25 GB of free disk:
2.8 GB of generated campaign sources, 5.6 GB of oleans and 6.0 GB of generated C under realfp's build tree, plus
Mathlib. Times below are for a 4-vCPU, 15 GB cloud machine with no GPU.

1. **Toolchain.** Install elan (https://github.com/leanprover/elan). `lean-n6/lean-toolchain` selects
   `leanprover/lean4:v4.36.0`.

2. **Sources.**
   ```sh
   git clone https://github.com/schlafly1/sphere-packing && cd sphere-packing
   git checkout wip-n6-writeup        # contains wip-lean-n6 at 729c3db
   cd lean-n6
   lake exe cache get                 # Mathlib v4.36.0 (fc4f59e) oleans
   ```
   `lakefile.lean` and `lake-manifest.json` pin realfp (https://github.com/schlafly1/realfp) at
   **c437938d247818013cb9f352789774e637c6beb5** (branch `wip-wleaf`, not merged to realfp main), subdirectory
   `RealFPMathlib`. Lake checks it out under `.lake/packages/realfp_mathlib`.

3. **Hosted data.**
   ```sh
   sh ../n6/scripts/fetch_assets.sh DATA_DIR   # downloads, unpacks, checks every sha256
   ```
   This gives `DATA_DIR/bulk/` (campaign data) and `DATA_DIR/tables/` (`tab_d2.table`, `tab_fine_v2.refine`,
   `tabjobs/`, `finejobs/`). Use an absolute path for `DATA_DIR`.

4. **Generate realfp's campaign modules.** These are gitignored in realfp. Run from the realfp checkout:
   ```sh
   cd .lake/packages/realfp_mathlib
   python3 grid/n6/gen_tabcert.py  DATA_DIR/tables/tab_d2.table       DATA_DIR/tables/tabjobs  RealFPMathlib   # TabGen, 53 files
   python3 grid/n6/gen_finecert.py DATA_DIR/tables/tab_fine_v2.refine DATA_DIR/tables/finejobs RealFPMathlib   # FineGen, 69 files
   python3 grid/n6/gen_ndfull.py --bulk DATA_DIR/bulk                                                         # NDGen, 1,413 modules, about 30 s, 1 GB RAM
   cd ../../..
   ```
   Each generator stops on any SHA-256 mismatch: the table format sha `9c8719bd…`, the refinement body sha
   `42be4b53…`, and every manifest, root list and chunk. You can regenerate the job files instead of downloading
   them, with `grid/n6/tab.py jobs` and `grid/n6/fine_jobs.py` (see realfp's `docs/N6-tabcert.md` and
   `docs/N6-fine.md`). This needs realfp's `realfp-grid` binary.

5. **Local certificate.**
   ```sh
   sh ../n6/scripts/unpack_local_cert.sh                                   # restores n6/local/data/local25w.hex, checks sha256
   LOCAL25W_SRC=../n6/local/data/local25w.hex sh scripts/fetch_local25w.sh  # copies it to certs/local25w.hex, checks sha256 again
   ```

6. **Build.**
   ```sh
   LEAN_NUM_THREADS=2 lake build N6        # the whole proof
   lake build N6Axioms                     # axiom audit (#print axioms for about 60 theorems)
   ```
   `scripts/lbuild.sh` wraps `lake build` with a 9 GB per-process memory watchdog. Its first line does
   `cd /var/tmp/n6lean`; change that to your checkout. Approximate times: the campaign library
   `RealFPGridN6NDFull` takes 69 min at 2 threads (3.9 GB peak per process); the table and refinement
   certificates take about 10 min; `N6.Local.Cert` (the `cert_ok` replay) takes about 29 min; the other N6 modules
   take a few minutes; and the realfp core, if not cached, takes a few more.

7. **Axioms.**
   ```sh
   lake env lean ../n6/audit/Axioms3.lean
   ```
   Expected: 826 axioms for each of `N6.n6_main`, `N6.n6_nonempty_iff` and `N6.n6_angle`. They are `propext`,
   `Classical.choice`, `Quot.sound`, and 823 axioms named `…._native.native_decide.ax_…`: 654 under
   `RealFPGridN6NDGen`, 67 under `RealFPGridN6FineGen`, 51 under `RealFPGridN6TabGen` and 51 under `N6`. No
   `sorryAx` appears. Compare with `audit/print_axioms_output.txt`. On a built tree this takes about 1 minute and
   3.5 GB of RAM.

## Regenerating the certificates (optional)

Lean checks the certificates, so you do not need to regenerate them to check the proof. To rebuild them from scratch:

* **Global campaign.** The problem is `global/n6.problem` (made by `global/producer-src/gen_problem.py`; conventions
  in `global/CONVENTIONS.md`). The producers are `global/producer-src/n6prod.c` (bulk), `n6prod_near.c` and
  `n6prod_fine.c` (near and fine roots), and `mkchunk.py` writes the chunks. Drivers and finalizers are in
  `global/bulk/`, and statistics are in `global/bulk/SUMMARY.json`. Pass 0 has 1,161,395 jobs and leaves 46,572
  roots. The bulk stage used 635,114,394 nodes and 13.7 CPU hours. The 5 cap reruns used 71,244,489 nodes, for a
  total of 706,358,883. The 5 near roots went through fine chains. These scripts were written for the build machine.
  They find its producer working tree through the environment variable `N6PROTO`, with the layout
  `N6PROTO/producer/{src,data,bulk}`, and a realfp checkout through `REALFP`.
* **Local collar certificate.** From a fresh clone, run
  ```sh
  sh n6/scripts/regenerate_local_cert.sh WORK_DIR -j 4
  ```
  This does the following:
  - unpacks the arb tree;
  - clones realfp at c437938 into `WORK_DIR/realfp` and builds realfp's C kernels and the producer `wprod`
    (needs gcc, git and the Lean v4.36.0 toolchain for `lean.h`);
  - regenerates `local25w.problem` and checks its sha256 (`847257a4…`);
  - exports the 1,024 tasks;
  - produces the 10 Stage-1 slabs and all task trees with `wprod` (v4) in parallel. Task 868 gets
    `--fdepth 26 --slabsearch 24 --active 48`, and rejected tasks are retried with stronger flags;
  - assembles `WORK_DIR/final/local25w.hex` and checks the whole tree with `rfg_check_w`.

  Options: `--upto problem`, `--tasks "736 942"`. Expect about 2 h of producing with 5 workers (task 935, the
  center, alone took about 74 min) and 25 min for the final check. **The regenerated hex will differ bit for bit
  from the committed certificate**, which mixes producer versions v1, v3 and v4 (see `local/wleaf/provenance.json`).
  It must still be accepted by the checker. The exact hex that Lean checks is the committed one, restored by
  `scripts/unpack_local_cert.sh`. Background: `local/wleaf/FINAL_README.md`.
* **arb local tree.** Use `local/local25/run_local.py` (Python with numpy, scipy, mpmath and python-flint); see
  `local/local25/README.md`.

## Trust base (summary)

* **Kernel-checked:** all geometry, the gauge reduction, the atom semantics, the checker soundness theorems,
  Krawczyk soundness, the Taylor and multiplier argument at the center, shrinking, and the assembly.
* **`native_decide` (823 checks):** these also trust the Lean compiler, the C compiler, realfp's C interval
  kernels (directed rounding, CORE-MATH transcendental functions), the C tape walkers `grid_x.c` and
  `grid_w.c` (through `implemented_by`), libm, and IEEE 754 hardware.
* **Not trusted:** the producers, generators, arb runs and Python verifiers. They only produced the certificates.
