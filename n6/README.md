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
| `../lean-n6/` | the Lean project: statement, proofs, certificate replay (on `main`; developed on branches wip-lean-n6 and wip-n6-writeup) |
| `manuscript/` | the paper (LaTeX source and PDF) |
| `audit/` | `#print axioms` file and its output (Dec 14, 2026, from the built tree) |
| `checksums/` | SHA-256 of every input: `SHA256SUMS` (main artifacts), `campaign_inputs.sha256` (all 57,778 files read by realfp's campaign generator), `tab_jobs.sha256`, `fine_jobs.sha256`, `local25_arb_tree.sha256`, `wleaf_task_trees.sha256` |
| `global/` | global problem `n6.problem`, `n6_best.json`, `CONVENTIONS.md` with its checks, producer sources (`producer-src/`: `gen_problem.py`, `n6prod*.c`, `mkchunk.py`, self-checks), the compressed table inputs (`data/`), and the bulk-run summary and manifests (`bulk/`: `SUMMARY.json`, `MANIFESTS.txt`, 187 shard manifests, cap-root and near-root manifests) |
| `local/wleaf/` | local collar certificate: problem generator (`gen_local.py`, `wexpr.py`, `run_gen.py`), task export, C producer `wprod.c`, build script `mk.sh`, run scripts, assembler, `provenance.json` (each task's producer version and flags), check log |
| `local/local25/` | arb local computation: `exact.py` (θ* to about 70 digits), `frames.py`, `psatz.py` (center multiplier; the source for `lean-n6/scripts/b5gen.py`), branch and bound `local_bnb.py`, `run_local.py`, and the independent verifier `verify2/verify_tree2.py` |
| `local/data/` | **the local certificate** `local25w.hex.xz` (18,591,504 B) and **the arb local tree** `local25_arb_tree.tar.xz.part00..02` (42,490,880 B in 3 parts), with `SHA256SUMS` (compressed and decompressed) |
| `scripts/` | `unpack_local_cert.sh` (restore the exact hex Lean checks), `unpack_arb_tree.sh`, `regenerate_local_cert.sh` (rebuild the local certificate from scratch), `regenerate_campaign.sh` (rebuild the 2.9 GB campaign data byte for byte; driver `regen_campaign.py`), `verify_campaign_inputs.sh`, and `fetch_assets.sh` / `pack_release_assets.sh` (optional data release) |

### What is in git, and what is regenerated

The local certificate (78,304,248 B, sha256 `1bd88fa23785fe9a17302c1a961930f5a0616cc4b27ed5cd4f13e839993ee88c`)
and the arb local tree (2,052 files, 57,569,280 B as a tar) are committed in `local/data/` as xz streams, with the tree
split into parts under 20 MB. `scripts/unpack_local_cert.sh` and `scripts/unpack_arb_tree.sh` restore them and
check every sha256. They need only Python 3's `lzma` module, not the `xz` tool.

The table inputs are committed in `global/data/` as xz streams, listed in `global/data/SHA256SUMS`:

| file | stored size | content |
|---|---|---|
| `tab_d2.table.xz` | 5,693,988 B | coarse pair table, 23,043,863 B (body sha256 `9c8719bd…`) |
| `tab_fine_v2.refine.xz` | 7,072,428 B | refinement table, 31,297,697 B (body sha256 `42be4b53…`) |
| `tabjobs.tar.xz` | 289,552 B | the 50 table job files (`checksums/tab_jobs.sha256`) |
| `finejobs.tar.xz` | 123,000 B | the 66 fine job files (`checksums/fine_jobs.sha256`) |
| `fine_proto_overlay.txt` | 0.2 MB | the 4,802 provisional fine-table values used to search the 12 fine tops (producer guidance only, see below) |

The **global campaign data** (2,909,688,890 B, 57,778 files, listed in `checksums/campaign_inputs.sha256`) are not
stored. `scripts/regenerate_campaign.sh` rebuilds them **byte for byte** from this folder and realfp, in about
22 CPU hours (see "Regenerating the certificates"). So hosting is optional. The proposed GitHub release `n6-data-v1`
(made by `scripts/pack_release_assets.sh`, read by `scripts/fetch_assets.sh`) would only be a convenience for
readers who would rather download 2.9 GB than compute it. It has not been created.

Soundness does not depend on the checksums. Every certificate is an *input* to a checker whose result Lean
uses, so a corrupted file makes the build fail; it cannot prove anything false. The checksums are there so that
you rebuild exactly what we built.

## Replicating the Lean proof

Requirements: Linux x86-64 (with FMA), gcc, git, Python 3 with numpy and mpmath, 16 GB of RAM, and about 25 GB of free disk:
2.8 GB of generated campaign sources, 5.6 GB of oleans and 6.0 GB of generated C under the build trees of `lean-n6/` and realfp, plus
Mathlib. Times below are for a 4-vCPU, 15 GB cloud machine with no GPU.

1. **Toolchain.** Install elan (https://github.com/leanprover/elan). `lean-n6/lean-toolchain` selects
   `leanprover/lean4:v4.37.1`.

2. **Sources.**
   ```sh
   git clone https://github.com/schlafly1/sphere-packing && cd sphere-packing
   # main contains lean-n6/ and n6/
   cd lean-n6
   lake exe cache get                 # Mathlib v4.37.1 (58f6e1a) oleans
   ```
   `lakefile.lean` and `lake-manifest.json` pin realfp (https://github.com/schlafly1/realfp) at
   **1b64833b963930885e87bb22260ec4bb9a867495**, subdirectory `RealFPMathlib`. realfp PR #7, which removed the N=6
   modules from realfp, was merged into realfp `main` on December 31, 2026 as `9aeae34`, so 1b64833 is reachable from
   realfp `main`. This repository received those modules in `lean-n6/` through sphere-packing PR #10, merged as `bd69217`.
   Lake checks realfp out under `.lake/packages/realfp_mathlib`.

3. **Campaign data.**
   ```sh
   sh ../n6/scripts/regenerate_campaign.sh DATA_DIR -j 8   # about 22 CPU hours; checks every sha256
   ```
   This gives `DATA_DIR/bulk/` (campaign data) and `DATA_DIR/tables/` (`tab_d2.table`, `tab_fine_v2.refine`,
   `tabjobs/`, `finejobs/`). Use an absolute path for `DATA_DIR`. To try it first, `--sample 6` reruns 6 random jobs
   per stage (one cap root) in about 20 minutes, and `--stage tables` alone takes seconds. `--shards A:B` limits the
   bulk stage to shards A..B-1, so the work can be split across machines. If a data release exists,
   `sh ../n6/scripts/fetch_assets.sh DATA_DIR` gives the same two directories.

4. **Generate the campaign modules.** These are gitignored in `lean-n6/`. The generators, formerly realfp's `grid/n6/`,
   are in this repository, `n6/realfp/`, and write into `lean-n6/`. Run from `lean-n6/` (`.` is the output directory;
   `gen_ndfull.py` finds realfp's generic `grid/gen_nd.py` in `.lake/packages/realfp_mathlib/`):
   ```sh
   python3 ../n6/realfp/gen_tabcert.py  DATA_DIR/tables/tab_d2.table       DATA_DIR/tables/tabjobs  .   # TabGen, 53 files
   python3 ../n6/realfp/gen_finecert.py DATA_DIR/tables/tab_fine_v2.refine DATA_DIR/tables/finejobs .   # FineGen, 69 files
   python3 ../n6/realfp/gen_ndfull.py --bulk DATA_DIR/bulk                                              # NDGen, 1,413 modules, about 30 s, 1 GB RAM
   ```
   `gen_ndfull.py` needs the regenerated campaign from step 3 (or data from `fetch_assets.sh`); the campaign data are
   not stored in git. Without them, it stops with a `FileNotFoundError` at `pass0/cuts.roots`.

   Each generator stops on any SHA-256 mismatch: the table format sha `9c8719bd…`, the refinement body sha
   `42be4b53…`, and every manifest, root list and chunk. The job files are committed (`global/data/`). They can also be rebuilt
   with `n6/realfp/tab.py jobs` and `n6/realfp/fine_jobs.py` (formerly realfp `grid/n6/`; see the archived `realfp-notes/docs/N6-tabcert.md`). This needs realfp's `realfp-grid` binary, and byte identity of rebuilt job files has not been tested.

5. **Local certificate.**
   ```sh
   sh scripts/fetch_local25w.sh   # decompresses ../n6/local/data/local25w.hex.xz to certs/local25w.hex, checks sha256
   ```

6. **Build.**
   ```sh
   LEAN_NUM_THREADS=2 lake build N6        # the whole proof
   lake build N6Axioms                     # axiom audit (#print axioms for about 60 theorems)
   ```
   `scripts/lbuild.sh` wraps `lake build` with a 9 GB per-process memory watchdog; it runs in `lean-n6/`. Approximate times: the campaign library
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

The producers deliberately use realfp 10a6f77 to reproduce the recorded campaign and certificate data, while
`lean-n6/` pins 1b64833.

* **Global campaign.** `sh n6/scripts/regenerate_campaign.sh WORK -j N` (driver `scripts/regen_campaign.py`) clones
  realfp at 10a6f77, builds `n6prod`, `n6prod_near` and `n6prod_fine` from `global/producer-src/`, and reruns the
  campaign in its original order with its original parameters. Every output is compared with
  `checksums/campaign_inputs.sha256`, and the script ends with `verify_campaign_inputs.sh`. The stages and their costs
  (measured Dec 14, 2026 on an 8-vCPU x86-64 box, gcc 14.2.0, at nice 19):

  | stage | what | cost |
  |---|---|---|
  | problem | checks `global/n6.problem` (sha256 `2e4c4f99…`, emitted by Lean; identical to realfp's former `grid/n6/n6.problem`, which is also compared when the realfp clone has it) and derives the 2.5° problem | seconds |
  | tables | unpacks and checks `global/data/`, builds the dense float64 tables the producers read | seconds |
  | bulk | pass 0 (`n6prod --top 20 --depth 0` on box0, then `mkchunk.py`), then 187 shards of 250 roots, node cap 10^7 | pass 0: 235 s; shards: 635,114,394 nodes, about 13.7 CPU h |
  | cap | the 5 capped roots without a cap | 71,244,489 nodes, about 1.5 CPU h (root 13283: 850 s) |
  | near | tops (`n6prod_near --subtop 14`) below the 5 near roots and the 11 hard subroots, then 5,924 leaves | 94.8 M nodes, about 2.4 CPU h |
  | fine | 12 fine tops (`n6prod_fine --subtop 12`), v2 reruns of the fine-using job records of tops 3 and 11, then 4,878 leaves | 103.8 M nodes, about 4.3 CPU h |

  Total: about 22 CPU hours, about 3 hours of wall time with 8 parallel jobs, and about 4 GB of disk.

  *Why the output is identical.* The producers are single threaded, use realfp's directed-rounding interval
  kernels (CORE-MATH, `-ffp-contract=off`), and use no random numbers. The clock only feeds the `secs` statistic,
  which is not in any chunk. The binaries the script builds are byte-identical to the ones the campaign used.
  Three things are taken from the repository rather than recomputed:
  1. The 187 shard `manifest.json` files. They record wall-clock times. `gen_ndfull.py` checks them by sha256, and
     each one's `manifest_txt_sha256` is checked against the regenerated `manifest.txt`.
  2. The shape of the near and fine stages: which subroots needed a second top, and which leaves went to the fine
     stage. This is read from the committed manifests instead of being re-derived from the original capped attempts.
     The content of every chunk is recomputed.
  3. The search table for the 12 fine tops. It differed from v2 in 4,802 cells, which were later lowered and
     recertified. `global/data/fine_proto_overlay.txt` restores those cells for the top search only. Every record
     is still checked by Lean against v2.

  The pair and refinement tables come from the numpy rig computation. They are committed inputs, not recomputed,
  and Lean certifies every cell.

  *Tested so far* (from a fresh clone):
  - pass 0: both files identical;
  - bulk: 6 random roots, plus 2 complete shards with matching `manifest.txt` sha256;
  - cap: root 13283;
  - near: `stage2_roots.txt`, all 16 top chunks and 46 random leaves;
  - fine: all 12 top chunks and 46 random leaves.

  Every file was byte-identical. Byte identity has been tested only on x86-64 with gcc 14.2.0, and the build uses
  `-mfma`. If another platform gives a different file, the Lean generators stop at the sha256 check.

  The original drivers and finalizers in `global/bulk/` were written for the build machine. They find its producer
  tree through `N6PROTO` (layout `N6PROTO/producer/{src,data,bulk}`) and realfp through `REALFP`.
* **Local collar certificate.** From a fresh clone, run
  ```sh
  sh n6/scripts/regenerate_local_cert.sh WORK_DIR -j 4
  ```
  This does the following:
  - unpacks the arb tree;
  - clones realfp at 10a6f77 into `WORK_DIR/realfp` and builds realfp's C kernels and the producer `wprod`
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
