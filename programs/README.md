# Verification programs

These are the scripts that produce the computer-assisted statements cited by the manuscripts. Unrelated experiments from the development tree are not included.

Dependencies: NumPy **2.4.1** (the \(N=4\) chain check fails on NumPy 1.26 by one unit in the last place), mpmath, sympy, and python-flint. See `requirements.txt` and `environment.yml`.

```bash
pip install -r programs/requirements.txt
```

## Quick checks

Run from the repository root.

```bash
python3 programs/n5/n5_exact_verify.py
python3 programs/squares/n4_upper_exact.py
python3 programs/squares/n4_verify_chain.py results/squares
python3 programs/n5/n5_local.py
python3 programs/n5/n5_far.py --angles 104.0 --max-sec 120 --workers 2 --out /tmp/n5_far_104.json
```

Expected endings:

- `n5_exact_verify.py` prints `OVERALL: PASS` (exact \(\mathbb{Q}(\sqrt{3})\) signs, then a 100-digit flint check).
- `n4_upper_exact.py` prints `PACKING AT R* VERIFIED (exact)`.
- `n4_verify_chain.py` prints `CHAIN OK` on NumPy 2.4.1. It checks partitions and survivor nesting. It does not replay geometric kills.
- `n5_local.py` prints a collar bridge with 0 survivors outside \([-2.65^\circ,2.65^\circ]^{12}\) and a certified Positivstellensatz on the \(3^\circ\) cube. A rerun here took well under a minute and reported the bridge in \(0.66\) seconds. The script writes `programs/n5/results/n5_local.json` because it does not live in a directory named `python`.
- The \(104^\circ\) far run is a smoke test, not the proof. A rerun here with `--workers 2` finished with \(1{,}167\) boxes, \(0\) survivors, and `search_s` \(8.76\). The archived log's \(104^\circ\) row is \(1{,}255\) boxes and `search_s` \(0.44\) on 24 workers. The `method` string written by the shipped script is shorter than the `method` string stored in `results/n5/n5_far.json`. The log is the record cited by the manuscript. This rerun shows that the shipped script still returns \(0\) survivors at \(104^\circ\); it does not reproduce the log's box count.

`programs/squares/n3_proof.py` checks the \(N=3\) square identities at 50 decimals and a Monte Carlo sample. It imports `sq.py`. Its status line claims spin uniqueness. That claim is the hand sketch, and it is not a Lean theorem. The script writes `n3_certificate.json` in the working directory.

## The \(N=5\) search that supplies `hRed`

`programs/n5/n5_far.py` accepts `--angles`, `--collar-deg`, `--max-sec`, `--workers`, `--cache-dir`, `--ckpt-dir`, and `--out`. It does **not** accept `--peel-collar`. Collar clipping is inside the solver. The peel statistics are the `collar_peel_theta_star` object already stored in `results/n5/n5_far.json`.

The published far run, which this repository does not repeat:

```bash
python3 programs/n5/n5_far.py \
  --angles 98.2132107017382 --collar-deg 6.0 \
  --max-sec 100000 --workers 24 \
  --out results/n5/n5_far_rerun.json
```

The archived log reports `search_s` \(19052.58\) on 24 workers, \(13{,}235{,}121\) boxes, \(0\) survivors, and \(55{,}129\) collar boxes. There is no per-leaf certificate. `n5_bnb.py`, `n5_stage.py`, and `n5_pair.py` are imported by `n5_far.py`.

`n5_exact_verify.py` and `n5_local.py` are the exact packing check and the spin bridge. Together with the far log they are the computational side of `GlobalToLocalReduction`. Lean does not read them.

## The \(N=4\) squares chain

Artifacts live in `results/squares/`. From `programs/squares/`:

```bash
python3 n4_bb_iv.py 0.01 28
SRC=n4_bb_iv_ckpt_eta0.01.json PASSNAME=tail MAXNODES=1e6 python3 n4_bb_iv_surv.py 0.01 28
SRC=n4_bb_iv_surv_eta0.01_tail.json PASSNAME=tail2 MAXNODES=3e6 python3 n4_bb_iv_surv.py 0.01 28
python3 n4_verify_chain.py ../../results/squares
python3 n4_upper_exact.py
```

The first three commands are the multi-day search (about 78 hours of wall time in the log). Only the last two are quick. `n4_bb.py`, `n4_far.py`, `n4_pair.py`, and `n4_exact.py` are imported by those programs. `lam_lp.npy` is the multiplier input for `n4_local_iv.py`.

The local collar, separate from the \(0.01\) theorem:

```bash
cd programs/squares
NOR=1 python3 n4_local_iv.py lam_lp.npy 0.45 1e30 n4_local_iv_out.json
```

The shipped certificate is `results/squares/n4_local_iv.json` (\(\rho_w=0.016169038107441098\)).

## Six triangles, local certificate only

`programs/n6/n6_local.py` is self-contained. It is not a global proof. The archived run took about \(1296\) seconds in its Stage 2. The script writes `n6_local_out.json` next to itself unless `N6_LOCAL_OUT` is set. The published log is `results/n6/n6_local.json`, and its `rigor_note` says the arithmetic is not interval arithmetic. The global search script is not included. `results/n6/n6_far.json` records that the candidate-angle search is incomplete.
