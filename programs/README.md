# Verification programs

These are the scripts that produce the computer-assisted statements cited by the manuscripts.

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
```

Expected endings:

- `n5_exact_verify.py` prints `OVERALL: PASS` (exact \(\mathbb{Q}(\sqrt{3})\) signs, then a 100-digit flint check).
- `n4_upper_exact.py` prints `PACKING AT R* VERIFIED (exact)`.
- `n4_verify_chain.py` prints `CHAIN OK` on NumPy 2.4.1. It checks partitions and survivor nesting. It does not replay geometric kills.
- `n5_local.py` prints a collar bridge with 0 survivors outside \([-2.65^\circ,2.65^\circ]^{12}\) and a certified Positivstellensatz on the \(3^\circ\) cube. A rerun here took well under a minute and reported the bridge in \(0.66\) seconds. The script writes `programs/n5/results/n5_local.json` because it does not live in a directory named `python`.

`programs/squares/n3_proof.py` checks the \(N=3\) square identities at 50 decimals and a Monte Carlo sample. It imports `sq.py`. Its uniqueness status line is the statement proved by `SquaresN3.n3_squares_forced_axis`. The script writes `n3_certificate.json` in the working directory.

## \(N=3\) saddles: contact completeness

```bash
python3 programs/n3_saddles/contact_completeness.py
```

Lean (`lean/SphereTriangles/N3Saddles.lean`) proves first-order stationarity of the two \(N=3\) saddles with a Farkas certificate on a listed set of contacts, but not that the list contains every tight contact. This script checks that exactly, from the vertex coordinates of `n3Saddle1Packing` and `n3Saddle2Packing`: all 54 vertex-edge pairs and all 27 edge-edge pairs, with zeros certified by reduction modulo the defining relations (a Groebner basis), not by floating point. It ends with `CONTACT COMPLETENESS: PASS` and exit status 0 in about 3 seconds; the recorded output is `programs/n3_saddles/contact_completeness.out`. See [`n3_saddles/README.md`](n3_saddles/README.md).

## \(N=5\)

`n5_exact_verify.py` and `n5_local.py` are the exact packing check and the spin bridge into the \(2.65^\circ\) cube. Lean does not read them. The global step of the \(N=5\) proof is now the Lean proof described in `n5native/README.md`. The Python far search `n5_far.py` (and `n5_bnb.py`, `n5_stage.py`, `n5_pair.py`), which was cited as the instance of `hRed`, was removed: one of its pruning cuts was unsound, so its archived run did not certify the far region. See `docs/HISTORY.md`.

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

## \(N=19\) triangles: the collar certificate

`programs/n19_local/` holds the local analysis of the best known \(N=19\) packing, the Arb interval certificate of
strict local optimality (`cert/run_cert.sh`, about 3 s, needs python-flint; ends with `ALL CHECKS PASSED`), the search
for competitors, and the generators of the Lean library `N19Opt` (`cert3`, `cert4`, `leanfeas`: the ε-bound;
`cert5`: localization; `cert6`: the Krawczyk and growth certificates behind `collar_unique`: every packing of the collar has
`u ≥ us`, and only `ws`, unique up to gauge, could reach `us`; `cert7`: the separating planes behind `collar_strict_max`:
`ws` is a packing, an isolated strict local maximum within the collar). See [`n19_local/README.md`](n19_local/README.md).

## Six triangles

`programs/n6/n6_local.py` is self-contained. It is not a global proof. The archived run took about \(1296\) seconds in its Stage 2. The script writes `n6_local_out.json` next to itself unless `N6_LOCAL_OUT` is set. The published log is `results/n6/n6_local.json`, and its `rigor_note` says the arithmetic is not interval arithmetic.

`programs/n6/n6_far.py` is the global search script that produced `results/n6/n6_far.json`. The published log records an incomplete search at the candidate angle, and finished runs at \(99^\circ\), \(98^\circ\), \(97^\circ\), and \(96.5^\circ\) that the announcement no longer relies on: the program contains the same unsound \(t_1\)-root pruning cut as the withdrawn \(N=5\) far search (see `docs/HISTORY.md` and the announcement section on six triangles). Its `__main__` starts those searches and can write `programs/results/n6_far.json`; it is not a smoke test, and it should not be invoked as a program. Importing the module needs the archived helpers `n5_far.py`, `n5_bnb.py`, `n5_stage.py`, `n5_pair.py`, and `spheretri.py` in this directory. The first four are the files formerly under `programs/n5/`, kept here only as dependencies of `n6_far.py`, not a revival of the \(N=5\) search. `spheretri.py` imports SciPy, which is not listed in `requirements.txt`.

## Symmetry orders

```bash
python3 programs/symmetry/symmetry_orders.py
```

Rebuilds the packings in the summary table of the announcement and counts, by brute force, the isometries of the sphere (rotations and reflections) that map the set of tiles onto itself. These are the orders in the column $|G|$ of that table. Needs numpy and mpmath. It runs in about a second.
