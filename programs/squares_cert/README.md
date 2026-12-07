# Certified interval branch-and-bound for four squares

Programs for the certified bound `R_opt(4) < R_T <= R0 + 1/100` for four congruent regular
spherical squares, described in
[`../../manuscripts/four-squares-certified/four_squares_certified.pdf`](../../manuscripts/four-squares-certified/four_squares_certified.pdf).
They do not modify the older programs in `programs/squares/` (`n4_bb_iv.py` and companions),
which kept no per-leaf certificates.

The files here are the versions that ran on cyber1 from Dec 1 to Dec 6, 2026 (identical up to
line endings).  The run summary, the certificate manifest, and the chain-check output are in
[`../../results/squares_cert/`](../../results/squares_cert/).  The certificates themselves (5040
files, about 7.5 GB) are not in the repository.

| file | role |
|---|---|
| `n4_iv.py` | Outward-rounded interval type (binary64 ends widened by one ulp; mpmath for sin/cos/tan/atan) |
| `n4_const.py` | Enclosures of R0, R0+eta, RT, pi, 2r, Tammes, and the gauge domain |
| `n4_kills.py` | Motion budgets and the kill tests (cap, minpair, overlap, pairref), shared by search and replay |
| `n4_certfmt.py` | `N4CERT01` binary format, SHA-256 trailer and sidecar |
| `n4_bb_cert.py` | Search that records a preorder certificate per chunk |
| `n4_run_full.py` | Restartable multi-pass runner (4096 pass-0 chunks, survivors split 8 ways per pass) |
| `n4_replay.py` | Replay: reads only a certificate and recomputes the spec; re-proves every leaf |
| `n4_replay_stream.py` | Constant-memory replay, plus sidecar, trailer digest, and count checks |
| `n4_replay_all.py` | Parallel driver for `n4_replay_stream.py` over a run directory |
| `n4_chain_check.py` | Cover check across passes from the replay results |
| `n4_monitor.py`, `n4_priority.py`, `n4_time_chunks.py` | Monitoring, Windows below-normal priority, timing |
| `test_unit.py` | Unit tests for the arithmetic, the format, and a tiny search and replay |
| `repair/` | The two scripts that regenerated pass-1 chunks 73, 74, 76 and merged the results |

## The certified run

```
python -u n4_run_full.py --outdir RUN --workers 26 --eta 0.01 --nsplit 12
python n4_replay_all.py --run RUN --out REPLAY --workers 24     # one file: python n4_replay_stream.py FILE.n4c
python n4_chain_check.py --results REPLAY/results.jsonl --run RUN --out chain.json
```

The eta token `0.01` is the exact rational 1/100, not the binary64 value `float(0.01)`.  The
test radius is the greatest binary64 lower bound of exact `R0 + 1/100`,
`RT = 0x1.12ccf7237be1bp+0 = 4834344090189339 / 2^52`.  Default node caps are 5e6 (pass 0),
1e6 (pass 1) and 3e6 (pass 2).  The search is deterministic, so a rerun should reproduce the
SHA-256 digests in `results/squares_cert/manifest.sha256.txt`.

The full run is a multi-day job on a 26-core machine.  Small checks:

```
python test_unit.py
python n4_bb_cert.py 0.04 1 0          # eta, workers, pre-splits
```

## What the replay does and does not check

The replay programs read only the certificate file and recompute every constant.  They share
`n4_iv.py` and `n4_kills.py` with the search, so they are not an independent implementation.
A design for an independent MPFR checker is in
[`../../docs/squares/N4_CERT_CHECKER.md`](../../docs/squares/N4_CERT_CHECKER.md), and the
arithmetic model is in [`../../docs/squares/N4_CERT_ARITHMETIC.md`](../../docs/squares/N4_CERT_ARITHMETIC.md).
The Lean reduction is [`../../lean/FourSquares/`](../../lean/FourSquares/).
