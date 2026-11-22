# Result logs

These files are small summaries. They are not per-leaf certificates.

## `n5/`

The far-search summary `n5_far.json` was removed with the far search (`docs/HISTORY.md`). The \(N=5\) proof's own timings and axiom listing are in `n5native/results/`.

- `n5_local.json` — Positivstellensatz and spin-bridge summary from the development run.
- `n5_best.json` — coordinates used by `figures/generate_figures.py`, including the two numerical local maxima, which are not certified.

## `squares/`

The three chain files below are the bookkeeping input of `programs/squares/n4_verify_chain.py`. They store counts and surviving boxes, not a witness for each killed leaf.

- `n4_bb_iv_ckpt_eta0.01.json`, `n4_bb_iv_result_eta0.01.json`, `n4_bb_iv_eta0.01.log`
- `n4_bb_iv_surv_eta0.01_tail.json`, `n4_bb_iv_surv_eta0.01_tail.log`
- `n4_bb_iv_surv_eta0.01_tail2.json`, `n4_bb_iv_surv_eta0.01_tail2.log` (0 survivors)
- `n4_local_iv.json` — local collar, \(\rho_w=0.016169038107441098\). This is a later collar than an earlier development figure \(9.733\times 10^{-3}\); `manuscripts/squares.md` quotes the JSON.
- `n3_certificate.json` — output of the numerical \(N=3\) checker. The Lean proof of the bound is `SquaresN3.lean`. The spin is `SquaresN3Spin.lean`.

## `n6/`

- `n6_local.json` — local certificate. `rigor_note` says floating-point with explicit margins, not interval arithmetic. `status` begins `COMPLETE` for centers within \(2.50^\circ\).
- `n6_far.json` — the candidate-angle search is `"complete": false`. Finished zero-survivor runs in this file are at \(99^\circ\), \(98^\circ\), \(97^\circ\), and \(96.5^\circ\), outside a collar. They are not a proof that the candidate is optimal.
- `n6_best.json` — numerical coordinates of the candidate.

Missing on purpose: multi-hundred-megabyte checkpoints and per-leaf kill certificates for the \(N=4\) interval search (not stored; the verifier checks the tree of boxes only).
