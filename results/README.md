# Result logs

These files are small summaries. They are not per-leaf certificates.

## `n5/`

- `n5_far.json` — far-search summary, including the completed run at \(\theta^*=\arccos(-1/7)\) outside a \(6^\circ\) collar (\(13{,}235{,}121\) boxes, \(0\) survivors) and the object `collar_peel_theta_star` (\(0\) survivors outside \(2.62^\circ\), \(75{,}323\) inside, `boxes_pending` \(17{,}671\)). No leaf log was kept by `n5_far.py`.
- `n5_local.json` — Positivstellensatz and spin-bridge summary from the development run.
- `n5_best.json` — coordinates used by `figures/generate_figures.py`, including the two numerical local maxima, which are not certified.

## `squares/`

The three chain files below are the bookkeeping input of `programs/squares/n4_verify_chain.py`. They store counts and surviving boxes, not a witness for each killed leaf.

- `n4_bb_iv_ckpt_eta0.01.json`, `n4_bb_iv_result_eta0.01.json`, `n4_bb_iv_eta0.01.log`
- `n4_bb_iv_surv_eta0.01_tail.json`, `n4_bb_iv_surv_eta0.01_tail.log`
- `n4_bb_iv_surv_eta0.01_tail2.json`, `n4_bb_iv_surv_eta0.01_tail2.log` (0 survivors)
- `n4_local_iv.json` — local collar, \(\rho_w=0.016169038107441098\). This is a later collar than the \(9.733\times 10^{-3}\) quoted in `N4_THEOREM.md`.
- `n3_certificate.json` — output of the numerical \(N=3\) checker. The Lean proof of the bound is `SquaresN3.lean`. The spin is `SquaresN3Spin.lean`.

## `n6/`

- `n6_local.json` — local certificate. `rigor_note` says floating-point with explicit margins, not interval arithmetic. `status` begins `COMPLETE` for centres within \(2.50^\circ\).
- `n6_far.json` — the candidate-angle search is `"complete": false`. Finished zero-survivor runs in this file are at \(99^\circ\), \(98^\circ\), \(97^\circ\), and \(96.5^\circ\), outside a collar. They are not a proof that the candidate is optimal.
- `n6_best.json` — numerical coordinates of the candidate.

Missing on purpose: multi-hundred-megabyte checkpoints, the \(N=5\) leaf log (never written), and per-leaf kill certificates for the \(N=4\) interval search (not stored; the verifier checks the tree of boxes only).
