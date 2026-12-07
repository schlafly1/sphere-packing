# Independent checker (design only)

This is a design sketch, not an implementation.  The same-language replay
`programs/squares_cert/n4_replay.py` already re-verifies every leaf from
the recorded witnesses.  An independent checker exists to catch a shared
bug in that Python arithmetic, in the same role as the Lean checker that
the Tammes $N=15$ preprint lists as future work.

## Goal

Read only a `N4CERT01` file and a short specification of the constants,
rebuild every box from the recorded splits, and re-prove every kill in
interval arithmetic with directed rounding, without searching and without
calling Python or `mpmath`.  Accept a leaf that dies earlier than
recorded.  Accept the file if the leaves cover the recorded root, the
recorded root contains the gauge-fixed domain, the test radius $R_T$ is a
lower bound of $R_0 + \eta$, and there are no survivors.

## Recommended stack

A small C or Rust program, linked with MPFR (and GNU MP).  MPFR provides
`mpfr_sin`, `mpfr_cos`, `mpfr_tan`, `mpfr_atan`, `mpfr_sqrt` with
explicit rounding modes, which discharges the `mpmath` hypotheses of
Definition A.1.  For $+$, $-$, $\times$, $/$ and $\sqrt{\,\cdot\,}$ on
binary64 ends one may either:

- use MPFR at precision 53 with `MPFR_RNDD` / `MPFR_RNDU`, or
- use the hardware rounding mode (`fesetround`) on binary64, which is
  the Tammes $N=15$ style except that they widened after round-to-nearest
  rather than switching the mode.

The second option is faster.  The first option is simpler to audit.  A
reasonable design is MPFR for everything in a first independent checker,
and a later binary64 path only if the replay of a 72-million-node tree
is too slow.

Rust's `rug` crate or C with `mpfr.h` are both fine.  The certificate
format is little-endian and has no Python objects in it, so either
language can parse it with a few dozen lines of `struct`-style I/O.

## Constants, recomputed (not copied)

Do not trust the header's $R_0$ and $R_T$ as input to the theorem.
Recompute them with MPFR at, say, 128 bits, convert downward and upward
to binary64, and check that the recorded $R_T$ is at most the fresh lower
bound of $R_0 + \eta$.  Recompute $\pi$, $2r(R_T)$ and
$\arccos(-1/3) = \pi - \arctan\sqrt{8}$, and check that the recorded
root contains the true domain when the file is a whole-domain
certificate.

## Tests to re-implement

These are the tests in `n4_kills.py`, written against MPFR intervals.

1. Motion budgets from the float midpoint, with half-widths rounded up
   and $\max\sin$ on $[lo,hi]\cap[0,\pi]$ (and on $[lo-R_T, hi+R_T]$ for
   vertex colatitudes) formed in interval arithmetic.
2. Cap: $\cos(d_{ij}) > \cos(2r - (c_i+c_j))$ throughout the box, with
   $c_i,c_j$ the motion budgets and with frames rebuilt at the midpoint
   in interval arithmetic.
3. Minpair: the same cosine test against $\theta_{1,\mathrm{lo}}$.
4. Overlap: the recorded point $p$ satisfies
   $(p\cdot N_e)/|p| > \sin(\min(s,\pi/2))$ on all eight edge normals.
5. Pairref: walk the recorded sub-tree and apply (2) or (4) at each
   sub-leaf.

Do not re-implement the float Chebyshev proposer.  If a recorded witness
fails, the leaf fails; the checker does not search for a better point.

## Coverage and the manifest

One file may be a single chunk of a pre-split domain.  The checker should
also read a manifest (the `summary.json` of a run) that lists every chunk
file by SHA-256, and should check that the pre-split tree of the root
domain produces exactly those chunk boxes.  The split rule for the
pre-split (no contact-graph mask, largest weighted width, IEEE midpoint)
is deterministic and is part of the specification; the per-chunk trees
record their own later splits, which may use the contact-graph mask, so
those split variables must be read from the file and not recomputed.

## What success would mean

An accepted run of this checker would discharge hypothesis H2 of the
conditional theorem in `arithmetic.md`, relative to a different
implementation of H1.  It would not yet be a Lean proof of H1.  A later
Lean checker could reuse the same certificate format and a verified
interval library.

## Effort

A first C or Rust checker that covers the five tests and the manifest is
about one to two weeks of work, including a cross-check against
`n4_replay.py` on the Stage-1 pilot certificates.  Replaying the full
$\eta=1/100$ tree (78.7 million main-tree nodes, 7.5 GB) took about 92
CPU-hours with the Python replay.
