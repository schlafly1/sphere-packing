# Arithmetic and certificates for four squares

This note records the arithmetic model used by `programs/squares_cert/` and
the conditional form of the near-optimality theorem.  The full write-up is
`manuscripts/four-squares-certified/four_squares_certified.pdf`.
The claim is a near-maximal bound: $R^* \le R^*_4(4) < R^* + 1/100$, not
exact maximality.

The existing programs in `programs/squares/` (`n4_bb_iv.py` and companions)
are left unchanged.  The certifiable pipeline lives only under
`programs/squares_cert/` and is not yet a replacement for the published
three-pass run in `results/squares/`.

## A.1. The arithmetic

All bounds that support a kill are computed with the interval type of
`n4_iv.py`, whose ends are IEEE 754 binary64 numbers.

**Definition A.1.** An arithmetic for this pipeline gives interval
operations $+$, $-$, $\times$, $/$, $\sqrt{\,\cdot\,}$, $\sin$, $\cos$ and
$\tan$, directed conversions from a high-precision real (or `mpmath` value)
to binary64, and constants $\pi_- \le \pi \le \pi_+$, $(\pi/2)_-$,
$(\pi/2)_+$, $(2\pi)_-$, $(2\pi)_+$.  It is *sound* if:

1. Each interval operation contains the exact value of the corresponding
   real function at every point of its arguments at which that function is
   defined (and away from a zero divisor for $/$).  If the exact result
   cannot be enclosed in a finite interval, the operation may return an
   unbounded interval; a kill that needs a finite bound then fails, which
   is sound.
2. A binary64 word, and in particular every box end and every recorded
   split point, is read as that exact dyadic rational.  The conversion of
   such a word to an interval is a singleton.
3. $\pi_- \le \pi \le \pi_+$, and likewise for $\pi/2$ and $2\pi$.

**How `n4_iv.py` meets the definition (trusted hypotheses).**

- (IEEE) The operations $+$, $-$, $\times$, $/$, $\sqrt{\,\cdot\,}$ are
  the platform's IEEE 754 binary64 operations, correctly rounded to nearest,
  ties to even, then widened by one unit in the last place on each side
  (`math.nextafter`).  This contains the exact result.
- (mpmath elementary functions) $\sin$, $\cos$ and $\tan$ are computed by
  `mpmath.iv` at 80-bit working precision from exact binary64 ends, and
  the endpoints are then converted to binary64 by directed rounding.  We
  assume, as `n4_bb_iv.py` already does, that `mpmath.iv` contains the
  exact range of the real function on the input interval.
- (constants) $R_0 = \arctan\sqrt{1+\sqrt{5}}$ and $\arccos(-1/3)$ use
  `mpmath.atan` at 80 bits, widened by $2^{-60}$ before binary64 conversion.
  Hypothesis: at this precision, $|\mathtt{mpmath.atan}(x)-\arctan(x)| <
  2^{-60}$ for the finitely many $x$ that arise.  An independent checker
  should recompute these constants with MPFR and directed rounding.
- Midpoints $(lo+hi)/2$ are IEEE binary64 midpoints and are used only as
  *proposals* (frame centers, split points, Chebyshev candidate points).
  They are never treated as enclosures.
- No fixed padding such as $10^{-12}$ is used as a substitute for an
  enclosure.  This is the formal fix of the 1-ulp gap in `n4_bb_iv.py`,
  where `lo - RT` and `hi + RT` were formed in floating point before the
  interval sine, and the domain was widened by $10^{-12}$.

The test circumradius $R_T$ is the greatest binary64 number that is still a
lower bound of the exact real $R_0 + \eta$, with $\eta$ an exact rational
(the default is $1/100$).  The search, if it reports zero survivors and the
certificate replays, proves that there is no packing of four squares of
circumradius $R_T$, hence $R_{\mathrm{opt}} < R_T \le R_0 + \eta$.

At $\eta = 1/100$ this $R_T$ lies two units in the last place below the
legacy test radius $\mathrm{fl}(R^*)+\mathrm{fl}(0.01)$ used by
`n4_bb_iv.py`.  That legacy value still sits inside our enclosure of
$R_0+1/100$, so the two radii differ by $4.44\times 10^{-16}$.  (The legacy radius is
about $8.9\times10^{-17}$ above the exact $R_0+1/100$; the new one is about
$3.55\times10^{-16}$ below it.)

If $2r(R_T) > \arccos(-1/3)$, the gauge-fixed domain is empty: the
inscribed-cap lower bound on the closest pair already contradicts Tammes
$N=4$.  This happens for $\eta = 1/20$ (and for every $\eta$ with
$R_0+\eta > \arctan 2 \approx 63.435^\circ$).  No branch-and-bound is
required in that range.

## A.2. The certificate

The search records its tree in depth-first preorder in the format
`N4CERT01` (`n4_certfmt.py`).  An internal node stores the split variable
and the split point as a binary64 word.  A leaf stores its kind and a
witness:

- `cap` or `minpair`: the pair $(i,j)$;
- `overlap`: the pair and a Chebyshev witness point $p\in\mathbb{R}^3$;
- `pairref`: the pair and a sub-tree that partitions the box in the
  variables of squares $i$ and $j$, with a `cap` or `overlap` witness at
  every sub-leaf.

Each file has a SHA-256 digest of the header and tree in the trailer, and a
sidecar `*.sha256` of the whole file.

## A.3. Replay

`n4_replay.py` reads only the certificate file and the specification
(recomputed from the exact expressions, and checked against the header).
It rebuilds every box from the recorded splits, re-verifies every leaf in
the arithmetic of Definition A.1 from the recorded witnesses, and does not
re-search.  A leaf is accepted if it dies, including if it dies earlier
than recorded (for example a `cap` proof on a box that was recorded as
`overlap` or `pairref`).  The leaves cover the recorded root because each
split is a closed partition at an exact binary64 midpoint that lies in the
parent interval.  For a whole-domain certificate the recorded root must
contain the true gauge-fixed domain.

A same-language replay is a check of the recorded witnesses, not an
independent implementation of the arithmetic.  A sketch of an independent
checker in C or Rust with MPFR and directed rounding is in
`independent_checker.md`.

## A.4. The conditional theorem

Let $R_0 = \arctan\sqrt{1+\sqrt{5}}$ and $\eta = 1/100$.  The exact lower
bound $R^*_4(4) \ge R_0$ is already checked in $\mathbb{Q}(\sqrt{2},\sqrt{\tau})$
by `programs/squares/n4_upper_exact.py`.  Write $H_1$ and $H_2$ for the
following hypotheses.

- **H1 (interval tests sound).** The operations of `n4_iv.py`, and the
  kill tests of `n4_kills.py` (motion budgets, the cosine form of the cap
  and minpair tests, and the Chebyshev overlap test), are sound in the
  sense of Definition A.1 and of the paper motion lemma: if a test returns
  true on a box, then no packing of four squares of circumradius $R_T$ has
  its gauge-fixed coordinates in that box.
- **H2 (checker accepted the certificate).** An external checker, reading
  only the certificate file and the specification, accepted a tree whose
  root contains the gauge-fixed domain and reported zero survivors.

**Theorem (conditional).** Assume $H_1$ and $H_2$, and the paper
lemmas already used for $N=4$ (gauge, closest-pair labeling, the motion
lemma, the inscribed cap, Tammes $N=4$, monotonicity under shrinking, and
compactness).  Then there is no packing of four congruent regular spherical
squares of circumradius $R \ge R_0 + 1/100$.  Combined with the exact
lower bound, $R_0 \le R^*_4(4) < R_0 + 1/100$.

This is the same logical shape as Theorem B.9 of the Tammes $N=15$
preprint, and it is still short of exact maximality.  Exact maximality
would need a local rigidity theorem at $R_0$ in addition to the far-region
upper bound.

The Lean form of the conditional statement is `lean/FourSquares/Main.lean`
(`FourSquares.CertificateFacts`, `FourSquares.circumradius_lt_RT`).  $H_1$
and $H_2$ appear there as the single field `certified`.

## A.5. What is not claimed

- The historical three-pass run in `results/squares/` is not replayed by
  this pipeline; it has no per-leaf certificates.  The full rerun at
  $\eta=1/100$ (cyber1, Dec 1-5, 2026) and its replay are summarized in
  `results/squares_cert/`.
- `n4_replay.py` is written in the same language and uses the same
  arithmetic module as the searcher.  It does not replace an independent
  checker.
- The motion lemma, the gauge, Tammes $N=4$, and monotonicity remain paper
  lemmas.
