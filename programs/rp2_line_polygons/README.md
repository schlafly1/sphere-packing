# Regular polygons in RP² from optimal line packings

Copyright (c) 2026 Roger Schlafly. Apache-2.0 (see the repository LICENSE).

Checks for Section "Regular polygons in the projective plane" of the draft v2 announcement
(`manuscripts/announcement/announcement-v2.tex`, branch `wip-announcement-v2`). The optimal line configurations are those of
H. Cohn, J. Gómez-Serrano, L. Kryvonos, L. Liehr, M. A. Taylor, *Small real projective codes* (2026),
https://hexagonmath.org/pdf/2611.01288v1, Lean code https://github.com/henrycohn/line-packings
(coordinates and Gram matrices copied from `LinePackings/Constructions.lean`).

| file | what it checks |
|---|---|
| `rp2_polygons.py` | N=7 lines (cube diagonals + axes) with regular 12k-gons (d = 12, 24, 36, 48, 120); N=4 with 3k-gons; N=5 and N=6 with 5k-gons. For the 2N lifted polygons: inradius = half the optimal line angle, every pair separated by an edge great circle or by disjoint circumcaps, every contact at an edge midpoint, Monte Carlo overlap test, symmetry group order, area and density. Also shows that for d = 6, 8, 18, 30 the N=7 contact directions are not all edge-midpoint directions. Floating point (NumPy). |
| `obstruct.py`, `grams.py` | For each optimal configuration with N = 3..10 and 12: the angle φ between two contact directions at each center, and the exact minimal polynomial (SymPy, via resultants with the minimal polynomial of the coherence) of x = 2cos φ; φ can be a multiple of 2π/d only if x is an algebraic integer with all conjugates real in [-2, 2]. |
| `n11.py` | The same for N = 11, with an integer-relation search (mpmath `findpoly`, 400 digits) in place of exact resultants. |

Run: `python3 rp2_polygons.py`, `python3 obstruct.py` (a few minutes), `python3 n11.py`.
Requires Python 3 with NumPy, SymPy, and mpmath.
