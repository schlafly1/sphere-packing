# Announcement: version 2 (for arXiv v2)

J. Hass and R. Schlafly, *Maximal Polygonal Packings on the Sphere*,
[arXiv:2612.01131](https://arxiv.org/abs/2612.01131) [math.MG], v1 submitted December 1, 2026.

`announcement.tex` and `announcement.pdf` in this folder (dated December 19, 2026) are **version 2**,
prepared for the arXiv v2 update. Compared with version 1 they add:

- the maximal packing of six triangles, proved in Lean modulo `native_decide` in the `c` and `iv`
  trust models (Section 9; companion manuscript `n6/manuscript/n6-triangles.tex`, Lean project `lean-n6/`);
- the exact maximal packing of four squares, proved in Lean modulo `native_decide` in the `lean`
  trust model, with no remaining hypothesis (Section 10; companion manuscript
  `manuscripts/four-squares-certified/four_squares_certified.tex`, Lean project `lean-n4/`);
- maximal packings of seven regular `12k`-gons, four regular `3k`-gons, and five regular `5k`-gons in
  the real projective plane, from the classification of optimal line packings in R^3, with numerical
  checks in `programs/rp2_line_polygons/`.

**Version 1** (dated November 30, 2026, the text posted as arXiv v1) is frozen at the annotated git tag
`arxiv-v1`, which points to commit 34e2c02. To see it:

    git show arxiv-v1:manuscripts/announcement/announcement.tex
    git show arxiv-v1:manuscripts/announcement/announcement.pdf > announcement-v1.pdf

On December 14, 2026 the text of the arXiv v1 PDF was compared with the version 1 `announcement.pdf`:
apart from the arXiv stamp in the margin they agree (53 pages each).

Copyright (c) 2026 Roger Schlafly.
