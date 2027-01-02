# Announcement: version 2 (arXiv v2)

J. Hass and R. Schlafly, *Maximal Polygonal Packings on the Sphere*,
[arXiv:2612.01131](https://arxiv.org/abs/2612.01131) [math.MG]:
[v1](https://arxiv.org/abs/2612.01131v1) submitted December 1, 2026, and
[v2](https://arxiv.org/abs/2612.01131v2) submitted December 31, 2026 (UTC).

`announcement.tex` and `announcement.pdf` in this folder (dated December 30, 2026, 61 pages) are **version 2**,
the text posted as [arXiv:2612.01131v2](https://arxiv.org/abs/2612.01131v2), which incorporates Joel Hass's edits
of December 30, 2026. This version is frozen in this repository at the annotated git tag
[`arxiv-v2`](https://github.com/schlafly1/sphere-packing/tree/arxiv-v2). To see it:

    git show arxiv-v2:manuscripts/announcement/announcement.tex
    git show arxiv-v2:manuscripts/announcement/announcement.pdf > announcement-v2.pdf

Compared with version 1, version 2 adds:

- the maximal packing of six triangles, proved in Lean modulo `native_decide` in the `c` and `iv`
  trust models (Section 9; companion manuscript `n6/manuscript/n6-triangles.tex`, Lean project `lean-n6/`);
- the exact maximal packing of four squares, proved in Lean modulo `native_decide` in the `lean`
  trust model, with no remaining hypothesis (Section 10; companion manuscript
  `manuscripts/four-squares-certified/four_squares_certified.tex`, Lean project `lean-n4/`);
- maximal packings of seven regular `12k`-gons, four regular `3k`-gons, and five regular `5k`-gons in
  the real projective plane, from the classification of optimal line packings in R^3, with numerical
  checks in `programs/rp2_line_polygons/`;
- the result for seven triangles: the octahedron minus one face is maximal (θ*(7) = 90°). This was conjectured
  in version 1 (Conjecture 5.12); Hekai Wu has announced a proof,
  [Hexagon:2612.06665v1](https://hexagonmath.org/2612.06665v1). The paper describes two families of maximal
  packings (Section 5.5): four triangles tile one hemisphere, and in the opposite hemisphere either all three
  remaining triangles have a vertex at the pole, or two have a vertex there and the third has the pole in the
  interior of an edge. Wu's proof and its Lean 4 formalization were not checked in this paper;
- the remark that all five cases of a Platonic solid minus one face are now settled, the octahedral one by Wu's
  announced proof: the tetrahedron, cube, octahedron, and dodecahedron minus one face are maximal, and the
  icosahedron minus one face is not (Section 1);
- an expanded proof of the equality case in Lemma 3.4, on polar sets and three lunes (Section 3.2);
- a correction of an angle from 108° to 180° in the proof of uniqueness for twenty triangles (N=20).

**Version 1** (dated November 30, 2026) is online as [arXiv:2612.01131v1](https://arxiv.org/abs/2612.01131v1)
and is frozen in this repository at the annotated git tag `arxiv-v1`, which points to commit 34e2c02. To see it:

    git show arxiv-v1:manuscripts/announcement/announcement.tex
    git show arxiv-v1:manuscripts/announcement/announcement.pdf > announcement-v1.pdf

On December 14, 2026 the text of the arXiv v1 PDF was compared with the version 1 `announcement.pdf`:
apart from the arXiv stamp in the margin they agree (53 pages each).

Copyright (c) 2026 Roger Schlafly.
