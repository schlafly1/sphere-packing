# N = 3 saddles: contact completeness

`contact_completeness.py` is the exact SymPy check cited in the announcement (Section "Three triangles: saddles and
anti-optima"), in `docs/LEAN.md`, and in `VERIFY.md` as "contact completeness of the listed tight contacts".

## What Lean proves and what this checks

`lean/SphereTriangles/N3Saddles.lean` proves, for each of the two saddles, a Farkas identity on a *listed* set of
contacts (vertex of one triangle on an edge of another) and that the linearized contacts are the derivatives of
the actual contact functions. Lean does not prove that the list contains every tight contact of the packing. This
script checks that, from the exact vertices of `n3Saddle1Packing` (the `C_s` pass, `cos θ` the root of
`4c^4 - 8c^3 + 4c^2 + 2c - 1` in `(-1/2, 0)`, θ ≈ 118.2606°) and `n3Saddle2Packing` (the `C_3h` turbine,
`cos a = (1 - √33)/16`, θ ≈ 114.9315°), copied from the Lean definitions `v_S1T0/1/2` and `v_S2T0/1/2`.

For each saddle it examines all 54 vertex-edge pairs (is the vertex on the great circle of the edge; if so, inside
the arc, at an endpoint, or off the arc; and is it in the open interior of the other triangle) and all 27 edge-edge
pairs (same great circle, or crossing inside both arcs). A quantity counts as zero only if its numerator reduces
to 0 modulo the relations that define the coordinates (a lex Groebner basis in SymPy). Nonzero signs are read from
an 80-digit evaluation; the smallest nonzero quantity is printed and is far above the precision.

## Result (`contact_completeness.out`)

- **Saddle 1.** Tight incidences: the vertex `T2.v0` inside `T0`'s western edge (Lean `apex`), `T1.v2` inside
  `T2`'s vertical edge (`eastV`), and `T2.v1` inside `T1`'s eastern edge (`northE`); and the two coincident vertex
  pairs `T1.v0 = T0.v0` (North Pole) and `T1.v1 = T0.v2`, that is, the edge shared by `T0` and `T1` (Lean `NP` and
  `south`; they account for all 8 endpoint incidences). Three further exact zeros are off the arc and not binding:
  the North Pole (a vertex of `T0` and of `T1`) and `T2.v2` lie on the great circles of `T2`'s vertical edge and
  `T1`'s eastern edge, which are the same meridian. No vertex is inside another triangle and no edges cross.
- **Saddle 2.** Tight incidences: exactly the three cyclic contacts, the apex `T(k+2).v0` inside the vertical edge
  of `Tk` (Lean `s2ContactPath k`, k = 0, 1, 2). Six further exact zeros are off the arc and not binding. No shared
  vertices, no common great circles, no crossings.

So the listed Lean contacts are all the tight contacts of both saddles.

## Run

```bash
python3 programs/n3_saddles/contact_completeness.py
```

Needs SymPy and mpmath (`programs/requirements.txt`); about 3 seconds. It prints `CONTACT COMPLETENESS: PASS` and
exits with status 0; any unresolved or unexpected zero makes it print `FAIL` and exit with status 1.

The script was written on 24 November 2026 to replace the original sweep (11 November 2026), which was not kept in
the repository; it reproduces the results recorded then (Saddle 2: three contacts and six off-arc zeros; Saddle 1:
the five contacts and the off-arc zeros on the shared meridian).
