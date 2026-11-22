# Nineteen equilateral triangles (icosahedron minus a face)

**Update, 18 November 2026: the icosahedron minus a face is not optimal.** R. Schlafly found a packing with
theta = 72.0289 deg (`ico19.txt`, `ico19_packing.json`, floating-point certificate `verify_ico19.py`).

Lean also proves that the icosahedron minus a face is not a local maximum (`SphereTriangles.N19Local.ico19_not_locally_optimal` in `lean/SphereTriangles/N19Local.lean`, standard axioms). See [`local/README.md`](local/README.md).

- `polish_user.py`: re-polishes it with `pack.py` (theta = 72.0289377397 deg) -> `user_polished.json`.
- `sym.py`: 3-fold rotation symmetry (C3, error about 1e-14), one triangle on the axis, six orbits of three, no mirror.
- `build_exact.py 72.02` (with `QS=10000`): exact rational C3-symmetric packing -> `exact19.json`. Reference
  triangle (a,b,b),(b,a,b),(b,b,a), a = 26287/27537, b = 5800/27537, edge cosine c = 37618800/84254041,
  cos theta = c/(1+c) = 37618800/121872841, theta = 72.0207499065 deg; six integer quaternions; integer normals;
  min margin about 8e-5.
- `verify_exact19.py`: independent exact check with Python fractions.
- `gen_lean.py`: writes `lean/SphereTriangles/N19.lean` (theorem `SphereTriangles.N19.n19_exists`).

Viewer ([`docs/viewer/n19.html`](../../docs/viewer/n19.html)): `n19geom.py` (C3-axis-up coordinates, matching to the icosahedron minus a face,
separating-axis disjointness test, largest theta along a path), `make_n19_glb.py` (GLB/STL models, animated
`docs/viewer/models/n19_morph.glb`, and `docs/viewer/n19_data.json`), `build_n19_viewer.py` (the page), `make_n19_preview.py` (`docs/viewer/n19_preview.png`).
Along the slerp path from the icosahedron minus a face to Schlafly's packing the largest disjoint theta increases
monotonically from 72 to 72.0289 deg (numerical), so the icosahedron minus a face is not even locally optimal.

The earlier search below missed this packing.

## Earlier search (all runs ended at theta <= 72 deg)

Numerical search for whether 19 congruent equilateral spherical triangles can be packed with interior angle
above 72 degrees (the icosahedron minus one face). Announcement, Section "Nineteen triangles".

- `pack.py`: SLSQP maximization of theta, with a separating great circle for each pair as extra variables (`s2` mode).
- `ico.py`: icosahedron faces and the rotations (quaternions) that place the reference triangle on them.
- `run19.py M s2 seed n scale [theta_start]`: starts from the icosahedron minus a face, perturbed by Gaussian noise
  of size `scale` (radians, in quaternion coordinates); `scale < 0` means random starts.
  Logs: `run_s219_1..3.jsonl` (10 perturbed starts), `run_s219_9.jsonl` (12 random starts, `rand19.log`).
- `hop19.py seed n`: the icosahedron minus a face with 1 to 5 triangles moved to random positions.
  Logs: `hop19_1.jsonl`, `hop19_2.jsonl` (27 starts).
- `check72.py`: checks that every 72-degree result has the center distances of the icosahedron minus a face.
- `rhomb.py`: linear program showing that a triangle next to the empty face has no nonzero first-order motion
  inside the rhombus formed by its own face and the empty face, with the others fixed.

Result (18 November 2026): 49 runs, all converged; maximum theta 72.00000000000001 deg (that is, 72 to rounding);
32 runs at 72 deg, all the icosahedron minus a face (including 7 of the 12 random starts); the other 17 between
70.07 and 71.73 deg. No packing above 72 deg was found by this search; see the update above.

Run with `OMP_NUM_THREADS=1`; needs numpy and scipy.
