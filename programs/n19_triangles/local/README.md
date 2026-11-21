# N = 19: the icosahedron minus a face is not locally optimal

Lean: `lean/SphereTriangles/N19Local.lean`, theorem `SphereTriangles.N19Local.ico19_not_locally_optimal`
(for every ε > 0, 19 congruent equilateral triangles with disjoint interiors, edge cosine < 1/√5, each vertex
coordinate within ε of the icosahedron minus face 15 of `RP2.ifc`), and `ico19_family` (the explicit family
for every s in (0, 1/QQ]).  Axioms: propext, Classical.choice, Quot.sound.  Checks by `decide +kernel`; no
native_decide.  `lake build SphereTriangles.N19Local` takes about 2 minutes.

Pipeline (scipy for the LP steps: /workspace/cad-venv/bin/python; the rest is pure Python 3):
1. `model.py`: icosahedron minus a face in the RP2 frame (threefold axis (1,1,1), hole at -(1,1,1)).
2. `lp3.py 0.002` -> `best_c3.pkl`; `refine.py` -> `centered.pkl`: first-order LP (C3-symmetric twist + growth).
3. `mkdata.py` -> `family_exact.json`: rational Cayley rates W_i (denominator 4096), growth rate 1/500,
   separating normals n0 + t dn.
4. `verify_exact.py 1/200`: exact Q(√5) check of the family for 0 < t <= 1/200.
5. `gen_lean_local.py` -> `lean_data.json` (t = 2048000 s, integer Z[φ] polynomials, mirrors the Lean checker);
   `emit_lean.py OUT.lean` fills `N19Local.lean.tmpl`.
See NOTES.md for the analysis (contacts, first-order verdict, description of the motion).
