# cert7: attainment (`lean/N19Opt/Kz/Attain.lean`)

Generates the Lean proof that the unique candidate `ws = wOf z` of `collar_unique` is a packing
(`At.configDisjoint_z : ConfigDisjoint (z 0) (wOf z)`), which gives
`SphereTriangles.N19Opt.Kz.collar_strict_max` and `collar_isolated` (`lean/N19Opt/Kz/Attained.lean`): every other
packing of the collar has `u > us`, an isolated strict local maximum within the collar (gauge `w 0 = 0`). Nothing is
claimed outside the collar.

Method: for each of the 171 pairs of triangles, a plane through the origin that is weakly positive on one triangle
(strictly on at least one vertex) and weakly negative on the other separates the open triangles
(`Kz/Attain0.lean`, `disjoint_edge0/1/2`, `disjoint_of_plane`). The plane is spanned by an edge of one triangle (162
pairs, including all 36 contact pairs) or by one vertex of each triangle (9 pairs). Strict signs are interval checks
on the region box (`BxR.vertI`, 493 `decide +kernel` checks; worst margin about 0.0065); the zero signs at contacts
are 54 of the tight constraints (`zero_iff`, `tight_all`), and in 15 edge-to-edge contacts the second zero follows by
circle transfer (`circ_transfer`).

Run from this directory (mpmath; needs `../cert6/kzpt.pkl` from `../cert6/kzpt.py`):

```bash
python3 attain_scan.py   # chooses a plane per pair at the KKT point -> scan.pkl, uvec.pkl (small, not committed)
python3 gen_attain.py    # writes ../../../lean/N19Opt/Kz/Attain.lean
```

`Kz/Attain.lean` builds in about 35–50 s (light); `lake build N19Opt.Kz.Attained` needs the 64 `Kz/C` modules
(`scripts/build_n19opt.sh`).
