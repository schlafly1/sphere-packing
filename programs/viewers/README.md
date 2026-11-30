# Viewer index

`docs/viewer/viewers.html` lists every viewer in `docs/viewer/`, grouped by topic, with thumbnails.

- `make_ngon_glb.py` builds `docs/viewer/models/n5_hexagons.glb`, `n5_octagons_224.glb`, `n5_octagons_233.glb`, `n5_14gons_446.glb`, `n5_14gons_455.glb`, and `n7_18gons.glb`, and writes `docs/viewer/ngon_glb_checks.json`. It checks that the polygons are interior-disjoint and have the stated circumradius before writing each file.
- `build_glb_pages.py` builds `pentagons-n3.html`, `rp2-n5.html`, `n5-hexagons.html`, `n5-octagons.html`, `n5-14gons.html`, and `n7-18gons.html`. They are self-contained pages for .glb models, with the .glb files embedded as base64. The engine is `programs/rp2_viewer/engine_from_viewer.js`.
- `make_thumbs.py` takes headless Chrome screenshots and writes `docs/viewer/thumbs/*.jpg`.
- `build_viewers_index.py` writes `docs/viewer/viewers.html`.
- `check_links.py` follows every local href/src and `models/`/`thumbs/` string from `viewers.html` through all linked pages. It exits 1 on a broken link.

Sources of the copied files:

- `docs/viewer/s2-triangles-glb.html` and `models/n3_*.glb`, `models/n5_*.glb` come from `schlafly1/math` `sphere-triangles/viewer.html` and `sphere-triangles/models/`. The copy adds two things: `#n3`/`#n5` deep links and an "All viewers" button.
- `models/pentagons_n3_*.glb` were made by the N = 3 pentagon work (`make_glb.py`, `make_mixed_glb.py`).
- `models/rp2_n5_best.glb` comes from `schlafly1/math` `sphere-triangles/rp2/n5/`.
- `models/n5_hexagons.glb`, `n5_octagons_*.glb`, and `n5_14gons_*.glb` are the even-`d` constructions of announcement Theorem ngon56 (five regular `d`-gons for a partition `d = a+b+c` with `a,b,c >= d/4`). The two 14-gon models are the two discrete congruence classes, not a continuous family.
- `models/n7_18gons.glb` is the Tammes-7 packing of seven regular 18-gons; the centers are the 50-digit refinement stored in the generator, aligned so the unique 120° contact center is at the north pole.

Run order: `python3 make_ngon_glb.py && python3 build_glb_pages.py && python3 make_thumbs.py && python3 build_viewers_index.py && python3 check_links.py`.
