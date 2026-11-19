# Viewer index

`docs/viewer/viewers.html` lists every viewer in `docs/viewer/`, grouped by topic, with thumbnails.

- `build_glb_pages.py` builds `pentagons-n3.html` and `rp2-n5.html`. They are self-contained pages for .glb models that had no viewer, with the .glb files embedded as base64. The engine is `programs/rp2_viewer/engine_from_viewer.js`.
- `make_thumbs.py` takes headless Chrome screenshots and writes `docs/viewer/thumbs/*.jpg`.
- `build_viewers_index.py` writes `docs/viewer/viewers.html`.
- `check_links.py` follows every local href/src and `models/`/`thumbs/` string from `viewers.html` through all linked pages. It exits 1 on a broken link.

Sources of the copied files:

- `docs/viewer/s2-triangles-glb.html` and `models/n3_*.glb`, `models/n5_*.glb` come from `schlafly1/math` `sphere-triangles/viewer.html` and `sphere-triangles/models/`. The copy adds two things: `#n3`/`#n5` deep links and an "All viewers" button.
- `models/pentagons_n3_*.glb` were made by the N = 3 pentagon work (`make_glb.py`, `make_mixed_glb.py`).
- `models/rp2_n5_best.glb` comes from `schlafly1/math` `sphere-triangles/rp2/n5/`.

Run order: `python3 build_glb_pages.py && python3 make_thumbs.py && python3 build_viewers_index.py && python3 check_links.py`.
