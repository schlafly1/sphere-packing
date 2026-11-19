# N = 5 far search: checker, driver, assembly, spot checks

Start with [`../VERIFY.md`](../VERIFY.md), section "N = 5". This directory has the parts that are not Lean
library code:

- `DESIGN.md`: the design of the checker. It covers the Lean statements, what the compiled run adds, and
  measurements. It was written in the original development repository (`n5_lean_far`), so some paths in it
  refer to that layout. Here, `N5Far/` is `lean/N5Far/`, `checker/` is `lean/n5check/`, and `dist/`, `spot/`
  and `tools/` are in this directory.
- `N5FarFinal.lean`: `n5_of_chk`, the N = 5 conclusion from an accepted tree. It is not built here. It needs
  the full N5Pilot project (about 800 modules, 54 MB of generated Lean), which is not in this repository.
- `dist/run_n5check.py`: per-host driver. Copy it next to the `n5check` binary and run
  `python3 run_n5check.py run --certs CERT_DIR -j JOBS`. It can be resumed; use `status` to see progress.
- `dist/assemble.py`: checks the union of all hosts' results as one tree.
- `dist/build_aarch64.sh`: cross-build for ARM hosts.
- `dist/n5status_all.sh`: the authors' own status script for their seven machines. It is kept as a record
  and is specific to those hosts.
- `spot/spot_check.sh`: the Level 3 kernel spot check. `spot/spot_run_box.sh`, `spot/units.txt`,
  `spot/results*.txt` and `spot/Spot0.lean` are the authors' own spot check of 40 units and its results.
  The generated `S*.lean` files are not kept, because they are large; `spot_check.sh` makes new ones.
- `tools/`: converters used during development (`cert2lean.py`, `evalall.py`, `mkdemo.py`,
  `split_comp.py`).

The certificate data is not in git. It is 36,415 units, about 522 GiB compressed. Where to host it (GitHub
release, Zenodo, or a NAS) is still to be decided.

Provenance: these files were copied from the `n5_lean_far` development repository at commit `bca4f69`.
`lean/N5Pilot/` holds the 37 modules of the N5Pilot project (`n5_lean_v2`, commit `66443a2`) that
`N5Far.Main` imports, unchanged. In `lean/N5Far/Main.lean`, `n5_of_chk` was moved to `N5FarFinal.lean`,
and the import of `N5Pilot.AC.FarChain` was changed to `N5Pilot.AC.Root`.
