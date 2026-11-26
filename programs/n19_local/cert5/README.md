# cert5: the localization certificate (`lean/N19Opt/Sh`)

Generates the Lean proof of `SphereTriangles.N19Opt.Sh.collar_localized` (`lean/N19Opt/Sh/Strict.lean`): at
`u = uStar = 282855496711863651363865 / 10²⁴` (the 24-digit ceiling of `uFeas`), every packing of the collar lies
within distance `ρ = 1.2·10⁻⁹` of the center `ŵ`. The certificate is the SOS branch certificate of `../cert3/` with
an extra shell entry `ρ² − |w − ŵ|² ≤ 0`, one per branch (2⁶ = 64).

Run from this directory (numpy, mpmath; paths are relative):

```bash
python3 gen_cert5.py     # Taylor models and SOS certificates, exact Python mirror of the Lean checker; writes cert5_data.json (about 9 MB, not committed)
python3 gen_lean5.py     # writes ../../../lean/N19Opt/Sh/CData.lean, CChk*.lean, Br/S*.lean, ShellCert.lean
python3 gen_boxcheck.py  # writes ../../../lean/N19Opt/Sh/BoxCheck.lean from ../../../lean/N19Opt/BoxCheck.lean
```

`polys.py`, `tm.py`, `emit.py` are the shared constraint polynomials, Taylor models and Lean literal emitter.
`Sh/Cons.lean`, `Sh/Common.lean` and `Sh/Strict.lean` are written by hand. Building the 64 `Sh/Br/S*` modules takes
2–4 minutes and up to 9 GB of RAM each (`scripts/build_n19opt.sh`, `PS`).
