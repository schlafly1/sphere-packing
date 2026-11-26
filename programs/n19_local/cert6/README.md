# cert6: the uniqueness certificate (`lean/N19Opt/Kz`)

Generates the Lean proof of `SphereTriangles.N19Opt.Kz.collar_unique` (`lean/N19Opt/Kz/AllCerts.lean`): every
packing of the collar has `u ≥ us` (`uLow ≤ us ≤ uStar`), and the only configuration that could reach `us` is `ws`
(unique up to the gauge `w 0 = 0`). The theorem gives `Constraints us ws`; that `ws` is a packing
(`ConfigDisjoint us ws`) is proved in `Kz/Attained.lean` (generator `../cert7`). Nothing is claimed outside the collar.

Method, per branch `b` of the 2⁶ = 64 alternatives (on the region box given by `Sh.localize`):
a Krawczyk test in exact integer interval arithmetic proves an exact KKT point `z_b` of the branch (55 coordinates,
54 multipliers; `kchk`), and a growth check proves `u − u(z_b) ≥ μ |x − z_b|²`, `μ > 0`, for every branch-feasible
point `x` of the region box (`gchk`). Tightness transfer (pure vector algebra, `Kz/Transfer.lean`, `Kz/Tight.lean`)
shows that `z_b` satisfies every branch, so the 64 points coincide.

Run from this directory (numpy, mpmath, python-flint 0.9.0; paths are relative):

```bash
python3 kzpt.py          # KKT point (from ../cert2/xtilde.json) and its derivatives -> kzpt.pkl   (about 1 MB, not committed)
python3 kzjets.py        # second-order jets on the region box -> kzjets.pkl                   (about 1 MB, not committed)
python3 gen_kz.py        # writes ../../../lean/N19Opt/Kz/Tab.lean, JR*.lean, JP*.lean, Jets.lean
./genall.sh              # kzgen_full.py for all 64 branches: writes Kz/C/B*.lean (kzbranch.py, kzgrowth.py)
python3 gen_boxR.py; python3 gen_bridge2.py; python3 gen_tight.py; python3 gen_allcerts.py
python3 gen_final_cons.py  # fills the proof of cons_of_tight in Kz/Final.lean
```

`kz.py` is the exact Python mirror of the Lean constraint table; `kzest.py` is a quick floating-point estimate of the Krawczyk contraction (branch 000000); `allbr.py` and
`transfer.py` are the numerical checks (130 digits) behind the tightness transfer. Each `Kz/C/B*` module takes 5–10
minutes and about 10 GB of RAM to build (`scripts/build_n19opt.sh`, `PK`); on spark (aarch64, 128 GB) 293–330 s each,
9 in parallel.
