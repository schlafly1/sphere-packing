# N = 19 triangles: an explicit collar around the best known packing

Programs, certificates and data for the local analysis of the best known packing of 19 congruent equilateral
spherical triangles (R. Schlafly's packing, `../n19_triangles/user_polished.json`, vertex angle
θ* ≈ 72.0289377397°), and the generators of the Lean library `N19Opt` (`../../lean/N19Opt/`).

Levels of evidence, kept separate:

| Claim | Evidence |
|---|---|
| In an explicit collar, no packing has size parameter below `uLow`, and an explicit packing in the collar has size `uFeas`, with `0 < uFeas − uLow < 5·10⁻²¹` (an ε-bound) | **Lean, standard axioms** (`N19Opt.Collar`) |
| Localization: every packing of the collar at least as good as `uStar` (`uFeas ≤ uStar < uFeas + 10⁻²⁴`) lies within distance `1.2·10⁻⁹` of the center | **Lean, standard axioms** (`N19Opt.Sh.Strict`, `collar_localized`) |
| Every packing of the collar has `u ≥ us` (`uLow ≤ us ≤ uStar`), and the only configuration that could reach `us` is `ws`, unique up to the gauge `w 0 = 0` | **Lean, standard axioms** (`N19Opt.Kz.AllCerts`, `collar_unique`) |
| `ws` is a packing (`ConfigDisjoint us ws`), so every other packing of the collar has `u > us`: an isolated strict local maximum within the collar (gauge `w 0 = 0`) | **Lean, standard axioms** (`N19Opt.Kz.Attained`, `collar_strict_max`, `collar_isolated`) |
| The exact packing of `Feasible.lean` beats the icosahedron minus a face (`cFeas < 1/√5`, vertex angle `> 72°`) | **Lean, standard axioms** (`N19Opt.Beats`, `n19opt_beats_ico`) |
| The packing is a strict local maximum of θ modulo SO(3) (an earlier, independent check) | Arb interval certificate in Python (python-flint 0.9.0) plus the second-order sufficient condition, `cert/` |
| Global optimality: no better packing anywhere | Conjecture; numerical search only |
| No better packing found anywhere | Numerical search, `search/` and `analysis/restarts/` |

## What Lean proves

Coordinates (`lean/N19Opt/Statement.lean`). Triangle `i` (`i = 0, …, 18`) has vertex directions

    vert u w i k = C(w i) Q_i (e_k + u (1, 1, 1)),    k = 0, 1, 2,

where `Q_i = qapply (quat i)` is the unnormalized rotation of a fixed integer quaternion (entries about 10¹⁵),
`C(w) = qapply 1 w₀ w₁ w₂` is the unnormalized Cayley rotation, and `u > −1/3` is the size parameter. The
edge cosine is `c(u) = (2u + 3u²)/(1 + 2u + 3u²)`; it increases with `u`, so a larger vertex angle θ means a
smaller `u`. `ConfigDisjoint u w` says that the 19 open spherical triangles spanned by these directions are
pairwise disjoint.

**The collar** `InNbhd w`: the gauge `w 0 = 0` (which fixes the SO(3) freedom) and

    ∑ᵢ |w i − ŵ i|² ≤ (1.5·10⁻⁴ − 10⁻⁴⁰)²,

a Euclidean ball of radius `R = 1.5·10⁻⁴ − 10⁻⁴⁰` in the 54 Cayley coordinates around the explicit rational center
`ŵ = whatZ / 10⁴⁵` (the Cayley coordinates of the best packing relative to `quat`). `u` is unrestricted (`u > −1/3`).

**Constants.** `uLow = 282855496711863651359103 / 10²⁴` (`û − 10⁻²²` rounded down, where `û` is the size of the best
packing); `uFeas = fB / (fA − fB) = 107687563748405649033·10²¹ / 380715824865527420447294831337494026164911 ≈ 0.28285549671186365136`.

```lean
theorem SphereTriangles.N19Opt.collar_optimum :
    (∀ (u : ℝ) (w : Fin 19 → Vec3), -1/3 < u → InNbhd w → ConfigDisjoint u w → uLow ≤ u) ∧
    (-1/3 < FC.uFeas ∧ InNbhd FC.wF ∧ ConfigDisjoint FC.uFeas FC.wF) ∧
    FC.uFeas - uLow = 1812750206887938857864494824912810172040965167 /
                      380715824865527420447294831337494026164911000000000000000000000000 ∧
    edgeCosOf FC.uFeas = cFeas

theorem SphereTriangles.N19Opt.collar_inf :
    FC.uFeas ∈ collarSizes ∧ uLow ≤ sInf collarSizes ∧ sInf collarSizes ≤ FC.uFeas ∧
    0 < FC.uFeas - uLow ∧ FC.uFeas - uLow < 5 / 10^21
```

Here `collarSizes = {u | −1/3 < u ∧ ∃ w, InNbhd w ∧ ConfigDisjoint u w}`, and `cFeas` is the edge cosine of the
exact rational packing `N19Opt.n19opt_feasible` in `Feasible.lean`. `FC.wF` is that packing in the collar
coordinates (it is within 10⁻³⁰ of `ŵ` in every coordinate, `FC.dw_le`). So the best size over the collar lies in
`[uLow, uFeas]`, an interval of length about `4.76·10⁻²¹`. In angles (numerical conversion, not in Lean) the best
vertex angle over the collar lies in about `[72.0289377397199864295°, 72.0289377397199864297°]`.

`#print axioms` for `collar_optimum`, `collar_inf`, `Pl.branchCert`, `Pl.localMax`, `FC.inNbhd_feas` and
`FC.configDisjoint_feas`: `[propext, Classical.choice, Quot.sound]`. The proofs are complete and evaluate nothing natively; all
numerical facts are checked by `decide +kernel` on integers.

On its own, `collar_optimum` is an ε-bound: it does not exclude other packings in the collar with sizes in
`[uLow, uFeas]`. The next two theorems narrow that gap.

### Localization and a unique candidate in Lean

**Localization** (`N19Opt/Sh`, generator `cert5/`). With `uStar = 282855496711863651363865 / 10²⁴` (the 24-digit
ceiling of `uFeas`) and `distSq w = ∑ᵢ |w i − ŵ i|²`, `rhoSq = (1.2·10⁻⁹)²`:

```lean
theorem SphereTriangles.N19Opt.Sh.collar_localized :
    (uFeas ≤ uStar ∧ uStar - uFeas < 1 / 10 ^ 24) ∧
    (∀ (u : ℝ) (w : Fin 19 → Vec3), -1 / 3 < u → InNbhd w → ConfigDisjoint u w →
      uLow ≤ u ∧ (u ≤ uStar → distSq w < rhoSq)) ∧
    distSq wF < rhoSq ∧
    (∀ (u : ℝ) (w : Fin 19 → Vec3), -1 / 3 < u → InNbhd w → ConfigDisjoint u w →
      rhoSq ≤ distSq w → uFeas < u)
```

The proof is a second SOS branch certificate at `u = uStar` with an extra shell entry `ρ² − |w − ŵ|² ≤ 0`
(64 modules `Sh/Br/S*.lean`), and nesting for `u < uStar`.

**Uniqueness** (`N19Opt/Kz`, generator `cert6/`):

```lean
theorem SphereTriangles.N19Opt.Kz.collar_unique :
    ∃ (us : ℝ) (ws : Fin 19 → Vec3), uLow ≤ us ∧ us ≤ uStar ∧ InNbhd ws ∧ Constraints us ws ∧
      ∀ (u : ℝ) (w : Fin 19 → Vec3), -1 / 3 < u → InNbhd w → ConfigDisjoint u w →
        us ≤ u ∧ (u = us → w = ws)
```

Every packing in the collar has size `u ≥ us`, and the only configuration in the collar that could reach `us` is
`ws`. The gauge `w 0 = 0` is part of `InNbhd`, so this is uniqueness up to rotation. The theorem gives
`Constraints us ws` (the polynomial contact constraints); attainment, `ConfigDisjoint us ws`, is proved separately
(below). Proof outline: by localization, every packing that
competes lies in a small region box (`u ∈ [uLow, uStar]`, distance `< ρ`). On that box, every packing satisfies one
of the 2⁶ branches of polynomial constraints. For each branch, a Krawczyk test in exact interval arithmetic proves an
exact KKT point `z_b` (55 coordinates and 54 multipliers) in a tiny box around a 130-digit numerical solution,
and a growth check proves `u − u(z_b) ≥ μ |x − z_b|²` with `μ > 0` for every branch-feasible point `x` of the region
box (64 modules `Kz/C/B*.lean`, `Kz.BrCert`). Vector-algebra tightness transfer (`Kz.Transfer`, `Kz.Tight`) shows
that `z_b` satisfies every branch, so all 64 points coincide; `Kz.Final` and `Kz.AllCerts` assemble the theorem.

**Attainment** (`N19Opt/Kz/Attain0`, `Attain`, `Attained`, generator `cert7/`):

```lean
theorem SphereTriangles.N19Opt.Kz.collar_strict_max :
    ∃ (us : ℝ) (ws : Fin 19 → Vec3), uLow ≤ us ∧ us ≤ uStar ∧ InNbhd ws ∧ ConfigDisjoint us ws ∧
      ∀ (u : ℝ) (w : Fin 19 → Vec3), -1 / 3 < u → InNbhd w → ConfigDisjoint u w →
        us ≤ u ∧ (u = us → w = ws)

theorem SphereTriangles.N19Opt.Kz.collar_isolated :
    ∃ (us : ℝ) (ws : Fin 19 → Vec3), -1 / 3 < us ∧ InNbhd ws ∧ ConfigDisjoint us ws ∧
      ∀ (u : ℝ) (w : Fin 19 → Vec3), -1 / 3 < u → InNbhd w → ConfigDisjoint u w → w ≠ ws → us < u
```

`ws` is a packing, and every other packing of the collar has `u > us`: an isolated strict local maximum of the size
within the collar (radius `1.5·10⁻⁴`, gauge `w 0 = 0`). Proof (`At.configDisjoint_z`): for each of the 171 pairs of
triangles, a plane through the origin, spanned by an edge of one triangle (162 pairs) or by one vertex of each (9
pairs), is weakly positive on one triangle and weakly negative on the other, with one strict sign; this separates
the open triangles (`Kz/Attain0`). Strict signs are interval checks on the region box (`BxR.vertI`, 493
`decide +kernel` checks); the zeros at the 36 contacts come from 54 of the tight constraints (`tight_all`), and in
15 edge-to-edge contacts a second zero follows by circle transfer (two planes through the origin that share two
independent directions). Global optimality (no better packing outside the collar) is conjectural.

`#print axioms` for `collar_strict_max`, `collar_isolated`, `collar_unique`, `Kz.all_ok` and `Sh.collar_localized`:
`[propext, Classical.choice, Quot.sound]`. No `sorry`, no `admit`, and nothing is evaluated natively (all checks are `decide +kernel`).

**What this is not.** Everything is inside the collar (radius `1.5·10⁻⁴` in Cayley coordinates around `ŵ`, with
`u > −1/3`). Lean says nothing about packings outside the collar: that no better packing exists elsewhere rests only
on the numerical search (`search/`, `analysis/restarts/`). `ws` and `us` are given by the certificate: Lean encloses
them in the region box (and `us ≤ uFeas` follows by applying the theorem to the feasible packing `wF`), but they
have no closed form.

### Structure of the Lean proof

| Module | Content |
|---|---|
| `Statement` | coordinates, `InNbhd`, `uLow`, `LocalMax`, `PointCert`; `localMax_of_point` (nesting: a packing at `u < uLow` shrinks to one at `uLow`) |
| `Overlap`, `Directions`, `Glue` | outer approximation: every packing in the collar satisfies the polynomial `Constraints` (45 vertex-on-edge, 3 shared-edge and 3 vertex-to-vertex alternatives) |
| `Interval`, `BoxCheck` | verified fixed-point interval arithmetic; the 132 strict box facts (`boxCert`) |
| `Poly`, `TM`, `Cons`, `SOS`, `BrCommon` | sparse integer polynomials, degree-2 Taylor models with remainder, the constraint Taylor models, the SOS / Positivstellensatz branch checker `bchk` and its soundness `bchk_false` |
| `CData`, `CChk0`–`CChk6` | Taylor-model data for the constraints and their kernel checks |
| `Br/B*.lean` (64) | one branch each (2⁶ choices of the alternatives): `bchk … = true` by `decide +kernel` |
| `BranchCert` | `branchCert : BranchCert` (no packing in the collar at `u = uLow`), `localMax : LocalMax`, `localMax_triangles'` |
| `Feasible` | the exact rational packing `n19opt_feasible` (edge cosine `cFeas`, `0 < cFeas − c* ≈ 5.3·10⁻²¹`) |
| `FCData`, `FeasCollar` | that packing in collar coordinates: `inNbhd_feas`, `configDisjoint_feas` |
| `Collar` | `collar_optimum`, `collar_inf` |
| `Sh/Cons`, `Sh/BoxCheck`, `Sh/Common`, `Sh/CData`, `Sh/CChk0`–`6` | constraints and box facts at `u = uStar`, the shell entry, Taylor-model checks |
| `Sh/Br/S*.lean` (64) | the shell branch certificates; `Sh/ShellCert` (`shellCert`) |
| `Sh/Strict` | `localize`, `far_worse`, `collar_localized` |
| `Kz/Slope`, `Kz/Jets`, `Kz/JR*`, `Kz/JP*`, `Kz/Tab`, `Kz/Cons` | interval slope (first-order) and second-order jets of the 63 constraints |
| `Kz/Krawczyk`, `Kz/KChk`, `Kz/Kkt`, `Kz/Growth`, `Kz/GChk`, `Kz/BrCert` | the Krawczyk test and its soundness, KKT systems, the growth check, the branch certificate `BrCert` |
| `Kz/Pack`, `Kz/KSplit` | packed integer data (fast elaboration) and the split of each kernel check into small parts |
| `Kz/C/B*.lean` (64) | one branch certificate each: `kchk … = true` and `gchk … = true` by `decide +kernel` |
| `Kz/BoxR`, `Kz/Transfer`, `Kz/Bridge`, `Kz/Bridge2`, `Kz/Tight` | box facts on the region box, tightness transfer, coordinate bridges, `tight_all` |
| `Kz/Final`, `Kz/AllCerts` | `unique_of_certs`, `all_ok`, `collar_unique` |
| `Kz/Attain0`, `Kz/Attain`, `Kz/Attained` | plane separation, the 171 pair lemmas, `configDisjoint_z`; `collar_strict_max`, `collar_isolated` |
| `Beats` | `n19opt_beats_ico`, `cFeas_lt_inv_sqrt5`, `theta_feas_gt_72` |

### Building

`N19Opt` is a separate, non-default library (`lean/lakefile.lean`), so the default `lake build` and the Palomar
Challenge/Solution files are unchanged. It has about 270 modules, with three families of 64 heavy branch modules:

| Family | Theorem | Time per module | RAM per module |
|---|---|---|---|
| `Br/B*` | `collar_optimum` | 2–3 min | about 4 GB (peak 4.2 GB) |
| `Sh/Br/S*` | `collar_localized` | 2–4 min | up to 9.1 GB |
| `Kz/C/B*` | `collar_unique` | 5–10 min | about 10 GB (peak 9.7 GB) |

Lake has no job-limit option, so build with

```bash
scripts/build_n19opt.sh                  # defaults P=3 PS=1 PK=1 (fits in 16 GB; about 15 hours)
P=12 PS=9 PK=9 scripts/build_n19opt.sh   # on a 128 GB machine
STAGE=1 scripts/build_n19opt.sh          # only collar_optimum / collar_inf (about 50 minutes with P=3)
```

Measured: on spark (aarch64, 20 cores, 128 GB), the 64 `Kz/C` modules took 293–330 s each with 9 in parallel (all
64 in 41 minutes). On an x86 machine (8 cores, 16 GB), one at a time, they took about 9–10 minutes each. The other
modules are light. Then

```bash
cd lean
printf 'import N19Opt.Kz.Attained\nimport N19Opt.Beats\n#print axioms SphereTriangles.N19Opt.Kz.collar_strict_max\n#print axioms SphereTriangles.N19Opt.Kz.collar_isolated\n#print axioms SphereTriangles.N19Opt.n19opt_beats_ico\n#print axioms SphereTriangles.N19Opt.Kz.collar_unique\n#print axioms SphereTriangles.N19Opt.Sh.collar_localized\n#print axioms SphereTriangles.N19Opt.collar_optimum\n' | lake env lean --stdin
```

## Directories

All paths in the generator headers (`cert3/gen_lean.py`, `leanfeas/gen_glue.py`, …) are relative to this directory.
The Python programs need numpy, scipy, mpmath, and python-flint 0.9.0 (Arb) for the interval parts; set `PY`
for the shell scripts.

- `analysis/`: the numerical local analysis. `geom.py` (contacts), `fo.py` (first-order model), `exact2.py`
  (hybrid exact model: LP, KKT, second-order check over the 8 smooth branches), `polish_mp.py` (100-digit Newton
  polish; `polish80.log`, `polish100.log`, `polished_mp.json`, `lambda_mp.json`), `describe.py` (`orbits.json`, the
  12 C3-orbits of contacts), `flexdesc.py` (the 1-dimensional flex), `restarts.py` (SLSQP restarts from random
  perturbations; outputs in `restarts/`), `figure.py`. `pack.py`, `ico.py`, `user_polished.json` are copies from
  `../n19_triangles/`.
- `cert/`: **the interval certificate of strict local optimality** (`CERTIFICATE.md`). `run_cert.sh` (about 3 s):
  Krawczyk enclosure of the KKT point, the modeling checks on an explicit box, multipliers and LICQ in all 8
  branches, and the negative second-order form on the critical cone. `verify.log` ends with `ALL CHECKS PASSED`.
  The final neighborhood is qualitative.
- `cert2/`: the explicit-radius certificate (`CERTIFICATE2.md`): on the ball of radius 1.5·10⁻⁴, all 64 branches give
  `u − û ≥ −9.23·10⁻¹¹⁹` (`explicit2_FULL_R1.5e-4_rho1.json`); `boxcheck2.py` checks the strict hypotheses of the
  outer approximation. Python/Arb only; Lean redoes this in `N19Opt` (with `uLow = û − 10⁻²²`).
- `leanfeas/`: generators for `Statement.lean`, `Glue.lean`, `BoxCheck.lean` (`make_lean.sh 3/20000 1.5·10⁻⁴`) and
  for the exact packing `Feasible.lean` (`build_feasible.py`, `feasible.json`, `gen_feasible_lean.py`).
- `cert3/`: generator of the Lean branch certificate: `gen_cert.py` (Taylor models and SOS certificates for the 64
  branches, with an exact Python mirror of the Lean checker; writes `cert3_data.json`, about 9 MB, not committed:
  rerun `gen_cert.py`, which logs to `gen_cert.log`) and `gen_lean.py` (writes `CData.lean`, `CChk*.lean`,
  `Br/B*.lean`, `BranchCert.lean`).
- `cert5/`: generator of the localization certificate (`Sh/`): `gen_cert5.py` (Taylor models and SOS certificates at
  `u = uStar` with the shell entry, exact Python mirror; writes `cert5_data.json`, about 9 MB, not committed),
  `gen_lean5.py` (writes `Sh/CData.lean`, `Sh/CChk*.lean`, `Sh/Br/S*.lean`, `Sh/ShellCert.lean`), `gen_boxcheck.py`
  (`Sh/BoxCheck.lean`).
- `cert6/`: generator of the uniqueness certificate (`Kz/`). `kz.py` is an exact Python mirror of the Lean constraint
  table; `kzpt.py` (needs python-flint) and `kzjets.py` write the KKT point and jet data `kzpt.pkl`, `kzjets.pkl`
  (about 1 MB each, not committed: rerun them); `gen_kz.py` writes `Tab`, `JR*`, `JP*`, `Jets`; `kzbranch.py`,
  `kzgrowth.py`, `kzgen_full.py` and `genall.sh` write the 64 `Kz/C/B*.lean`; `gen_boxR.py`, `gen_bridge2.py`,
  `gen_tight.py`, `gen_final_cons.py`, `gen_allcerts.py` write `BoxR`, `Bridge2`, `Tight`, part of `Final`, and
  `AllCerts`. `allbr.py` and `transfer.py` are the numerical checks behind the tightness transfer.
- `cert7/`: generator of the attainment proof (`Kz/Attain.lean`): `attain_scan.py` picks a separating plane for each
  pair at the KKT point, `gen_attain.py` writes the Lean module.
- `cert4/`: `gen_data.py` converts the exact packing of `Feasible.lean` to the collar coordinates (global rotation
  `G = Q₀ q̄₀` so that `w 0 = 0` exactly; exact integer checks; `data.json`), `gen_lean.py` writes `FCData.lean`.
- `search/`: a wider search for competitors (245 SLSQP runs from random, C3-symmetric, near-D3 and twisted-icosahedron
  starts; `search.py`, `res_*.jsonl`, `log_*.txt`). `summary.txt` (from `analyze.py` and `congruence.py`): 142 runs
  reach θ* (all congruent, center-Gram signatures agree to 3·10⁻⁸), 41 stop at the icosahedron minus a face
  (72°, not locally optimal: `N19Local.ico19_not_locally_optimal`), the rest lower; none is above θ* + 10⁻⁷ degrees.
  With the 96 restarts in `analysis/restarts/` (39 back to θ*, 57 to the icosahedron minus a face), no other local
  optimum near or above θ* was found.
