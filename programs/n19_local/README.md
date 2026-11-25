# N = 19 triangles: an explicit collar around the best known packing

Programs, certificates and data for the local analysis of the best known packing of 19 congruent equilateral
spherical triangles (R. Schlafly's packing, `../n19_triangles/user_polished.json`, vertex angle
θ* ≈ 72.0289377397°), and the generators of the Lean library `N19Opt` (`../../lean/N19Opt/`).

Three levels of evidence, kept separate:

| Claim | Evidence |
|---|---|
| In an explicit collar, no packing has size parameter below `uLow`, and an explicit packing in the collar has size `uFeas`, with `0 < uFeas − uLow < 5·10⁻²¹` (an ε-bound) | **Lean, standard axioms** (`N19Opt.Collar`) |
| The packing is a **strict** local maximum of θ modulo SO(3) (qualitative neighborhood) | Arb interval certificate in Python (python-flint 0.9.0) plus the second-order sufficient condition, `cert/` |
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

**What this is not.** It is an ε-bound, not a strict local maximum and not a uniqueness theorem: Lean does not
exclude other packings in the collar with sizes in `[uLow, uFeas]`, and it does not show that the best packing is
isolated modulo SO(3). Strictness is backed only by the Arb interval certificate in `cert/` (Python, python-flint
0.9.0 and the second-order sufficient condition, Nocedal & Wright Thm 12.6), and the search found no competitor.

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

### Building

`N19Opt` is a separate, non-default library (`lean/lakefile.lean`), so the default `lake build` and the Palomar
Challenge/Solution files are unchanged. Each of the 64 branch modules takes 2–3 minutes and about **4 GB of RAM** (peak 4.2 GB measured),
and Lake has no job-limit option, so build with

```bash
scripts/build_n19opt.sh          # 3 branch modules at a time (about 13 GB free RAM); P=2 needs about 9 GB, P=1 about 5 GB
```

(about 2.4 CPU-hours in all; about 50 minutes wall time with 3 in parallel). The other modules are light
(`CChk*` about 25 s and 1.2 GB each; `BranchCert`, `FeasCollar`, `Collar` a few seconds). Then

```bash
cd lean
printf 'import N19Opt.Collar\n#print axioms SphereTriangles.N19Opt.collar_optimum\n#print axioms SphereTriangles.N19Opt.collar_inf\n' | lake env lean --stdin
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
- `cert4/`: `gen_data.py` converts the exact packing of `Feasible.lean` to the collar coordinates (global rotation
  `G = Q₀ q̄₀` so that `w 0 = 0` exactly; exact integer checks; `data.json`), `gen_lean.py` writes `FCData.lean`.
- `search/`: a wider search for competitors (245 SLSQP runs from random, C3-symmetric, near-D3 and twisted-icosahedron
  starts; `search.py`, `res_*.jsonl`, `log_*.txt`). `summary.txt` (from `analyze.py` and `congruence.py`): 142 runs
  reach θ* (all congruent, center-Gram signatures agree to 3·10⁻⁸), 41 stop at the icosahedron minus a face
  (72°, not locally optimal: `N19Local.ico19_not_locally_optimal`), the rest lower; none is above θ* + 10⁻⁷ degrees.
  With the 96 restarts in `analysis/restarts/` (39 back to θ*, 57 to the icosahedron minus a face), no other local
  optimum near or above θ* was found.
