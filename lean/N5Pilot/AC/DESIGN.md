# Item 1 in Lean: Taylor-model arc-consistency (AC) checker -- design

Goal (v2 box): from VX on the 6 contact pairs + centers <= 6 deg + |a_S| <= 90 deg + |c_m| <= 60 deg, prove
|a_S| <= 19 deg and |c_m| <= 13.5 deg (AC iteration 13 of spin/rig_run.py reaches 18.634 / 13.395 deg).

Layers (each a separate module, kernel-only, integer data):
1. `AC/TMPair.lean` (DONE, 6 s): integer first-order Taylor model `TM` of a 3-vector on [-1,1]^3, `Encl`,
   integer pair bound `ubPair` (= `ub_pair` in rig.py) and `ubPair_sound`.  Axioms: the standard three.
2. `AC/TMCheck.lean`: polynomial in u with Z[sqrt3] coefficients over a denominator Dn; Bool check that a
   certificate-supplied TM encloses (2^S/Dn) * P(u) (|a + b sqrt3| bounded with sqrt3 in [173205080, 173205081]/1e8,
   reuse s3_le/s3_ge of Geom/EdgeBase); soundness lemma -> `Encl`.  Python keeps producing the TMs (rig.py),
   Lean only checks them (no floor/isqrt in the kernel).
3. `AC/Shift.lean`: exact integer Taylor shift t_d = (M_d + R_d u_d)/2^K_d of a degree-(2,2,2) polynomial;
   lemma eval (shift P) u = 4^(K0+K1+K2) * eval P (t u).
4. `AC/Vec.lean`: the 30 polynomial vectors VEC[(n, v|n, i)] (5 triangles x 3 vertices/3 outward normals) with the
   kernel-checked identity (1+ta^2)(1+tb^2)(1+tc^2) * poseR n x (vertex/normal) = eval VEC (tan(x/2)) via the existing
   Ex/toP normalizer (30 one-off checks).  VX for a pair (A,B) and vertex p of A then reads
   max_e <VEC_B(n,e), VEC_A(v,p)> >= 0 (positive factors dropped).
5. `AC/Cert.lean`: certificate = sequence of events per iteration: split (children cover parent: integer endpoint
   check), unary removal (E box vs constant N vertex/normal, 3 bounds), S-removal (m + cover list of E-tree nodes,
   each with one exclusion witness (vertex p, side) = 3 `ubPair < 0` checks, plus per-leaf hint index for coverage),
   E-removal (cover list of S-tree nodes).  IMPORTANT: removals must be justified against the sets AT THE TIME of
   removal (sequential), not against the final sets (a final-sets-only check is circular).
   Invariant: the S-part of any VX solution lies in the union of current S boxes, each E_m part in its union.
6. `AC/Top.lean`: final iteration-13 sets lie inside |t_aS| <= tan 9.5 deg, |t_cm| <= tan 6.75 deg (integer check),
   giving the EulerBox of Step1 (19 / 13.5 deg).

Size estimate (spin/hier_count.log, final-set approximation): ~3.8e4 exclusion witnesses through it13
(flat: ~3.7e5, spin/rig_count.log).  At 0.165 s per witness (leanbench) ~1.7 h kernel; plus TM checks for
~1-2e4 tree nodes (estimate 0.1-0.5 s each) -> ~3-5 h total, split into ~50 modules (< 4 GB each).
Remaining effort: layers 2-6 ~1.5-2.5 weeks.

## Progress
- Layer 2 `AC/TMCheck.lean` DONE (7 s): `chkTM` (Bool) and `chkTM_sound : chkTM sc Dn T P = true →
  Encl T (fun u c => sc / Dn * evalU (P c) u)`.  Benchmark (spin/leanbench/mk_tm.py, real it13 S boxes,
  exact rig.py TMs and Taylor-shifted polynomials): 120 vector-TM checks in 16.4 s of kernel+elaboration,
  i.e. 0.137 s per vector, ~0.82 s per box (6 vectors).  All 120 rig.py TMs pass the Lean check.
- Layer 3 `AC/Shift.lean` DONE (7 s): `shiftP` (exact integer Taylor shift computed by the kernel), `shiftP_eval`,
  and `boxTM_sound : boxTM sc ax T P = true → Encl T (fun u c => sc * evalU (P c) (tOf ax u))`.
  Benchmark (spin/leanbench/mk_box.py, 20 real boxes x 6 vectors, only the 6 unshifted VEC polys as literals):
  104 s, i.e. ~0.87 s per vector / ~5.2 s per box -- 6x slower than checking precomputed shifted polys
  (0.137 s), so the kernel shift dominates.  TODO: optimize (per-axis sequential shift with merging, cached
  2^K tables) before generating the certificate; target <= 1.5 s per box.
- Layer 3b `AC/ShiftD.lean` DONE (6 s): dense one-axis-at-a-time shift `shD` (27 coefficients), `shD_eval`,
  `boxTMD_sound`.  Benchmark (spin/leanbench/mk_boxd.py, same 20 boxes): 51 s net -> 0.43 s per vector,
  ~2.6 s per box (2x faster than layer 3).  At ~1-2e4 tree nodes that is ~7-14 h of kernel time; further
  speedups (precomputed per-axis weight tables, cheaper special-monomial lookup in chkComp) still open.
- Layer 5 logic `AC/Frame.lean` DONE (5 s): generic sequential certificate (`Step`: splitS/splitE/remU/remS/remE
  with cover lists + per-leaf hints), `apply`, `run`, and `run_sound`: if `run P st steps = some st'`, every
  VX-feasible point in `st` is in `st'`.  Exclusion tests are abstract (`Problem.Sound`); still to instantiate
  with boxTMD + ubPair (exSE: one vertex/side + 3 pair bounds < 0) and the VEC identities (layer 4).
  Note: each step re-scans lists (List.erase, membership), so the step list must be chunked per module.
- `AC/FrameP.lean`: frame with exclusions supplied as proofs (`StepOK`), `runP_sound`, `resOK`, `runP_final`.
- `AC/Inst.lean`: the VX problem in t = tan(x/2) coordinates (`VData.prob`; CSE/CU = VX with the exact
  polynomial vectors), `param` (box points = tOf (axOf b) u, |u| <= 1), witness theorems `exS_vtx`, `exE_vtx`,
  `exU_N`, `exU_E` (boxTMD + ubPair < 0 ⇒ exclusion).
- END-TO-END INSTANCES (generator spin/aclean/gen_small.py, sequential replay of rig_run.py, flat covers):
  * `AC/Tiny` (3 iterations: 21 TMs, 9 witnesses): `Tiny.ac_final`, 22 s total.
  * `AC/Small` (6 iterations, it0..it5, final 46 S boxes / 17,16,19 E boxes exactly as rig_A.log;
    212 steps, 608 witnesses, 450 TM theorems): `Small.ac_final`, standard axioms only.
    Times: Data 9 s, TM0+TM1 200 s (0.44 s per TM), Run 45 s (608 witnesses + runP), total ~4.3 min.
  Statement: every (t_S, t_E) in the root boxes satisfying VX on the 6 contact pairs (polynomial form) lies in
  the final boxes.  Not yet linked to poseR / the Euler-angle VX (layer 4) nor to the |a_S| <= 19 deg conclusion.
- Scaling to it13 (flat covers): ~3.7e5 witnesses x 0.074 s ≈ 7.6 h + TMs; with hierarchical covers (~3.8e4
  witnesses) ≈ 1 h + TMs.  Next: hierarchical covers in the generator (tree nodes as cover boxes), it13 run.
- TREE COVERS (spin/aclean/replay_tree.py + emit_tree.py): a cover is any ancestor node excluded against the
  removed box, justified against the sets at that moment (sequential, not against the final sets).
  * `AC/Small6` (6 iterations, tree covers): 203 witnesses (vs 608 flat), 443 TMs, `Small6.ac_final`, std axioms.
  * `AC/It13` (14 iterations of rig_run.py, final state exactly as rig_run): Data, TM0-23 (9266 TMs),
    W0-27 / R0-27 (~28.7k witness weight), Top -> `It13.ac_final`; build via build_ac2.sh (logs/ac_It13.txt).
- LAYER 4 DONE: `AC/Vec.lean` (generated by gen_vec.py, ~30 s): each polynomial vector = scaled numerator of
  the pose `poseR` applied to the base vertex / edge normal (`Pv_eq`, `Pn_eq`, `poseR_num`); `AC/Geo.lean`:
  Euler-angle VX ⇒ polynomial VX (`evx_to_vx`) for angles with |x| < π.
- LAYER 6 `AC/Geo2.lean` DONE (std axioms): `Item1Hyp x` (|a_S| ≤ 90°, centers ≤ 6°, spins ≤ 60°, Euler VX of
  triangles 2,3,4 against 0,1); `ac_conclude`: any AC certificate from `initRoot` whose final S boxes have
  |t_a| ≤ KS/2^40 ≤ 0.1658 and final E boxes |t_c| ≤ KE·37/2^46 ≤ 0.1178 gives |a_S| ≤ 19°, |c_m| ≤ 13.5°.
  `It13/Final.lean`: `item1_final` (KS = 180388626432, KE = 223338299392 from the final lists; identifications
  with `hSstd/hEstd/initRoot/PPstd` by rfl).  `AC/Link.lean`: `eulerBox_of` -> Step1's `EulerBox`.
- PACKING LINK (std axioms): `SP/Basic` (verbatim sphere-packing Basic.lean), `SP/Vertex.vertex_not_mem_openInterior`
  (interior-disjoint ⇒ no vertex in the other's open interior), `AC/VXPose` (`poseR` commutes with ×; `PoseMatches`;
  `evx_of_disjoint`, `item1_vx_of_packing`), `AC/GNonneg.g_nonneg_of_evx` (EulerBox + VX ⇒ all 12 g ≥ 0),
  `AC/Chain` (`n5_chain`, `FarCollarOutput`, `n5_chain_of_far`; built by chain_after.sh after It13).

## Layer 7: far -> Euler bridge and canonical labeling (Nov 14)
| file | content |
|---|---|
| AC/Bridge1 | `RotV`, rotation lemmas, `angle_of`, ZYX Euler decomposition `zyx` |
| AC/Bridge2 | `planarE`, `planarS` (equilateral triangle centered on an axis = rotated reference), 120° symmetries |
| AC/Bridge3 | `poseE` (equatorial identities + spin mod 120°), `poseS` (|a_S| ≤ 90° by relabel choice, |b|,|c| ≤ |t-π|) |
| SP/Relabel | cyclic vertex relabeling of triangles and packings |
| AC/Bridge4 | `FarCollarFar` (far coordinates, Q frame) ⇒ `ChainInput` (= `FarCollarOutput`) after relabeling |
| SP/Labeling, SP/Labeling2 | canonical order existence; `Far.Normalized` + `FarDom` coordinates with T0 at N |
| AC/Bridge5 | rotated packings, rotation gauge onto the N triangle |
| AC/Bridge6 | centers `cenT`, `Qmap` involution |
| AC/Bridge7 | mirror, `Congr`, D3 reduction ψ1 ∈ [0, π/3], `FarSearchClaimDom`, `chainInput_of_claim_dom` |
| AC/FarChain (pending/) | `n5_from_far_claim`: claim ⇒ every packing Congr to a configuration in the 2.65° cube with g ≥ 0 |

## Layer 8: root box and exact local uniqueness (Nov 14, 2026)
* `SP/Separation`: separating great circle -> center cosine <= 1/7 (`vs_dot_le`).
* `AC/Root`: `root_facts` (t1 <= pi/2, t_i >= 2r, t2, t3 <= pi - r), `FarSearchClaimRoot`, `chainInput_of_claim_root`.
* `AC/FarChain`: `n5_from_far_root`.
* `Loc/*`: the exact local certificate (exporter `n5_local_ext/exact_loc/export_lean.py`, Final from
  `tools/gen_final_loc.py`), `zero_of_local`.
* `Loc/Glue`: `x_zero_of_cube` (2.65° cube + g >= 0 -> x = 0).
* `AC/Unique`: `n5_unique_from_far_root` (C_{3h} up to congruence, modulo `FarSearchClaimRoot`).
* Build: `tools/membuild.py` (memory-aware, direct `lean -o`), then `after_rebuild*.sh` -> `check_v2.sh` replay.
