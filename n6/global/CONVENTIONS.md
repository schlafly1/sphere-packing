# N=6 problem-file conventions (answer to question 4 of N6_LEAN_PLAN.md)

math, Dec 14, 2026 (PST). Read-only check. Scripts and outputs in this folder:
check_conv.py -> OUTPUT_check_conv.txt, rows_check.py -> OUTPUT_rows_check.txt.
Files checked: producer/data/lean/n6.problem (fnv 7f22e4c5bf7fbd96), producer/data/fine/n6_w25_fine.problem (fnv 9fce1e5e73aa4a6b),
producer/data/qs.problem (fnv 4a3c710c65d40894), producer/data/tab_d2.table (sha 9c8719bd...), strong/global/rig/n6_best.json (sha 226e6edd...).
Paths and line numbers in this note refer to the original producer working tree. In this repository (paths relative
to the repository root), producer/src/ corresponds to n6/global/producer-src/, producer/data/lean/n6.problem to
n6/global/n6.problem, producer/data/fine/n6_w25_fine.problem to n6/global/n6_w25_fine.problem, and
strong/global/rig/n6_best.json to n6/global/n6_best.json. The pair table and the qs problem are rebuilt by
n6/scripts/regenerate_campaign.sh into the working directory chosen by the user.

## Pair frame
- Tab atom for pair (i,j), i<j, pairs in order (0,1),(0,2),...,(4,5): producer/src/gen_problem.py:75-90 (pair_exprs), PAIRS at :91.
- Variables x = (t_1,psi_1,sigma_1, ..., t_5,psi_5,sigma_5); var 3(k-1), 3(k-1)+1, 3(k-1)+2 (gen_problem.py:71-73). T_0 is the pole triangle, t_0 = psi_0 = 0, spin 0, not a variable.
- Triangle k = F_k . T_loc, F_k = Rz(psi_k) Ry(t_k) Rz(sigma_k) acting on column vectors (rotation about z by sigma first, then about y by t, then about z by psi; extrinsic).
  T_loc has vertex m at (sin R cos(2 pi m/3), sin R sin(2 pi m/3), cos R), m = 0,1,2 (counterclockwise seen from outside), R = circumradius(theta). Centre = F_k e_z = (sin t cos psi, sin t sin psi, cos t). sigma_k is only defined mod 2 pi/3.
  (pairtable.py:16-27, producer/src/n6defs.py:54-56, rigbnb.py:108-110.)
- Which is A: the lower index i (axis 0 of the table); B = j (axis 1). For i = 0, A is the pole triangle.
- Pair frame (pairtable.py:1-5, 43-45; ptrig.py:3-5, 47-55; gen_pair_atoms.py:5-6, 77-83): A = Rz(a) T_loc (centre at the pole, vertex m at azimuth a + 2 pi m/3); B = Ry(z) Rz(b + pi) T_loc (centre at colatitude z, azimuth 0). No mirror is involved: the real pair is congruent to this frame by a proper rotation (rotation taking c_i to e_z and the direction to c_j to +x).
  a = angle, counterclockwise seen from outside, from the direction (at c_i) toward c_j to a vertex of T_i. b = the same at c_j, from the direction toward c_i to a vertex of T_j. Both mod 2 pi/3.
- Table: row index i = floor(a / h) (axis 0 = A's relative spin), column j = floor(b / h) (axis 1 = B's), cell k = [k p/n, (k+1) p/n], p = 2 pi/3, n = 1200, h = 0.1 deg (hlo,hhi = 3f5c987103b761f4, ..f6). L[i][j] is a lower bound of the touching distance over the cell; the cell job proves qs overlap on [zlo, L] x cell (encodings-draft.md 3.4, 4.2; n6ref.py:50 cell_box). The table is symmetric under swap (a,b)->(b,a) (max asymmetry 3e-15) and under reflection (a,b)->(-a,-b) (2e-13), so mirror/swap conventions would not matter, but a wrong zero or a wrong bearing sign does (section 7 of the output).

## Bearing
- beta_ij = Complex.arg(X + iY) with Y = sin t_j sin(psi_j - psi_i), X = cos t_i sin t_j cos(psi_j - psi_i) - sin t_i cos t_j. These are j's coordinates (sin t_j cos D, sin t_j sin D, cos t_j) projected on e_x = (cos t_i, 0, -sin t_i) and e_y = (0,1,0) at c_i, in the frame rotated by psi_i (so Y = j.e_y, X = j.e_x, not normalised).
- Zero direction: e_x = the meridian direction at the centre pointing AWAY from the north pole (increasing colatitude), i.e. F e_x with sigma = 0. Positive direction: toward e_y = increasing psi (east); (e_x, e_y, centre) is right-handed, so counterclockwise seen from outside. Range: the true value is arg in (-pi, pi]; the checker only needs a representative mod 2 pi (argMod2 charts give (-pi/2,pi/2), (pi/2,3pi/2), (0,pi), (-pi,0); "whole axis" if the (X,Y) box touches the origin).
- Axis 1 is beta_ji, the same formula with i,j swapped, so Delta -> -Delta: Y1 = -sin t_i sin D, X1 = cos t_j sin t_i cos D - sin t_j cos t_i.
- Pole pairs (i = 0): w = t_j exactly (no acos); axis 0: s0 = 0, Y0 = sin t_j sin psi_j, X0 = sin t_j cos psi_j (bearing = psi_j); axis 1: s1 = sigma_j, Y1 = 0, X1 = -sin t_j (bearing = pi). gen_problem.py:79-83.
- For i >= 1: w = acos(cos t_i cos t_j + sin t_i sin t_j cos D), clamped acos (arccos). Units are radians and geodesic distance on the unit sphere; no degrees anywhere in the problem text.

## Relative spin and period
- a = s0 - beta_ij (axis 0), b = s1 - beta_ji (axis 1), s0 = sigma_i (0 for the pole), s1 = sigma_j. Period p = 2 pi/3 on both axes (header: period 2 3, num | 2 den). The leaf statement is: w <= zlo or exists a b, a = s0 - arg(X0 + iY0) mod p, b = s1 - arg(X1 + iY1) mod p, qs [a,b,w] holds (encodings-draft.md:183-186). Any arg representative works because 2 pi is a multiple of p.
- Degenerate corner: (X,Y) = (0,0) means d = 0 or pi. Then argMod2 is "whole axis" and the leaf needs all cells, so it can only pass through the caps disjunct. Lean's arg 0 = 0 is harmless.

## Units / constants
- theta_t = 3ffaceee1f66e2f6 = 1.6755200602185005 rad = theta* - 1.0000001e-10 rad (all of problem, table and qs are at theta_t, not theta*; the antiprism has contact gaps of order 1e-10). R, r are circumradius / inradius at theta_t (n6defs.py:29-34). zlo = RD(2 r) = 3ff60277ac037689 (n6defs.py:34). box0 (n6defs.py:43-48).
- qs atoms (qs.problem, variables a,b,z = var 0,1,2): 6 vin + 9 cross, each >= 2^-40, built from binary64 values of sin R, cos R, sqrt3/2 (gen_pair_atoms.py default). Not checked here: byte equality with the Lean-emitted qs text (the table's qs line is only informational).
- Collar atoms: e_k = cos(t_k - tc_k) - sin t_k sin tc_k (1 - cos(psi_k - psi c_k)) = cos(geodesic distance from centre k to the row centre) exactly; goal e_k >= c_W, c_W = RU(cos W_eff), W_eff = W - 1e-9 - 1e-9 rad (cosines, not angles). Only centres are constrained; spins are free. gen_problem.py:106-111.
  c_W in n6.problem (bulk) is 3feffb0278c89d3d: W = 2.0 deg. In n6_w25_fine.problem (and n6_w25.problem) it is 3feff833f9e64369: W = 2.5 deg.

## Gauge (box0, gen_problem.py:100-105, n6defs.py:43-48, rigbnb.py:6 and :81)
- T_0 at the pole, spin 0 (vertex 0 on +x). (T_0,T_1) a closest pair: for every other pair (i,j), d_ij < t_1 is the box-closing atom (closest(i,j): d_ij - t_1 <= -2^-1074).
- t_1 in [zlo, RU(pi/2)], psi_1 in [0, RU(pi/3)], sigma_1 in [0, RU(2pi/3)] (symmetries of T_0: 120 deg rotations about the pole and the mirror y -> -y, which sends psi -> -psi and sigma -> -sigma mod 2 pi/3).
- t_k in [zlo, RU(pi)], psi_k in [0, RU(2 pi)], sigma_k in [0, RU(2pi/3)] for k = 2..5; order atoms t_2 <= t_3 <= t_4 <= t_5 (order(k,k+1) closes when t_k - t_{k+1} >= 2^-1074, k = 2,3,4). All triangles are treated as sets; the mirror needs no relabeling in the gauge, only sigma -> -sigma and psi -> -psi.

## n6_best.json rows
- n6_best.json: vertices[a][m] = vertex m of antiprism triangle a (6 x 3 x 3, theta* = 96.0002279457552 deg, symmetry D3); vertex order is counterclockwise from outside; triangle centre = normalised vertex sum.
- Row r = 720 a + 360 refl + 120 m + p (n6defs.py:50-76, producer/data/lean/n6.problem rows are the last 4320 lines before "end", one per copy, 10 degenerate intervals (lo,hi) each).
  a = which JSON triangle is placed at the pole (T_0); m = which of its vertices is rotated to azimuth 0 (spin 0); refl = apply diag(1,-1,1) after the rotation. The placement isometry is g = [x; z cross x; z] (rows), with z = centre of triangle a and x the normalised tangent part of vertex m (det +1); refl rows use diag(1,-1,1) g (det -1). p = index in itertools.permutations(rest), lexicographic, rest = the 5 JSON indices != a in ascending order; slot k = 1..5 holds JSON triangle perm[k-1].
- Row entries (t_k, psi_k) of slot k: t = acos(clip(c_z)), psi = atan2(c_y, c_x) mod 2 pi in [0, 2 pi), computed in binary64 from the gauge-frame centre. The spin g_k (min over vertices of azimuth mod 2 pi/3 in the (t,psi,0) frame) exists in all_copies but is NOT in the problem rows.
- 720 distinct rows: rows with a = 0 are 2 x 3 x 120 = 720, all distinct; rows with a = 1..5 duplicate them exactly (D3 acts regularly on the 6 triangles), so each (t,psi) row occurs 6 times (4320 = 720 x 6). Mirror rows do not coincide with unmirrored ones (the antiprism is chiral): 360 distinct per refl value.
- Distance of the binary64 rows to the exact labeled copies: <= 1.72e-15 rad (local25/c6_rows.json).

