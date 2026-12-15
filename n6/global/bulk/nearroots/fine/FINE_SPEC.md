# Proposed realfp change for the N=6 fine (refined) pair table (math, Dec 13 2026, PST)

Status: producer-side only. lean's checker does not accept the fine leaf today, so nothing here has changed realfp.

## 0. Which table (v2 is THE table; v1 is superseded)
The table to adopt is data/fine/tab_fine_v2.refine: file sha256 0922e0aced5fdf56653326cecad86bd111122b1583b4584feb45a0ff4ff4ac7a,
body sha256 42be4b53b893f8972d5a7f0525b7605d9541e3ed7f674f8b435fca7c4a11a491 (the value in the problem's 'refine' line).
Problem text: data/fine/n6_w25_fine.problem (sha256 e0aeb4029c4b65ce612f4c46f9e45d4bdfc98338f551ed695f397eb4c2c320f7).
v1 (tab_fine_v1.refine, file sha256 1260a759abd03eead77ae256118a5c240e199949a75de12aea2e7b42351b4c6d, body 4db88f74...) was built from the
rig's float lower bounds (max with the coarse value) and certified with realfp-grid batch: 1,874,048 fine cells, 1,869,246 certified, and
4,802 FAILED (fine rows I about 472-475, columns J about 1396-1411, inside 301 coarse cells; the rig value exceeds the coarse
value by 0.000314 to 0.00104 and realfp cannot prove it). Fix: those 4,802 entries were lowered by 1e-5 and re-certified; all 4,802
certified at the first rung (data/fine/cert/lower_v2.npz, lower_v2.log). Everything else is unchanged, so v2 differs from v1 only in
those cells. Every tree that used any of the 4,802 cells was regenerated under v2 (117 affected shards, 457 sub-box trees, plus the
fine job records of tops 3 and 11). No v1 tree that uses a lowered cell is kept anywhere. A negative control (raising entries by
0.0005-0.02) made the certificate fail 40/40, so the certificate really does bite. The rest of this note describes v2.

## 1. Table file: realfp-grid-refine 1 (data/fine/tab_fine_v2.refine)
    realfp-grid-refine 1
    draft 1
    base <sha256 of the coarse table body>      9c8719bd... (tab_d2)
    sub 4                                       refinement factor per axis
    axis 4800 3f3c987103b761f4 3f3c987103b761f6  = tab.py header 4800 (exactly the coarse hlo, hhi / 4)
    axis 4800 3f3c987103b761f4 3f3c987103b761f6
    zlo 3ff60277ac037689                        same as the base table
    qs 4a3c710c65d40894                         same qs problem as the base table
    cells 117128                                number of refined coarse cells
    C <i> <j> <sub*sub binary64 hex>            refined coarse cell (i, j); entries for fine cells (4i+a, 4j+b), a-major
    # sha256 <body digest>
- C lines are strictly increasing in (i, j). Entries are finite. Fine cells of unrefined coarse cells inherit L(i, j).
- Certificate (TabCert for the refinement): for every refined fine cell (I, J) with entry > zlo, a tab job on
  cell_box(I, J, hlo_f, hhi_f, hlo_f, hhi_f, zlo, Lf(I, J)), with the qs problem and sr = 1, exactly as 'tab.py jobs' does for the base table.
  Inherited cells need no job: the real fine cell [I p/4800, (I+1) p/4800] lies inside the real coarse cell [i p/1200, (i+1) p/1200], i = I div 4.
- Producer data: tab_d2's coarse values from rig_h01 (the certified base); refined values max(rig fine lower bound, coarse value)
  from the rig's fine_h0025.npz (region6: max-norm 6 deg around the 8 antiprism contact points, all copies).
  Every refined fine cell (1,874,048) was then certified independently with realfp-grid batch on the outward cell boxes above.

## 2. Problem text
One extra line right after the 'table' line: 'refine <refine body sha256> 4800 4800 4'
(data/fine/n6_w25_fine.problem). At most one refinement per table. The fnv of the problem changes.

## 3. Leaf code (no change to any existing code or width)
    fine leaf ::= 0 1 1 1 0  E  t      E = wOf(m) one bits (the unused tab-atom escape value 2^wOf(m) - 1; needs m < 2^wOf(m)),
                                       t = tab atom index, wOf(m) bits, t < m.
For N=6, m = 15, so a fine leaf is 01110 1111 tttt (13 bits); a plain tab leaf is 01110 tttt (9 bits). Bulk trees never use t = 15,
so every existing tree decodes unchanged. Cut nodes keep 'wOf(T)' table bits (T stays 1; the refinement is not a separate table).

## 4. Checker rule for a fine leaf with atom t on box B
Same tape, argMod2 and index rule (draft 3.4.2) as the tab leaf, on the fine grid: n = 4800, hlo_f, hhi_f from the refine header.
Accept iff W.hi <= zlo, or every fine cell (I mod n, J mod n) in the index ranges has zlo < Lf and W.hi <= Lf
(Lf = refined entry or inherited coarse entry). A whole-axis range is allowed by the rule (the producer never emits one; it
only emits spans <= 64 fine cells per axis). Soundness statement is the tab-leaf statement with the fine cells.

## 5. Lean work needed (lean's call, Roger's go-ahead)
1. parse/emit the refine file and the refine line (problemTextX); 2. TabCert for the refinement (checkTabRows over the 1.87M
refined fine cells, same jobs format with axis n = 4800); 3. decoder + leafOKX case for the escape code; 4. soundness lemma
(index monotonicity is the same lemma; inheritance by real cell inclusion); 5. campaign tooling for passes 3 and 4 and
chunk refs '@3:q/j'.
