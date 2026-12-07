# Four-squares certified run (eta = 1/100)

Summary of the certified search for four congruent regular spherical squares at test radius
`RT = 0x1.12ccf7237be1bp+0`, run on cyber1 from 11:39 AM PST Dec 1 to 6:48 PM PST Dec 5, 2026,
and of its replay (9:07 PM PST Dec 5 to 2:34 AM PST Dec 6, plus the repair on Dec 6).
Programs: [`../../programs/squares_cert/`](../../programs/squares_cert/).  Write-up:
[`../../manuscripts/four-squares-certified/four_squares_certified.pdf`](../../manuscripts/four-squares-certified/four_squares_certified.pdf).

| file | contents |
|---|---|
| `summary.json` | constants, per-pass counts (files, nodes, leaves by kind, open boxes, bytes), run and replay times, the repair, and the node-counter note |
| `manifest.sha256.txt` | one line per certificate: SHA-256 of the whole file, path, bytes, main-tree nodes, survivors (5040 lines) |
| `chain_check.json` | output of `n4_chain_check.py` on the merged replay results (`"ok": true`) |
| `regen_replay.jsonl` | replay records of the three regenerated pass-1 chunks 73, 74, 76 |

The certificates themselves (5040 `.n4c` files, 7,533,272,370 bytes) are not in the
repository.  SHA-256 of `manifest.sha256.txt`:
`5d66afafdd5dd773975f2acf9ab4be9546e9ace110e5f55c75780afd383e8bab`.

Totals: 5040 files accepted, 78,661,450 main-tree nodes, 118 open boxes passed to later
passes, 0 open boxes at the end.  The runner's status counter reads 78,661,433; the 17-node
difference is a counter artifact of the first, crashed start (see `summary.json` and the
manuscript), not a difference in the certificates.
