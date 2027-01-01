# N=6 local collar certificate (2.5°, D3 antiprism) — realfp extended format-5

Historical note on the original certificate run. The sources are now in n6/local/wleaf/; the certificate is stored compressed in n6/local/data/. When this note was written, no lake builds had been run.
The checker is lean's `rfg_check_w` from realfp wip-wleaf 3507a00 (RealFPMathlib/c/grid_w.c), #included unmodified into wprod.c.

## Files
- problem: `local25w.problem`, 17,019,952 bytes, sha256 847257a4b972027aa4a9bb81c069196f5613fb1ede4bb95713e57f2c297e61b5, fnv1a64 46c49fbcddc8891d
  (header: realfp-grid-problem 5 / draft 1 / d 18 / split 15 / wleaf 1 / xcut 1 / splitrule widest; no auto line)
- certificate: `final/local25w.hex`, 313,216,988 bits, 78,304,248 bytes (78,304,247 hex chars + newline),
  sha256 1bd88fa23785fe9a17302c1a961930f5a0616cc4b27ed5cd4f13e839993ee88c
- per-task trees: `full/tNNNNN.{hex,json}` (1,024 tasks, all accepted); Stage 1 slabs: `stage1/sNNNN.{hex,json}` (10, all accepted)
- per-task producer version/flags: `final/provenance.json`; the whole-tree check log: `final/finish.log`, `final/check.time`
- producer source snapshot: `final/wprod.c` (v4)

## Reproduce
```sh
cd n6/local/wleaf   # from the repository root; recommended: see n6/scripts/regenerate_local_cert.sh
python3 run_gen.py                      # problem file local25w.problem (+ .json with sha/fnv)
python3 export_tasks.py                 # local25 npz/pkl -> tasks/tNNNNN.bin
sh mk.sh                                # realfp interval kernels + CORE-MATH -> clib/librfk.a, clib/wprod
python3 stage1_boxes.py                 # stage1_slabs.f64
seq 0 9 | xargs -P 3 -I{} nice -n 19 ./clib/wprod local25w.problem tasks stage1 --search stage1_slabs.f64 {} --sdepth 80
./run_full.sh 5                         # all tasks (resumable), wprod v3 flags --fdepth 20 --slabsearch 18
./rerun_v4.sh                           # tasks rejected by v3 -> wprod v4 (active-edge candidates)
#   task 868 needed: ./clib/wprod_v4 local25w.problem tasks full 868 --fdepth 26 --slabsearch 24 --active 48
#   task 935 (centre, 104,019 local25 nodes): ./clib/wprod_v3 local25w.problem tasks pilot2 935 --fdepth 20 --slabsearch 18
python3 assemble2.py full final/local25w.hex
WPROD_CHECKROOT=final/local25w.hex ./clib/wprod_v4 local25w.problem tasks final --l0 0
```
Producer versions differ only in how they search; any version's tree is judged solely by rfg_check_w. For a
bit-identical rebuild use the version/flags in provenance.json (approximately: v3 = current wprod.c with --active 0 but MAXC 48; v1 = additionally
--slabsearch 0 --fdepth 14; v4 = current wprod.c). The simplest reproducible path is to rerun all tasks with v4.

## Result (Mon Dec 14 2026, PST)
Whole-tree check: `rfg_check_w` on the problem box at l0 = 0: accepted = 1, check_s 1502.89, wall 25:03, user 1502.0 s, peak RSS 251,236 kB, exit 0, finished 13:11:53 PST.
Inputs: 1,024/1,024 task trees accepted, 10/10 Stage 1 slabs accepted.
