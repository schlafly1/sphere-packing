#!/usr/bin/env python3
"""gen_ndfull.py  (wip-n6-ndfull; refactored on wip-generic; N6-ndfull.md, sphere-packing; realfp history 5caf049, docs/generic-grid.md)

Generates the gitignored modules of the full N=6 campaign theorem (all data as native_decide theorems) into
lean-n6/RealFPGridN6NDGen{,Pure,Tape,Gpu}/ (lean-n6/ of this sphere-packing checkout by default). A thin wrapper: the generator is grid/gen_nd.py, the N=6 layout is
grid/n6/n6_nd_config.py.

Usage: python3 n6/realfp/gen_ndfull.py --bulk DATA_DIR/bulk [--out LEAN_N6_DIR] [--only Z0,B028,F8651]
       [--generic-imports] [--pure | --iv-tape | --iv-gpu | --mode c|pure|iv-tape|iv-gpu] [--backend-guard]

Modes:
  (default / --mode c):    C format-5 checker into RealFPGridN6NDGen/
  --pure:                  pure-Lean format-5 checker into RealFPGridN6NDGenPure/
  --iv-tape:               batched CPU flat-tape checker (iv-tape) into RealFPGridN6NDGenTape/
  --iv-gpu:                batched GPU flat-tape checker (iv-gpu) into RealFPGridN6NDGenGpu/
  --backend-guard:         (with --pure) require IV64_BACKEND=pure.
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)   # n6_nd_config.py, next to this script
import realfp_dir; realfp_dir.add_grid_to_path()   # realfp's grid/gen_nd.py (REALFP_DIR or the checkout we run in)
import gen_nd, n6_nd_config

if __name__ == '__main__':
    argv = sys.argv[1:]
    # --generic-imports is accepted for compatibility; the generic imports are now always used.
    guard = '--backend-guard' in argv
    mode = None
    out_argv = []
    i = 0
    while i < len(argv):
        x = argv[i]
        if x in ('--generic-imports', '--backend-guard'):
            i += 1
        elif x == '--pure':
            mode = 'pure'; i += 1
        elif x == '--iv-tape':
            mode = 'iv-tape'; i += 1
        elif x == '--iv-gpu':
            mode = 'iv-gpu'; i += 1
        elif x == '--mode' and i + 1 < len(argv):
            mode = argv[i + 1]; i += 2
        elif x.startswith('--mode='):
            mode = x.split('=', 1)[1]; i += 1
        else:
            out_argv.append(x); i += 1
    if not any(x == '--bulk' or x.startswith('--bulk=') for x in out_argv) and not os.environ.get('N6_BULK'):
        sys.exit('gen_ndfull.py: give the campaign data directory with --bulk DATA_DIR/bulk (or set N6_BULK)')
    gen_nd.main(n6_nd_config.make_config(True, mode == 'pure', guard, mode=mode), out_argv)
