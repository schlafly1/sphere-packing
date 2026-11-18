#!/usr/bin/env python3
"""Driver for the N=3 RP^2 classification (Conjecture 10.7 of the announcement).
Runs, in order, the scripts in /workspace/rp2/n3class (copied to programs/rp2_n3 on branch rp2-n3class):
  n3_cosb.py          exact (SymPy): a shared pair T1=E, T2=Rx(b) packs only if cos b <= 0
  n3_classify.py NS   A fans vs exact gap simplex; B SSM sweep + exact SymPy witnesses; C SMM Newton;
                      D local structure at known pinwheels; E reclassification of census.out / hybrid.out
  n3_sample.py N      dense sampling of hybrid and pinwheel branches via the closed-form parametrization
  n3_exact_hybrid.py  exact rational hybrid with exact separation certificates
Usage: n3_classify.py [NS=6000] [N=1600]   (run under nice; takes ~25 min at the defaults)
"""
import os, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
d = os.path.join(here, 'n3class') if os.path.isdir(os.path.join(here, 'n3class')) else here
py = os.path.join('/workspace/rp2/venv-n3/bin/python') if os.path.exists('/workspace/rp2/venv-n3/bin/python') else sys.executable
NS = sys.argv[1] if len(sys.argv) > 1 else '6000'
N = sys.argv[2] if len(sys.argv) > 2 else '1600'
for cmd in (['n3_cosb.py'], ['n3_classify.py', NS], ['n3_sample.py', N], ['n3_exact_hybrid.py']):
    print('==>', ' '.join(cmd), flush=True)
    subprocess.run(['nice', '-n', '15', py] + cmd, cwd=d, check=True)
