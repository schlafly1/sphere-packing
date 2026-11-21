#!/usr/bin/env python3
# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""genv2.py NAME K... : switch cell modules C<K> of N5Native/<NAME> to the second-chance checker.
Writes G<K>.lean (same cells, `theorem ok2_i : genAndChk2 c_i = true := by native_decide`, imports
N5Native.GenAndChk2) and rewrites the T parts that use them: `import .C<K>` -> `import .G<K>`,
`genAndChk_acc _ ok_i` -> `genAndChk2_acc _ ok2_i`, plus `import N5Native.Sound2`. Idempotent; C<K>.lean kept.
Records the set in N5Native/<NAME>/v2.json."""
import json, sys, re, os
NAME = sys.argv[1]; dd = f'N5Native/{NAME}'; ns = f'N5Native.{NAME}'
P = json.load(open(f'{dd}/plan.json'))
vf = f'{dd}/v2.json'; V = set(json.load(open(vf))) if os.path.exists(vf) else set()
V |= {k if k.startswith('C') else f'C{k}' for k in sys.argv[2:]}
for m in sorted(V):
    k = m[1:]
    if not os.path.exists(f'{dd}/C{k}.lean'): continue   # already converted; the replaced C<k> was removed
    src = open(f'{dd}/C{k}.lean').read()
    src = src.replace('import N5Native.GenAndChk\n', 'import N5Native.GenAndChk2\n', 1)
    src = re.sub(r'theorem ok_(\d+) : genAndChk c_\1 = true', r'theorem ok2_\1 : genAndChk2 c_\1 = true', src)
    src = src.replace('/-! cells,', '/-! second-chance checker `gc2`; cells,', 1)
    open(f'{dd}/G{k}.lean', 'w').write(src)
for t, cells in P['parts'].items():
    f = f'{dd}/{t}.lean'; s = open(f).read(); s0 = s
    for m in V:
        k = m[1:]
        if f'import {ns}.C{k}\n' not in s: continue
        s = s.replace(f'import {ns}.C{k}\n', f'import {ns}.G{k}\n')
        for i in P['modules'][m]['cells']: s = s.replace(f'genAndChk_acc _ ok_{i},', f'genAndChk2_acc _ ok2_{i},')
    if s != s0:
        if 'import N5Native.Sound2\n' not in s:      # first import, after the copyright header if there is one
            h = s.index('-/\n') + 3 if s.startswith('/-\nCopyright') else 0
            s = s[:h] + 'import N5Native.Sound2\n' + s[h:]
        open(f, 'w').write(s); print('rewrote', t)
json.dump(sorted(V), open(vf, 'w')); print('v2 modules', sorted(V))
