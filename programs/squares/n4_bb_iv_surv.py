# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""INTERVAL version of n4_bb_surv (uses n4_bb_iv kills). Re-run undecided survivors of n4_bb at the same eta with a larger node cap (and optional pre-split for parallelism).
usage: python n4_bb_surv.py eta workers [presplit] ; env MAXNODES (default 5e7).
Input: survivors of n4_bb_ckpt_eta*.json (or of a previous pass n4_bb_surv_eta*_pass*.json); output: next pass file.
Mid-run checkpoint <out>.ckpt.json every ~60 s; rerunning the same command resumes.
Every box is accounted for: it is either killed (reason counted) or re-emitted as a survivor."""
import numpy as np, json, sys, os, time, glob
from multiprocessing import Pool
import n4_bb_iv as V, n4_bb as Bb  # interval-hardened (patches applied on import)
if __name__ == '__main__':
    eta = float(sys.argv[1]); Wk = int(sys.argv[2]); pre = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    maxnodes = int(float(os.environ.get('MAXNODES', 5e7))); tag = f'eta{eta:g}'; RT = Bb.RS + eta
    if os.environ.get('SRC'):         # explicit survivor file; output n4_bb_surv_<tag>_<PASSNAME>.json
        src = os.environ['SRC']; S = json.load(open(src))['survivors']; p = os.environ.get('PASSNAME', 'src')
    elif os.environ.get('TAIL') == '1':   # undone chunks of the main checkpoint (main run stopped), processed as boxes
        ck = json.load(open(f'n4_bb_iv_ckpt_{tag}.json')); done = set(ck['done']); C = V.chunks(eta, 12)
        S = [C[i].tolist() for i in range(len(C)) if i not in done]; src = f'tail of n4_bb_iv_ckpt_{tag}.json'; p = 'tail'
    else:
        prev = sorted([f for f in glob.glob(f'n4_bb_iv_surv_{tag}_pass[0-9]*.json') if 'ckpt' not in f], key=lambda s: int(s.split('pass')[1].split('.')[0]))
        src = prev[-1] if prev else f'n4_bb_iv_ckpt_{tag}.json'; S = json.load(open(src))['survivors']; p = len(prev) + 1
    boxes = [np.array(b[1] if len(b) == 2 and isinstance(b[0], int) else b) for b in S]
    for _ in range(pre): boxes = [h for b in boxes for h in Bb.split(b, RT)]
    out = f'n4_bb_iv_surv_{tag}_pass{p}.json' if isinstance(p, int) else f'n4_bb_iv_surv_{tag}_{p}.json'; ck = out.replace('.json', '.ckpt.json')
    st = dict(src=src, nboxes=len(boxes), maxnodes=maxnodes, done=[], nodes=0, survivors=[], why={})
    if os.path.exists(ck):     # resume: only if it is the same pass (same source, box count, node cap)
        c0 = json.load(open(ck))
        if (c0['src'], c0['nboxes'], c0['maxnodes']) == (src, len(boxes), maxnodes): st = c0
        else: sys.exit(f'checkpoint {ck} does not match this pass; move it away first')
    done = set(st['done']); todo = [(i, b, eta, maxnodes) for i, b in enumerate(boxes) if i not in done]
    print(f'{tag} pass{p}: {len(S)} survivors from {src} -> {len(boxes)} boxes ({len(todo)} todo), maxnodes={maxnodes}', flush=True)
    t0 = last = time.time()
    with Pool(Wk) as pool:
        for n, (i, nodes, surv, why, _ss) in enumerate(pool.imap_unordered(V.work, todo)):
            st['done'].append(i); st['nodes'] += nodes; st['survivors'] += surv
            for k, v in why.items(): st['why'][k] = st['why'].get(k, 0) + v
            if time.time() - last > 60 or n == len(todo) - 1:
                json.dump(st, open(ck+'.tmp', 'w')); os.replace(ck+'.tmp', ck); last = time.time(); el = last - t0
                print(f'{len(st["done"])}/{len(boxes)} nodes={st["nodes"]} surv={len(st["survivors"])} why={st["why"]} el={el:.0f}s eta={el/(n+1)*(len(todo)-n-1):.0f}s', flush=True)
    json.dump(st, open(out, 'w')); print('done pass', p, 'survivors', len(st['survivors']), flush=True)
