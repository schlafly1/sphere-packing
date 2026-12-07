# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Repair script as run on cyber1 on Dec 6, 2026 (absolute Windows paths kept; this header added).
import os, sys, json, time
sys.path.insert(0, r'C:\sd\grok\n4cert')
import numpy as np
from multiprocessing import Pool
from n4_priority import set_below_normal
from n4_const import make_spec, parse_eta
from n4_bb_cert import work_chunk
from n4_run_full import _presplit_boxes
RUN = r'C:\sd\grok\n4cert\run'
OUT = r'C:\sd\grok\n4cert\regen\pass1_tail1'
def init(): set_below_normal()
def main():
    spec = make_spec(parse_eta('0.01'), pdepth=4)
    surv = []
    for i in range(4096):
        d = json.load(open(os.path.join(RUN, 'pass0_main', f'chunk_{i:05d}.surv.json'), encoding='utf-8'))
        surv.extend(d.get('survivors') or [])
    print('pass0 survivors', len(surv), flush=True)
    boxes = _presplit_boxes(surv, spec, 3)
    print('pass1 boxes', len(boxes), flush=True)
    json.dump([np.asarray(b).tolist() for b in boxes], open(r'C:\sd\grok\n4cert\regen\pass1_boxes.json','w'))
    ids = [int(x) for x in sys.argv[1:]]
    jobs = [(i, np.asarray(boxes[i], dtype=np.float64), str(spec.eta), 4, 1_000_000, OUT, 0) for i in ids]
    t0 = time.time()
    with Pool(len(jobs), initializer=init) as p:
        for r in p.imap_unordered(work_chunk, jobs):
            print('DONE', r['idx'], r['nodes'], len(r['survivors']), r['sha256'], r['bytes'], f'{time.time()-t0:.0f}s', flush=True)
            json.dump(dict(idx=r['idx'], survivors=r['survivors'], why=r['why'], nodes=r['nodes'], sha256=r['sha256'], path=r['path'], bytes=r['bytes']),
                      open(os.path.join(OUT, f'chunk_{r["idx"]:05d}.surv.json'), 'w'), indent=1)
if __name__ == '__main__':
    main()
