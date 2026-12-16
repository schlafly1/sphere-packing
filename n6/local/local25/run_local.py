#!/usr/bin/env python3
"""run_local.py - driver: Stage 1, then Stage 2 over a fine top split with a work queue, writing the certificate.
usage: run_local.py W_deg wc_deg nworkers [ntop] [outdir]"""
import sys, os, json, time, math, pickle
sys.dont_write_bytecode = True
import numpy as np
import multiprocessing as mp_
KINDS = {k: i for i, k in enumerate(['split', 'psatz', 'vin', 'lin', 'fbbt', 'lp'])}

def task(args):
    tid, lo, hi, wc, outdir = args
    import local_bnb as L
    rec = dict(lo=[], hi=[], clo=[], chi=[], parent=[], kind=[], info=[])
    t0 = time.time(); res = L.stage2_run(lo[None], hi[None], wc, budget=5 * 10**6, rec=rec)
    res['seconds'] = round(time.time() - t0, 2)
    np.savez_compressed(f'{outdir}/t{tid:05d}.npz', lo=np.array(rec['lo']), hi=np.array(rec['hi']),
                        clo=np.array(rec['clo']), chi=np.array(rec['chi']), parent=np.array(rec['parent'], np.int64),
                        kind=np.array([KINDS[k] for k in rec['kind']], np.int8))
    pickle.dump(rec['info'], open(f'{outdir}/t{tid:05d}_info.pkl', 'wb'))
    return tid, res

if __name__ == '__main__':
    W_deg, wc_deg, nw = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
    ntop = int(sys.argv[4]) if len(sys.argv) > 4 else 1024
    outdir = sys.argv[5] if len(sys.argv) > 5 else f'cert_W{W_deg}_wc{wc_deg}'
    os.makedirs(outdir, exist_ok=True)
    import local_bnb as L
    t0 = time.time()
    rng, masks, Mp, edges = L.stage1(W_deg, 256)
    t1 = time.time() - t0
    print('stage1', {k: [round(math.degrees(v[0]), 3), round(math.degrees(v[1]), 3)] if v else None for k, v in rng.items()}, round(t1, 1), flush=True)
    assert all(v is not None for v in rng.values())
    np.savez_compressed(f'{outdir}/stage1.npz', edges=edges, masks=masks, **{f'pair_{i}{j}': Mp[(i, j)] for i in range(1, 6) for j in range(i + 1, 6)})
    W = float(np.nextafter(math.radians(W_deg), np.inf))
    lo = np.zeros(15); hi = np.zeros(15)
    for k in range(1, 6):
        lo[3*k-3:3*k-1] = -W; hi[3*k-3:3*k-1] = W; lo[3*k-1], hi[3*k-1] = rng[k]
    boxes = [(lo, hi)]; top = []
    while len(boxes) < ntop:
        b = boxes.pop(0); q = int(np.argmax(b[1] - b[0])); m = 0.5 * (b[0][q] + b[1][q])
        l1, h1 = b[0].copy(), b[1].copy(); h1[q] = m; l2, h2 = b[0].copy(), b[1].copy(); l2[q] = m
        top.append((b[0], b[1], q, m)); boxes += [(l1, h1), (l2, h2)]
    pickle.dump(dict(start=(lo, hi), top=top, boxes=boxes), open(f'{outdir}/top.pkl', 'wb'))
    wc = float(np.nextafter(math.radians(wc_deg), -np.inf))
    jobs = [(t, b[0], b[1], wc, outdir) for t, b in enumerate(boxes)]
    tot = {}; done = 0; incomplete = []
    with mp_.Pool(nw) as pool:
        for tid, r in pool.imap_unordered(task, jobs):
            done += 1
            if not r['complete']: incomplete.append(tid)
            for k, v in r.items():
                if isinstance(v, (int, float)) and not isinstance(v, bool): tot[k] = tot.get(k, 0) + v
            if done % 32 == 0 or done == len(jobs):
                print(f'{done}/{len(jobs)} tasks, {tot.get("processed", 0)} boxes, {time.time() - t0:.0f}s', flush=True)
    summ = dict(W_deg=W_deg, wc_deg=wc_deg, stage1_seconds=round(t1, 1),
                stage1_ranges_deg={k: [math.degrees(v[0]), math.degrees(v[1])] for k, v in rng.items()},
                start_box_lo=lo.tolist(), start_box_hi=hi.tolist(), top_boxes=len(boxes),
                stage2_complete=not incomplete, incomplete_tasks=incomplete, stage2_totals=tot,
                wall_seconds=round(time.time() - t0, 1))
    json.dump(summ, open(f'{outdir}/summary.json', 'w'), indent=1)
    print(json.dumps(summ, indent=1))
