# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Time selected pre-split chunks (historically hard ones by default).

usage:
  python -u n4_time_chunks.py --outdir OUT --chunks 3201,3209,3217,0 --maxnodes 2500 --workers 1
"""
from __future__ import annotations
import argparse, json, os, sys, time
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from n4_priority import set_below_normal
from n4_const import make_spec, parse_eta, domain_contains_true
from n4_bb_cert import work_chunk, pre_split


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--outdir', required=True)
    ap.add_argument('--eta', default='0.01')
    ap.add_argument('--nsplit', type=int, default=12)
    ap.add_argument('--pdepth', type=int, default=4)
    ap.add_argument('--maxnodes', type=int, default=2500)
    ap.add_argument('--workers', type=int, default=1)
    ap.add_argument('--chunks', default='3201,3209,3217,3313,0')
    args = ap.parse_args()
    try:
        sys.stdout.reconfigure(line_buffering=True)
    except Exception:
        pass
    pri = set_below_normal()
    print(f'priority={pri}')
    os.makedirs(args.outdir, exist_ok=True)
    spec = make_spec(parse_eta(args.eta), pdepth=args.pdepth)
    fails = [f for f in domain_contains_true(spec) if not f.startswith('EMPTY_DOMAIN')]
    if fails:
        print('DOMAIN FAIL', fails); return 1
    boxes = pre_split(spec.domain, spec, args.nsplit)
    ids = [int(x) for x in args.chunks.split(',') if x.strip() != '']
    print(f'eta={spec.eta} RT={spec.RT!r} nsplit={args.nsplit} chunks={len(boxes)} '
          f'timing {ids} maxnodes={args.maxnodes}')
    results = []
    t_all = time.time()
    for i in ids:
        if not (0 <= i < len(boxes)):
            print(f'skip {i}: out of range'); continue
        t0 = time.time()
        r = work_chunk((i, boxes[i], str(spec.eta), args.pdepth, args.maxnodes, args.outdir, args.nsplit))
        el = time.time() - t0
        rec = dict(idx=i, nodes=r['nodes'], survivors=len(r['survivors']), why=r['why'],
                   bytes=r['bytes'], sha256=r['sha256'], seconds=el,
                   nodes_per_sec=(r['nodes'] / el if el else None),
                   bytes_per_node=(r['bytes'] / r['nodes'] if r['nodes'] else None),
                   capped=(r['nodes'] > args.maxnodes or len(r['survivors']) > 0 and 'SURVIVOR' in r['why']))
        results.append(rec)
        print(f"chunk {i}: nodes={r['nodes']} surv={len(r['survivors'])} why={r['why']} "
              f"{el:.2f}s {rec['nodes_per_sec']:.2f} n/s  {rec['bytes_per_node']:.1f} B/node  "
              f"sha={r['sha256'][:16]}", flush=True)
    el = time.time() - t_all
    rates = [x['nodes_per_sec'] for x in results if x['nodes_per_sec'] and x['nodes'] >= 20]
    mean = (sum(rates) / len(rates)) if rates else None
    summary = dict(priority=pri, eta=str(spec.eta), RT=spec.RT, maxnodes=args.maxnodes,
                   results=results, seconds=el, mean_nodes_per_sec=mean,
                   mean_from_chunks_with_at_least_20_nodes=rates)
    outp = os.path.join(args.outdir, 'timing.json')
    json.dump(summary, open(outp, 'w'), indent=1)
    print('TIMING SUMMARY', json.dumps({k: summary[k] for k in summary if k != 'results'}, indent=1))
    print('wrote', outp)
    return 0


if __name__ == '__main__':
    sys.exit(main())
