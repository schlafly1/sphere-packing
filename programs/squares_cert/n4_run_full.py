# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Restartable certified four-squares search (cyber1 / any machine).

Processes the 2**nsplit pre-split of the gauge-fixed domain, writes one
certificate file per box, and automatically continues survivor passes
(presplit x3) until there are no survivors or a pass limit is reached.

Resume: run the same command.  Chunks whose certificate has a valid
SHA-256 trailer (and a sidecar) are skipped.  An in-flight box that was
killed mid-write leaves an incomplete file, which is retried.  At most
one box per worker is lost on a crash.

usage:
  python -u n4_run_full.py --outdir OUT --workers 24 --eta 0.01 --nsplit 12

env / flags:
  --maxnodes-main  (default 5000000)
  --maxnodes-tail  (default 1000000)
  --maxnodes-tail2 (default 3000000)
  --pdepth         (default 4)
  --passes         (default 3, including the main pass)
"""
from __future__ import annotations
import argparse
import json
import os
import sys
import time
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from n4_priority import set_below_normal
from n4_const import make_spec, parse_eta, domain_contains_true
from n4_bb_cert import work_chunk, pre_split
from n4_certfmt import read_tree_and_trailer
from n4_kills import apply_split, contact_split_choice


def _atomic_write_json(path: str, obj) -> None:
    tmp = path + '.tmp'
    with open(tmp, 'w', encoding='utf-8') as f:
        json.dump(obj, f, indent=1)
    os.replace(tmp, path)


def cert_is_valid(path: str) -> bool:
    if not os.path.exists(path) or not os.path.exists(path + '.sha256'):
        return False
    try:
        cf = read_tree_and_trailer(path, load_tree=False)
        return bool(cf.ok_embedded_hash)
    except Exception:
        return False


def _init_worker():
    set_below_normal()


def _presplit_boxes(boxes, spec, n):
    out = []
    for b in boxes:
        cur = [np.asarray(b, dtype=np.float64)]
        for _ in range(n):
            nxt = []
            for x in cur:
                d, m = contact_split_choice(x, spec, amb=None)
                b1, b2 = apply_split(x, d, m)
                nxt += [b1, b2]
            cur = nxt
        out.extend(cur)
    return out


def load_status(path: str, template: dict) -> dict:
    if os.path.exists(path):
        try:
            st = json.load(open(path, encoding='utf-8'))
            st.setdefault('done', {})
            st.setdefault('failed', [])
            return st
        except Exception:
            pass
    return template


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--outdir', required=True)
    ap.add_argument('--workers', type=int, default=24)
    ap.add_argument('--eta', default='0.01')
    ap.add_argument('--nsplit', type=int, default=12)
    ap.add_argument('--pdepth', type=int, default=4)
    ap.add_argument('--maxnodes-main', type=int, default=5_000_000)
    ap.add_argument('--maxnodes-tail', type=int, default=1_000_000)
    ap.add_argument('--maxnodes-tail2', type=int, default=3_000_000)
    ap.add_argument('--passes', type=int, default=3)
    ap.add_argument('--presplit-tail', type=int, default=3)
    args = ap.parse_args()

    try:
        sys.stdout.reconfigure(line_buffering=True)
        sys.stderr.reconfigure(line_buffering=True)
    except Exception:
        pass

    pri = set_below_normal()
    outdir = os.path.abspath(args.outdir)
    os.makedirs(outdir, exist_ok=True)
    status_path = os.path.join(outdir, 'status.json')
    spec = make_spec(parse_eta(args.eta), pdepth=args.pdepth)
    fails = domain_contains_true(spec)
    empty = [f for f in fails if f.startswith('EMPTY_DOMAIN')]
    if empty and len(empty) == len(fails):
        print('EMPTY DOMAIN at this RT; no search required:', empty[0])
        _atomic_write_json(status_path, dict(phase='done', empty_domain=True,
                                             conclusion='R_opt < RT by cap + Tammes'))
        return 0
    if fails:
        print('DOMAIN FAIL', fails)
        return 1

    maxnodes_by_pass = [args.maxnodes_main, args.maxnodes_tail, args.maxnodes_tail2]
    while len(maxnodes_by_pass) < args.passes:
        maxnodes_by_pass.append(maxnodes_by_pass[-1])

    template = dict(
        eta=str(spec.eta), RT=spec.RT, nsplit=args.nsplit, workers=args.workers,
        pdepth=args.pdepth, priority=pri, started=time.strftime('%Y-%m-%dT%H:%M:%S'),
        phase='main', pass_index=0, done={}, failed=[],
        nodes=0, survivors_open=0, chunks_total=0, chunks_todo=0,
        nodes_per_sec=None, eta_seconds=None, updated=None,
        conclusion=None,
    )
    st = load_status(status_path, template)
    st['workers'] = args.workers
    st['RT'] = spec.RT
    t_run = time.time()
    # Keep a monotonic nodes-at-start so resume rates are from this process.
    nodes_at_start = int(st.get('nodes', 0) or 0)

    def update_status(**kw):
        st.update(kw)
        st['updated'] = time.strftime('%Y-%m-%dT%H:%M:%S')
        elapsed = max(time.time() - t_run, 1e-6)
        new_nodes = int(st.get('nodes', 0)) - nodes_at_start
        if new_nodes > 0:
            st['nodes_per_sec'] = new_nodes / elapsed
        todo = int(st.get('chunks_todo', 0) or 0)
        # ETA is based on remaining boxes at the current box-completion rate,
        # reported in the caller after each completion as well.
        _atomic_write_json(status_path, st)

    def run_pass(pass_index: int, boxes, maxnodes: int, tag: str):
        certdir = os.path.join(outdir, f'pass{pass_index}_{tag}')
        os.makedirs(certdir, exist_ok=True)
        # Stable ids 0..n-1 within the pass
        jobs = []
        already = 0
        pass_done_key = f'pass{pass_index}'
        st.setdefault('done', {})
        st['done'].setdefault(pass_done_key, [])
        done_set = set(st['done'][pass_done_key])
        for i, b in enumerate(boxes):
            path = os.path.join(certdir, f'chunk_{i:05d}.n4c')
            surv_path = os.path.join(certdir, f'chunk_{i:05d}.surv.json')
            if cert_is_valid(path):
                already += 1
                if i not in done_set:
                    st['done'][pass_done_key].append(i)
                continue
            # stale incomplete file: delete and retry
            for stale in (path, path + '.sha256'):
                if os.path.exists(stale):
                    try:
                        os.remove(stale)
                    except OSError:
                        pass
            jobs.append((i, np.asarray(b, dtype=np.float64), str(spec.eta),
                         args.pdepth, maxnodes, certdir, args.nsplit if pass_index == 0 else 0))
        st['phase'] = tag
        st['pass_index'] = pass_index
        st['chunks_total'] = len(boxes)
        st['chunks_todo'] = len(jobs)
        st['chunks_already'] = already
        update_status()
        print(f'PASS {pass_index} ({tag}): {len(boxes)} boxes, {already} already done, '
              f'{len(jobs)} todo, maxnodes={maxnodes}, workers={args.workers}', flush=True)
        if not jobs:
            return _collect_survivors(certdir, len(boxes))

        t0 = last = time.time()
        n_done_this = 0
        with Pool(processes=args.workers, initializer=_init_worker) as pool:
            for r in pool.imap_unordered(work_chunk, jobs):
                n_done_this += 1
                i = r['idx']
                st['done'][pass_done_key].append(i)
                st['nodes'] = int(st.get('nodes', 0)) + int(r['nodes'])
                # persist survivors
                surv_path = os.path.join(certdir, f'chunk_{i:05d}.surv.json')
                _atomic_write_json(surv_path, dict(idx=i, survivors=r['survivors'],
                                                   why=r['why'], nodes=r['nodes'],
                                                   sha256=r['sha256'], path=r['path'],
                                                   bytes=r['bytes']))
                if r.get('survivors'):
                    st['survivors_open'] = int(st.get('survivors_open', 0)) + len(r['survivors'])
                elapsed = time.time() - t0
                rate = (int(st['nodes']) - nodes_at_start) / max(elapsed + (time.time() - t_run - elapsed), 1e-6)
                # rate this process:
                proc_rate = (int(st['nodes']) - nodes_at_start) / max(time.time() - t_run, 1e-6)
                remain = len(jobs) - n_done_this
                box_rate = n_done_this / max(time.time() - t0, 1e-6)
                eta_s = remain / box_rate if box_rate > 0 else None
                st['chunks_todo'] = remain
                st['nodes_per_sec'] = proc_rate
                st['eta_seconds'] = eta_s
                st['last_chunk'] = dict(idx=i, nodes=r['nodes'], surv=len(r['survivors']),
                                        why=r['why'], sha256=r['sha256'][:16], bytes=r['bytes'])
                if time.time() - last > 15 or n_done_this == len(jobs) or n_done_this <= 3:
                    update_status()
                    last = time.time()
                    eta_h = (eta_s / 3600) if eta_s is not None else None
                    print(f'  {n_done_this}/{len(jobs)} chunk={i} nodes+={r["nodes"]} '
                          f'surv={len(r["survivors"])} tot_nodes={st["nodes"]} '
                          f'rate={proc_rate:.2f}/s eta={eta_h:.2f}h' if eta_h is not None else
                          f'  {n_done_this}/{len(jobs)} chunk={i} nodes+={r["nodes"]} '
                          f'surv={len(r["survivors"])} tot_nodes={st["nodes"]} '
                          f'rate={proc_rate:.2f}/s', flush=True)
        update_status()
        return _collect_survivors(certdir, len(boxes))

    def _collect_survivors(certdir, nboxes):
        surv = []
        for i in range(nboxes):
            sp = os.path.join(certdir, f'chunk_{i:05d}.surv.json')
            if os.path.exists(sp):
                d = json.load(open(sp, encoding='utf-8'))
                surv.extend(d.get('survivors') or [])
        return surv

    # Pass 0: pre-split domain
    boxes = pre_split(spec.domain, spec, args.nsplit)
    survivors = run_pass(0, boxes, maxnodes_by_pass[0], 'main')
    print(f'PASS 0 done, survivors={len(survivors)}', flush=True)

    pass_index = 1
    while survivors and pass_index < args.passes:
        split_boxes = _presplit_boxes(survivors, spec, args.presplit_tail)
        print(f'PASS {pass_index}: {len(survivors)} survivors x 2^{args.presplit_tail} '
              f'= {len(split_boxes)} boxes', flush=True)
        mn = maxnodes_by_pass[min(pass_index, len(maxnodes_by_pass) - 1)]
        survivors = run_pass(pass_index, split_boxes, mn, f'tail{pass_index}')
        print(f'PASS {pass_index} done, survivors={len(survivors)}', flush=True)
        pass_index += 1

    if not survivors:
        st['conclusion'] = 'R_opt < RT (certificates recorded; run n4_replay / monitor)'
        st['phase'] = 'done'
        st['survivors_open'] = 0
    else:
        st['conclusion'] = f'survivors remain after {pass_index} passes: {len(survivors)}'
        st['phase'] = 'survivors'
        st['survivors_open'] = len(survivors)
        _atomic_write_json(os.path.join(outdir, 'remaining_survivors.json'),
                           dict(n=len(survivors), survivors=survivors))
    st['eta_seconds'] = 0
    update_status()
    print('CONCLUSION', st['conclusion'], 'nodes', st['nodes'], flush=True)
    return 0 if not survivors else 0


if __name__ == '__main__':
    sys.exit(main())
