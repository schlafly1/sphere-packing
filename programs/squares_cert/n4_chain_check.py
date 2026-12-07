# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Independent cover check across passes (does not import the searcher).

Inputs: replay results.jsonl (roots and survivor boxes are reconstructed by
the replay from the recorded splits) and the run directory (.surv.json files
for a cross-check).  Checks:
  1. pass-0 chunk roots: indices 0..N-1 once each, exact tiling of the global
     domain (by exact face-adjacent merging), merged box == fresh domain.
  2. every pass-0 survivor box is exactly tiled by some pass-1 roots and every
     pass-1 root belongs to exactly one such survivor; same for pass 1 -> 2.
  3. pass 2 has no survivors.
  4. all headers: same eta and RT.
  5. replay-derived survivors == recorded .surv.json survivors.
usage: python n4_chain_check.py --results R/results.jsonl --run RUNDIR [--out chain.json]
"""
from __future__ import annotations
import argparse, glob, json, os, sys
import numpy as np


def key(box):
    return tuple(float(x) for row in box for x in row)


def merge_all(boxes):
    cur = list(boxes)
    if len(set(cur)) != len(cur):
        return cur, 'duplicate boxes'
    for b in cur:
        if any(not (b[2 * d] < b[2 * d + 1]) for d in range(9)):
            return cur, 'degenerate box'
    changed = True
    while changed and len(cur) > 1:
        changed = False
        for d in range(9):
            groups = {}
            for b in cur:
                groups.setdefault(b[:2 * d] + b[2 * d + 2:], []).append(b)
            new = []
            for g in groups.values():
                g.sort(key=lambda b: b[2 * d])
                out = [g[0]]
                for b in g[1:]:
                    last = out[-1]
                    if last[2 * d + 1] == b[2 * d]:
                        out[-1] = last[:2 * d + 1] + (b[2 * d + 1],) + last[2 * d + 2:]
                        changed = True
                    else:
                        out.append(b)
                new.extend(out)
            cur = new
    return cur, None


def contained(inner, outer):
    return all(outer[2 * d] <= inner[2 * d] and inner[2 * d + 1] <= outer[2 * d + 1] for d in range(9))


def check_link(parents, roots, label, problems, info):
    """parents: survivor boxes of the previous pass; roots: root boxes of next."""
    P = [key(b) for b in parents]
    R = [key(b) for b in roots]
    if len(set(P)) != len(P):
        problems.append(f'{label}: duplicate survivor boxes')
    assigned = {}
    sizes = []
    for pi, p in enumerate(P):
        sub = [r for r in R if contained(r, p)]
        sizes.append(len(sub))
        merged, err = merge_all(sub) if sub else ([], 'no roots inside')
        if err or len(merged) != 1 or merged[0] != p:
            problems.append(f'{label}: survivor {pi} not exactly tiled by roots ({len(sub)} roots, {err or len(merged)})')
        for r in sub:
            assigned[r] = assigned.get(r, 0) + 1
    orphan = [r for r in R if assigned.get(r, 0) != 1]
    if orphan:
        problems.append(f'{label}: {len(orphan)} roots not in exactly one survivor box')
    info[label] = dict(parents=len(P), roots=len(R), roots_per_parent_min=min(sizes) if sizes else None,
                       roots_per_parent_max=max(sizes) if sizes else None)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--results', required=True)
    ap.add_argument('--run', required=True)
    ap.add_argument('--out')
    ap.add_argument('--domain-json', help='fresh domain as 9x2 JSON (from n4_const)')
    a = ap.parse_args()
    rows = []
    for ln in open(a.results, encoding='utf-8'):
        d = json.loads(ln)
        rows.append(d)
    # last OK record per path wins
    byp = {}
    for d in rows:
        if d.get('ok'):
            byp[d['path']] = d
    problems, info = [], {}
    bad = [d for d in rows if not d.get('ok') and d['path'] not in byp]
    if bad:
        problems.append(f'{len(bad)} files with no OK replay')
    passes = {}
    for d in byp.values():
        passes.setdefault(d['pass_dir'], []).append(d)
    names = sorted(passes)
    info['pass_dirs'] = {k: len(v) for k, v in passes.items()}
    info['pass_nodes'] = {k: sum(x['main_nodes'] for x in v) for k, v in passes.items()}
    info['pass_survivors'] = {k: sum(x['survivors'] for x in v) for k, v in passes.items()}
    etas = set((d['eta'], d['RT'], d['pdepth']) for d in byp.values())
    info['eta_RT_pdepth_set'] = sorted(map(str, etas))
    if len(etas) != 1:
        problems.append(f'headers disagree on eta/RT/pdepth: {etas}')
    p0 = passes.get('pass0_main', [])
    idx = sorted(d['chunk_index'] for d in p0)
    if idx != list(range(len(idx))) or len(idx) != 4096:
        problems.append(f'pass0 chunk indices are not exactly 0..4095 (n={len(idx)})')
    merged, err = merge_all([key(d['root']) for d in p0])
    if err or len(merged) != 1:
        problems.append(f'pass0 roots do not tile a single box ({len(merged)} pieces, {err})')
    else:
        m = merged[0]
        info['pass0_union_box'] = [[m[2 * d], m[2 * d + 1]] for d in range(9)]
        if a.domain_json:
            dom = json.load(open(a.domain_json))
            info['union_equals_fresh_domain'] = (key(dom) == m)
            if key(dom) != m:
                problems.append('pass0 union box != fresh domain')
    # chain
    s0 = [b for d in p0 for b in d['survivor_boxes']]
    p1 = passes.get('pass1_tail1', [])
    p2 = passes.get('pass2_tail2', [])
    check_link(s0, [d['root'] for d in p1], 'pass0->pass1', problems, info)
    s1 = [b for d in p1 for b in d['survivor_boxes']]
    check_link(s1, [d['root'] for d in p2], 'pass1->pass2', problems, info)
    s2 = [b for d in p2 for b in d['survivor_boxes']]
    info['final_open_boxes_pass2'] = len(s2)
    if s2:
        problems.append(f'pass2 has {len(s2)} survivor boxes')
    # cross-check with .surv.json
    for pd_, mine in (('pass0_main', p0), ('pass1_tail1', p1), ('pass2_tail2', p2)):
        rec = set()
        for f in glob.glob(os.path.join(a.run, pd_, '*.surv.json')):
            for b in json.load(open(f)).get('survivors') or []:
                rec.add(key(b))
        der = set(key(b) for d in mine for b in d['survivor_boxes'])
        info[f'survjson_vs_replay_{pd_}'] = dict(survjson=len(rec), replay=len(der), equal=(rec == der))
        if rec != der:
            problems.append(f'{pd_}: .surv.json survivors != replay-derived survivors')
    out = dict(ok=not problems, problems=problems, info=info)
    print(json.dumps(out, indent=1))
    if a.out:
        json.dump(out, open(a.out, 'w'), indent=1)
    return 0 if not problems else 1


if __name__ == '__main__':
    sys.exit(main())
