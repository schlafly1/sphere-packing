# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Certifiable interval branch-and-bound for four spherical squares.

This is a new program, written from the logic of programs/squares/n4_bb_iv.py
and programs/squares/n4_bb.py.  Those files are not modified.

Differences from n4_bb_iv.py, all documented in notes/n4cert/arithmetic.md:

* Every float-to-interval conversion that supports a kill is outward (nextafter
  or an interval operation).  Domain endpoints are enclosures of the true
  real domain, with no 1e-12 padding.  The test radius RT is the greatest
  binary64 lower bound of the exact real R0+eta, with R0 = arctan(sqrt(1+sqrt(5)))
  and eta an exact rational (default 1/100).
* lo-RT and hi+RT in the vertex-colatitude range for ivsmax are formed in
  interval arithmetic (the 1-ulp gap of n4_bb_iv.py).
* Midpoints are used only as proposals (frame centers, split points,
  Chebyshev candidates).
* The search tree is recorded in depth-first preorder in the N4CERT01 format
  (n4_certfmt.py), with witnesses on overlap and pairref leaves.
* pair_refine treats cap and overlap as interchangeable kills: a sub-tree
  in which every leaf dies (for either reason) is a pairref kill.  The old
  code required every leaf to return the same string, so a cap/overlap mix
  was left undecided (sound, but weaker).

usage:
  python n4_bb_cert.py eta workers [nsplit]
      eta      decimal or fraction, e.g. 0.01 or 1/100 or 0.05
      workers  process count (1 is recommended on the box)
      nsplit   pre-splits of the root domain (default 0 for a single tree)

env:
  MAXNODES   per-chunk node cap (default 5e6, same as n4_bb_iv.py)
  PDEPTH     pair-refine depth (default 4)
  OUTDIR     directory for certificates (default ./cert_out)
  CHUNK      if set, run only this chunk index (for sharded runs)
  COMPARE_OLD  if 1, also compute the old float RT = fl(R*)+float(eta) and print
               the comparison; the search still uses the enclosed RT.

Do not launch the full eta=0.01 rerun from this program on the box.  Pilot
with a larger eta or a restricted domain first (see pilot/run_pilot.py).
"""
from __future__ import annotations
import itertools
import json
import os
import sys
import time
from multiprocessing import Pool

import numpy as np

# This package lives next to the original programs/squares, which we import
# only if COMPARE_OLD needs the old domain; the search itself is self-contained.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from n4_const import make_spec, parse_eta, old_float_RT, domain_contains_true, Spec
from n4_certfmt import CertWriter
from n4_kills import (
    motions, prove_cap, prove_minpair, find_overlap, prove_overlap,
    pair_split_choice, apply_split, split_is_valid, contact_split_choice,
    float_frame, VARS,
)

MINW = 1e-6


def pair_refine_record(box, i, j, spec: Spec, depth, sub, cm=None, sm=None):
    """Record a pair-local sub-tree.  Returns 'killed' if every leaf dies,
    'free' is not recorded (the parent then keeps the pair as ambiguous),
    or None if some leaf is undecided."""
    if cm is None or sm is None:
        _, cm, sm = motions(box, spec)
    # Cap first (often cheaper), then a Chebyshev witness.
    if prove_cap(box, i, j, spec, cm=cm):
        sub.cap(i, j)
        return 'killed'
    p = find_overlap(box, i, j, spec, sm=sm)
    if p is not None:
        sub.overlap(i, j, p)
        return 'killed'
    if depth <= 0:
        return None
    dd, m = pair_split_choice(box, i, j, spec)
    if not split_is_valid(box, dd, m) or m == box[dd, 0] or m == box[dd, 1]:
        return None
    sub.split(dd, m)
    b1, b2 = apply_split(box, dd, m)
    # Fresh motions on each child.
    v1 = pair_refine_record(b1, i, j, spec, depth - 1, sub)
    if v1 != 'killed':
        return None
    v2 = pair_refine_record(b2, i, j, spec, depth - 1, sub)
    if v2 != 'killed':
        return None
    return 'killed'


def _float_center_d(box, i, j, cm):
    """Float center-distance at the midpoint, plus the interval motion budgets
    already computed.  Used only as a prefilter; a kill is never taken from
    this value alone."""
    c = np.array([(box[k, 0] + box[k, 1]) * 0.5 for k in range(9)])
    Ci = float_frame(i, c)[:, 2]
    Cj = float_frame(j, c)[:, 2]
    d = float(np.arccos(np.clip(Ci @ Cj, -1.0, 1.0)))
    return d, d + cm[i] + cm[j], d - cm[i] - cm[j]


def dies_and_record(box, spec: Spec, wr) -> str | None:
    """Try to kill the box, writing a leaf record on success.  Returns the
    kind ('cap','minpair','overlap','pairref') or None if the box must be
    split or declared a survivor / feasible."""
    _, cm, sm = motions(box, spec)
    RT = spec.RT
    # Cheapest geometric tests first, same order as n4_bb_iv.dies.  A float
    # prefilter may skip an interval test; it may not accept a kill.
    D = {}
    for i, j in itertools.combinations(range(4), 2):
        d, dhi, dlo = _float_center_d(box, i, j, cm)
        D[i, j] = (dlo, dhi, d)
        if dhi < spec.two_r_lo:
            if prove_cap(box, i, j, spec, cm=cm):
                wr.cap(i, j)
                return 'cap'
        if (i, j) != (0, 1) and dhi < box[0, 0]:
            if prove_minpair(box, i, j, spec, cm=cm):
                wr.minpair(i, j)
                return 'minpair'
    amb = []
    for i, j in itertools.combinations(range(4), 2):
        dlo, dhi, d = D[i, j]
        # If even the float lower bound is already > 2 RT, the pair cannot
        # touch; this is a non-kill decision (the box is kept).
        if dlo > 2.0 * RT:
            continue
        p = find_overlap(box, i, j, spec, sm=sm)
        if p is not None:
            wr.overlap(i, j, p)
            return 'overlap'
        amb.append((i, j))
    # Pair-local refinement of undecided pairs.
    still = []
    for i, j in amb:
        if spec.pdepth <= 0:
            still.append((i, j))
            continue
        sub = wr.pairref_begin(i, j)
        v = pair_refine_record(box, i, j, spec, spec.pdepth, sub)
        if v == 'killed':
            sub.finish()
            return 'pairref'
        # Not a kill: drop the buffered sub-tree (not finished) and keep the pair.
        still.append((i, j))
    return None, still


def work_chunk(args):
    (idx, box, eta_s, pdepth, maxnodes, outdir, nsplit_pre) = args
    spec = make_spec(parse_eta(eta_s) if isinstance(eta_s, str) else eta_s, pdepth=pdepth)
    box = np.asarray(box, dtype=np.float64)
    path = os.path.join(outdir, f'chunk_{idx:05d}.n4c')
    wr = CertWriter(path, spec, box, chunk_index=idx, nsplit_pre=nsplit_pre)
    # Explicit-stack preorder: emit SPLIT, then visit low child, then high child.
    # Each stack entry is ('visit', box) or a marker is unnecessary because we
    # push high then low so low is popped first.
    stack = [('visit', box)]
    nodes = 0
    why = {}
    surv = []
    last_amb = []

    def bump(k):
        why[k] = why.get(k, 0) + 1

    while stack:
        op, b = stack.pop()
        nodes += 1
        result = dies_and_record(b, spec, wr)
        if isinstance(result, tuple):
            kind, amb = result
        else:
            kind, amb = result, None
        if kind is not None:
            bump(kind)
            continue
        # No kill.  If no pair looks like it can touch we would need a free
        # certificate for every pair; we do not currently prove 'free' in
        # interval arithmetic (same as the old code, where 'free' was float
        # and never discarded a box).  So a box with no recorded kill and
        # with remaining width is split, unless it is smaller than MINW or
        # we have hit the node cap, in which case it is a survivor.
        if (b[:, 1] - b[:, 0]).max() < MINW or nodes > maxnodes:
            wr.survivor()
            bump('SURVIVOR')
            surv.append(b.tolist())
            continue
        d, m = contact_split_choice(b, spec, amb)
        if not split_is_valid(b, d, m) or m == b[d, 0] or m == b[d, 1]:
            wr.survivor()
            bump('SURVIVOR_SPLIT')
            surv.append(b.tolist())
            continue
        wr.split(d, m)
        b1, b2 = apply_split(b, d, m)
        stack.append(('visit', b2))
        stack.append(('visit', b1))
        if nodes % 1000 == 0 and amb:
            key = 'cg' + ''.join(f'{i}{j}' for i, j in sorted(amb))
            why[key] = why.get(key, 0) + 1

    digest = wr.close()
    return dict(idx=idx, nodes=nodes, survivors=surv, why=why,
                path=path, sha256=digest,
                n_split=wr.counts.n_split, n_cap=wr.counts.n_cap,
                n_minpair=wr.counts.n_minpair, n_overlap=wr.counts.n_overlap,
                n_pairref=wr.counts.n_pairref, n_survivor=wr.counts.n_survivor,
                bytes=os.path.getsize(path))


def pre_split(root: np.ndarray, spec: Spec, nsplit: int):
    boxes = [np.asarray(root, dtype=np.float64)]
    for _ in range(nsplit):
        out = []
        for b in boxes:
            d, m = contact_split_choice(b, spec, amb=None)
            b1, b2 = apply_split(b, d, m)
            out += [b1, b2]
        boxes = out
    return boxes


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    if not argv:
        print(__doc__)
        return 2
    eta_s = argv[0]
    workers = int(argv[1]) if len(argv) > 1 else 1
    nsplit = int(argv[2]) if len(argv) > 2 else 0
    maxnodes = int(float(os.environ.get('MAXNODES', 5e6)))
    pdepth = int(os.environ.get('PDEPTH', 4))
    outdir = os.environ.get('OUTDIR', 'cert_out')
    os.makedirs(outdir, exist_ok=True)

    spec = make_spec(parse_eta(eta_s), pdepth=pdepth)
    fails = domain_contains_true(spec)
    empty = [f for f in fails if f.startswith('EMPTY_DOMAIN')]
    if empty and len(empty) == len(fails):
        print('EMPTY DOMAIN at this RT: inscribed cap diameter 2r exceeds the '
              'Tammes N=4 bound, so there is no packing of circumradius RT. '
              f'{empty[0]}')
        print('No branch-and-bound is required (and no certificate tree).')
        summary = dict(eta=str(spec.eta), RT=spec.RT, empty_domain=True,
                       conclusion='R_opt < RT by inscribed cap + Tammes N=4')
        outp = os.path.join(outdir, 'summary.json')
        json.dump(summary, open(outp, 'w'), indent=1)
        print(json.dumps(summary, indent=1))
        return 0
    if fails:
        print('DOMAIN FAIL', fails)
        return 1
    boxes = pre_split(spec.domain, spec, nsplit)
    only = os.environ.get('CHUNK')
    if only is not None:
        i = int(only)
        boxes_idx = [(i, boxes[i])]
    else:
        boxes_idx = list(enumerate(boxes))

    print(f'eta={spec.eta} RT={spec.RT!r} (= bin64 lower bound of R0+eta) '
          f'R0 in [{spec.R0_lo}, {spec.R0_hi}]  '
          f'chunks={len(boxes)} todo={len(boxes_idx)} workers={workers} '
          f'pdepth={pdepth} maxnodes={maxnodes}', flush=True)
    if os.environ.get('COMPARE_OLD') == '1':
        old = old_float_RT(float(spec.eta))
        print(f'COMPARE_OLD: fl(R*)+fl(eta)={old!r}  RT-old={spec.RT-old!r}  '
              f'old in [RT_true_lo, RT_true_hi]? {spec.RT_true_lo <= old <= spec.RT_true_hi}',
              flush=True)

    t0 = time.time()
    todo = [(i, b, str(spec.eta), pdepth, maxnodes, outdir, nsplit) for i, b in boxes_idx]
    results = []
    if workers <= 1:
        for a in todo:
            r = work_chunk(a)
            results.append(r)
            el = time.time() - t0
            print(f'chunk {r["idx"]} nodes={r["nodes"]} surv={len(r["survivors"])} '
                  f'why={r["why"]} bytes={r["bytes"]} sha256={r["sha256"][:16]}… el={el:.1f}s',
                  flush=True)
    else:
        with Pool(workers) as pool:
            for n, r in enumerate(pool.imap_unordered(work_chunk, todo)):
                results.append(r)
                el = time.time() - t0
                print(f'{n+1}/{len(todo)} chunk {r["idx"]} nodes={r["nodes"]} '
                      f'surv={len(r["survivors"])} why={r["why"]} el={el:.1f}s',
                      flush=True)

    results.sort(key=lambda r: r['idx'])
    tot_nodes = sum(r['nodes'] for r in results)
    tot_surv = sum(len(r['survivors']) for r in results)
    tot_bytes = sum(r['bytes'] for r in results)
    why = {}
    for r in results:
        for k, v in r['why'].items():
            why[k] = why.get(k, 0) + v
    el = time.time() - t0
    summary = dict(
        eta=str(spec.eta),
        RT=spec.RT,
        R0_lo=spec.R0_lo, R0_hi=spec.R0_hi,
        RT_true_lo=spec.RT_true_lo, RT_true_hi=spec.RT_true_hi,
        chunks=len(boxes), nsplit=nsplit, nodes=tot_nodes,
        survivors=tot_surv, why=why, bytes=tot_bytes,
        seconds=el, nodes_per_sec=(tot_nodes / el if el else None),
        bytes_per_node=(tot_bytes / tot_nodes if tot_nodes else None),
        files=[{k: r[k] for k in ('idx', 'path', 'sha256', 'nodes', 'bytes',
                                  'n_split', 'n_cap', 'n_minpair', 'n_overlap',
                                  'n_pairref', 'n_survivor')}
               for r in results],
        conclusion=('R_opt < RT (certificate recorded; run n4_replay.py)'
                    if tot_surv == 0 else 'survivors present'),
    )
    outp = os.path.join(outdir, 'summary.json')
    json.dump(summary, open(outp, 'w'), indent=1)
    print(json.dumps({k: summary[k] for k in summary if k != 'files'}, indent=1), flush=True)
    return 0 if tot_surv == 0 else 0  # survivors in a pilot are not a crash


if __name__ == '__main__':
    sys.exit(main())
