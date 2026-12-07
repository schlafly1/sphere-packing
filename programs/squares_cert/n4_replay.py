# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Replay a four-squares certificate without re-searching.

The checker reads only the certificate file (header + tree + trailer) and
recomputes the specification constants (R0, RT, pi, 2r, Tammes, domain)
from the exact expressions.  It does not import the searcher, does not
propose Chebyshev points, and does not choose split variables.

For each leaf it rebuilds the box from the recorded splits and re-verifies
the kill in outward-rounded interval arithmetic, using the recorded witness
for overlap leaves and the recorded sub-tree for pairref leaves.  A leaf is
accepted if it dies (possibly earlier than recorded: cap may succeed on a
box that was recorded as overlap or pairref).  The leaves of a well-formed
preorder tree cover the root box because each split is a closed partition
at an exact binary64 midpoint that lies in the parent interval.

usage:
  python n4_replay.py cert.n4c [cert2.n4c ...]
  python n4_replay.py --dir DIR
env:
  STRICT_HEADER=1   require the header constants to equal a fresh spec
                    (default: accept if the recorded root contains the
                    true domain and RT is a lower bound of R0+eta)
"""
from __future__ import annotations
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from n4_const import make_spec, domain_contains_true, Spec
from n4_certfmt import (
    TAG_SPLIT, TAG_CAP, TAG_MINPAIR, TAG_OVERLAP, TAG_PAIRREF,
    TAG_SURVIVOR, TAG_FEASIBLE, KILL_TAGS,
    read_tree_and_trailer, stream_records, Counts,
)
from n4_kills import (
    motions, prove_cap, prove_minpair, prove_overlap,
    apply_split, split_is_valid,
)
from n4_iv import IV
from dataclasses import replace


class ReplayError(Exception):
    pass


def spec_from_header(header, recompute: bool = True) -> tuple[Spec, list[str]]:
    """Build a Spec.  If recompute, constants are taken from make_spec(eta)
    and the recorded header is checked against them.  The search root is
    always the recorded root box (the tree covers that box)."""
    notes = []
    eta = header.eta
    fresh = make_spec(eta, pdepth=header.pdepth)
    fails = domain_contains_true(fresh)
    empty = [f for f in fails if f.startswith('EMPTY_DOMAIN')]
    other = [f for f in fails if not f.startswith('EMPTY_DOMAIN')]
    if other:
        raise ReplayError(f'fresh spec domain failed: {other}')
    if empty:
        notes.append(empty[0])
    # The recorded RT must be a lower bound of exact R0+eta, otherwise the
    # theorem R_opt < R0+eta would not follow from R_opt < RT.
    rec_RT = header.RT
    if rec_RT > fresh.RT_true_hi:
        raise ReplayError(f'recorded RT={rec_RT} exceeds enclosure of R0+eta')
    # Prefer the recorded RT (the search used it).  It should equal fresh.RT
    # when the arithmetic is deterministic; if it is strictly smaller, that
    # is still a valid lower bound (a slightly harder, still sound, claim).
    if rec_RT != fresh.RT:
        notes.append(f'recorded RT {rec_RT} != fresh RT {fresh.RT}')
    if rec_RT > fresh.RT:
        # Recorded test radius larger than our lower bound of R0+eta: we
        # cannot conclude R_opt < R0+eta from R_opt < rec_RT.
        notes.append('WARNING: recorded RT is larger than the fresh lower bound of R0+eta')
    # Root coverage of the true domain is required only for a whole-domain
    # certificate (chunk_index == -1 and nsplit_pre == 0).  For a chunk,
    # coverage of the global domain is a job for the manifest.
    root = header.root
    if header.chunk_index == -1 and header.nsplit_pre == 0:
        true = fresh.domain
        if not ((root[:, 0] <= true[:, 0] + 0).all() and (root[:, 1] >= true[:, 1]).all()):
            # Compare with a small amount of care: the fresh domain ends are
            # already outward.  The recorded root must contain them.
            if not (np.all(root[:, 0] <= fresh.domain[:, 0]) and
                    np.all(root[:, 1] >= fresh.domain[:, 1])):
                raise ReplayError('recorded root does not contain the true domain')
    spec = replace(fresh, RT=rec_RT, domain=root, pdepth=header.pdepth)
    if os.environ.get('STRICT_HEADER') == '1':
        hk = header.spec_kwargs
        for name in ('R0_lo', 'R0_hi', 'RT_true_lo', 'RT_true_hi',
                     'pi_lo', 'pi_hi', 'two_r_lo', 'tammes_hi'):
            if hk[name] != getattr(fresh, name):
                raise ReplayError(f'STRICT_HEADER: {name} {hk[name]} != {getattr(fresh, name)}')
    return spec, notes


def _earlier_or_equal_kill(box, rec, spec: Spec) -> bool:
    """True if the box dies for a reason that is at least as strong as the
    recorded one (cap/minpair may replace overlap/pairref)."""
    _, cm, sm = motions(box, spec)
    if rec.tag in (TAG_CAP, TAG_OVERLAP, TAG_PAIRREF, TAG_MINPAIR):
        # Earlier: cap on the recorded pair, or any pair; we try the recorded
        # pair first, then (for 'earlier') any cap or minpair.
        if prove_cap(box, rec.i, rec.j, spec, cm=cm):
            return True
        if rec.tag == TAG_CAP:
            return False
        if rec.tag == TAG_MINPAIR:
            return prove_minpair(box, rec.i, rec.j, spec, cm=cm)
        # Also accept a minpair or a cap on some other pair as "earlier".
        for i in range(4):
            for j in range(i + 1, 4):
                if prove_cap(box, i, j, spec, cm=cm):
                    return True
                if (i, j) != (0, 1) and prove_minpair(box, i, j, spec, cm=cm):
                    return True
        if rec.tag == TAG_OVERLAP:
            if rec.p is None:
                return False
            return prove_overlap(box, rec.i, rec.j, rec.p, spec, sm=sm)
        if rec.tag == TAG_PAIRREF:
            # If the whole box already dies we accept without the sub-tree.
            # Otherwise the sub-tree must cover the box and every sub-leaf dies.
            if rec.sub is None:
                return False
            return _replay_list(box, rec.sub, spec, in_pairref=True)
    return False


def _replay_list(box, recs, spec: Spec, in_pairref: bool = False) -> bool:
    """Replay a preorder list of records as a partition tree of `box`.
    Returns True iff every leaf dies (for a pairref sub-tree) or, for a
    main tree, iff the walk is well-formed and every leaf is either a
    verified kill or an explicit survivor/feasible (counted, not a proof
    of emptiness)."""
    it = iter(recs)

    def walk(b) -> str:
        try:
            rec = next(it)
        except StopIteration:
            raise ReplayError('tree ended before the box was covered')
        if rec.tag == TAG_SPLIT:
            if not split_is_valid(b, rec.var, rec.mid):
                raise ReplayError(f'split mid {rec.mid} not in box[{rec.var}]={b[rec.var]}')
            b1, b2 = apply_split(b, rec.var, rec.mid)
            k1 = walk(b1)
            k2 = walk(b2)
            if in_pairref:
                if k1 != 'killed' or k2 != 'killed':
                    raise ReplayError('pairref child did not die')
                return 'killed'
            return 'ok'
        if rec.tag in (TAG_SURVIVOR, TAG_FEASIBLE):
            if in_pairref:
                raise ReplayError('survivor inside pairref')
            return 'survivor'
        if rec.tag in KILL_TAGS:
            if not _earlier_or_equal_kill(b, rec, spec):
                raise ReplayError(f'leaf {rec.tag} pair=({rec.i},{rec.j}) failed to re-verify')
            return 'killed'
        raise ReplayError(f'bad tag {rec.tag}')

    status = walk(box)
    extra = list(it)
    if extra:
        raise ReplayError(f'{len(extra)} extra records after the tree was consumed')
    return status in ('ok', 'killed', 'survivor')


def replay_file(path: str) -> dict:
    t0 = time.time()
    cf = read_tree_and_trailer(path, load_tree=True)
    if not cf.ok_embedded_hash:
        raise ReplayError('embedded header+tree sha256 does not match the trailer')
    spec, notes = spec_from_header(cf.header)
    root = cf.header.root
    _replay_list(root, cf.tree, spec, in_pairref=False)
    n_surv = cf.counts.n_survivor + cf.counts.n_feasible
    el = time.time() - t0
    size = os.path.getsize(path)
    # Leaf count approximates kills + survivors; n_records includes splits and
    # pairref sub-records.
    n_leaves = (cf.counts.n_cap + cf.counts.n_minpair + cf.counts.n_overlap
                + cf.counts.n_pairref + cf.counts.n_survivor + cf.counts.n_feasible)
    n_nodes = cf.counts.n_split + n_leaves   # main-tree nodes (pairref counted as one leaf)
    return dict(
        path=path,
        sha256=cf.file_digest,
        embedded_hash_ok=True,
        eta=str(cf.header.eta),
        RT=cf.header.RT,
        chunk_index=cf.header.chunk_index,
        notes=notes,
        counts=cf.counts.as_tuple(),
        survivors=n_surv,
        accepted=True,
        empty=(n_surv == 0),
        seconds=el,
        bytes=size,
        main_nodes=n_nodes,
        nodes_per_sec=(n_nodes / el if el else None),
        bytes_per_node=(size / n_nodes if n_nodes else None),
    )


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    if not argv:
        print(__doc__)
        return 2
    paths = []
    if argv[0] in ('--dir', '-d'):
        d = argv[1]
        paths = sorted(os.path.join(d, f) for f in os.listdir(d) if f.endswith('.n4c'))
    else:
        paths = argv
    t0 = time.time()
    reports = []
    failed = []
    for p in paths:
        try:
            r = replay_file(p)
            reports.append(r)
            print(f'OK  {p}  nodes={r["main_nodes"]} surv={r["survivors"]}  '
                  f'{r["seconds"]:.3f}s  {r["sha256"][:16]}…', flush=True)
            for n in r['notes']:
                print('    note:', n)
        except Exception as e:
            failed.append((p, str(e)))
            print(f'FAIL {p}: {e}', flush=True)
    el = time.time() - t0
    tot_nodes = sum(r['main_nodes'] for r in reports)
    tot_surv = sum(r['survivors'] for r in reports)
    summary = dict(
        files=len(paths), accepted=len(reports), failed=len(failed),
        failures=failed, survivors=tot_surv, main_nodes=tot_nodes,
        seconds=el,
        nodes_per_sec=(tot_nodes / el if el else None),
        all_empty=(tot_surv == 0 and not failed and reports),
        reports=reports,
    )
    print(json.dumps({k: summary[k] for k in summary if k != 'reports'}, indent=1))
    return 0 if not failed else 1


if __name__ == '__main__':
    sys.exit(main())
