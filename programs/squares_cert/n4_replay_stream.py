# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Streaming replay of one N4CERT01 certificate (constant memory).

Same checks as n4_replay.replay_file (it reuses spec_from_header and the leaf
re-verification), but the main tree is walked directly from the file instead
of being loaded into Python objects first, so a 500 MB certificate needs a
few MB of RAM.  Additional checks:
  * sha256 of the whole file equals the .sha256 sidecar,
  * sha256 of header+tree equals the digest in the trailer,
  * record counts seen during the walk equal the trailer counts,
  * survivor boxes are reconstructed from the recorded splits and returned.
"""
from __future__ import annotations
import hashlib
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(20000)

from n4_replay import spec_from_header, _earlier_or_equal_kill, ReplayError
from n4_certfmt import (
    MAGIC, TRAILER_MAGIC, TRAILER_LEN, _TR, Counts, read_header, _read_record,
    TAG_SPLIT, TAG_PAIRREF, TAG_SURVIVOR, TAG_FEASIBLE, KILL_TAGS,
)
from n4_kills import (apply_split, split_is_valid, motions, prove_cap,
                      prove_minpair, prove_overlap)
from n4_certfmt import TAG_CAP, TAG_MINPAIR, TAG_OVERLAP


def _recorded_first(box, rec, spec) -> bool:
    """Verify the recorded kill first; only if that fails fall back to the
    original n4_replay._earlier_or_equal_kill (which also accepts an earlier
    kill).  The acceptance set is identical to the original: a recorded kill
    that verifies is one of the original's accepting cases; anything else
    goes through the original.  This only changes the evaluation order."""
    t = rec.tag
    try:
        if t == TAG_PAIRREF:
            if rec.sub is not None and _replay_sub(box, rec.sub, spec):
                return True
        else:
            _, cm, sm = motions(box, spec)
            if t == TAG_CAP and prove_cap(box, rec.i, rec.j, spec, cm=cm):
                return True
            if t == TAG_MINPAIR and prove_minpair(box, rec.i, rec.j, spec, cm=cm):
                return True
            if t == TAG_OVERLAP and rec.p is not None and \
                    prove_overlap(box, rec.i, rec.j, rec.p, spec, sm=sm):
                return True
    except ReplayError:
        pass
    return _earlier_or_equal_kill(box, rec, spec)


def _replay_sub(box, recs, spec) -> bool:
    """Same as n4_replay._replay_list(..., in_pairref=True) but with the
    recorded-first leaf order.  Raises ReplayError on a malformed sub-tree."""
    it = iter(recs)

    def walk(b) -> bool:
        try:
            rec = next(it)
        except StopIteration:
            raise ReplayError('pairref sub-tree ended before the box was covered')
        if rec.tag == TAG_SPLIT:
            if not split_is_valid(b, rec.var, rec.mid):
                raise ReplayError('pairref split not in box')
            b1, b2 = apply_split(b, rec.var, rec.mid)
            k1 = walk(b1)
            k2 = walk(b2)
            if not (k1 and k2):
                raise ReplayError('pairref child did not die')
            return True
        if rec.tag in (TAG_SURVIVOR, TAG_FEASIBLE, TAG_PAIRREF):
            raise ReplayError('survivor or nested pairref inside pairref')
        if rec.tag in KILL_TAGS:
            # leaves of a pairref sub-tree are cap/overlap records
            return _recorded_first(b, rec, spec)
        raise ReplayError(f'bad tag {rec.tag}')

    ok = walk(box)
    if list(it):
        raise ReplayError('extra records after the pairref sub-tree')
    return ok


def hash_file(path: str):
    size = os.path.getsize(path)
    if size < TRAILER_LEN + 12:
        raise ReplayError('file too small')
    body_end = size - TRAILER_LEN
    hf = hashlib.sha256()
    hb = hashlib.sha256()
    pos = 0
    with open(path, 'rb') as f:
        while True:
            blk = f.read(1 << 24)
            if not blk:
                break
            hf.update(blk)
            if pos < body_end:
                hb.update(blk[:max(0, min(len(blk), body_end - pos))])
            pos += len(blk)
        f.seek(body_end)
        tr = f.read(TRAILER_LEN)
    return size, body_end, hf.hexdigest(), hb.digest(), tr


def replay_file_stream(path: str, progress_path: str | None = None) -> dict:
    t0 = time.time()
    size, body_end, file_hex, body_digest, tr = hash_file(path)
    if tr[:8] != TRAILER_MAGIC:
        raise ReplayError('missing trailer')
    vals = _TR.unpack(tr[8:])
    counts_rec = tuple(vals[:8])
    if body_digest != vals[8]:
        raise ReplayError('embedded header+tree sha256 does not match the trailer')
    side = path + '.sha256'
    if not os.path.exists(side):
        raise ReplayError('missing .sha256 sidecar')
    side_hex = open(side).read().split()[0]
    if side_hex != file_hex:
        raise ReplayError(f'sidecar hash mismatch {side_hex} != {file_hex}')

    seen = dict(split=0, cap=0, minpair=0, overlap=0, pairref=0,
                survivor=0, feasible=0, records=0)
    surv_boxes = []
    last_prog = [time.time()]
    nodes = [0]
    with open(path, 'rb') as fp:
        header = read_header(fp)
        spec, notes = spec_from_header(header)
        root = header.root

        def tick():
            if progress_path and time.time() - last_prog[0] > 30:
                last_prog[0] = time.time()
                try:
                    tmp = progress_path + '.tmp'
                    with open(tmp, 'w') as g:
                        json.dump(dict(pid=os.getpid(), pos=fp.tell(), size=size,
                                       nodes=nodes[0], t=time.time() - t0), g)
                    os.replace(tmp, progress_path)
                except OSError:
                    pass

        def walk(b):
            if fp.tell() >= body_end:
                raise ReplayError('tree ended before the box was covered')
            rec = _read_record(fp)
            seen['records'] += 1
            nodes[0] += 1
            if nodes[0] % 5000 == 0:
                tick()
            if rec.tag == TAG_SPLIT:
                seen['split'] += 1
                if not split_is_valid(b, rec.var, rec.mid):
                    raise ReplayError(f'split mid {rec.mid} not in box[{rec.var}]={b[rec.var]}')
                b1, b2 = apply_split(b, rec.var, rec.mid)
                walk(b1)
                walk(b2)
                return
            if rec.tag in (TAG_SURVIVOR, TAG_FEASIBLE):
                if rec.tag == TAG_SURVIVOR:
                    seen['survivor'] += 1
                else:
                    seen['feasible'] += 1
                surv_boxes.append([[float(x) for x in row] for row in b.tolist()])
                return
            if rec.tag in KILL_TAGS:
                name = {1: 'cap', 2: 'minpair', 3: 'overlap', 4: 'pairref'}[rec.tag]
                seen[name] += 1
                if rec.tag == TAG_PAIRREF:
                    seen['records'] += len(rec.sub)
                if not _recorded_first(b, rec, spec):
                    raise ReplayError(f'leaf {name} pair=({rec.i},{rec.j}) failed to re-verify')
                return
            raise ReplayError(f'bad tag {rec.tag}')

        walk(root)
        if fp.tell() != body_end:
            raise ReplayError('extra bytes/records after the tree was consumed')

    seen_t = (seen['split'], seen['cap'], seen['minpair'], seen['overlap'],
              seen['pairref'], seen['survivor'], seen['feasible'], seen['records'])
    if seen_t != counts_rec:
        raise ReplayError(f'trailer counts {counts_rec} != walked counts {seen_t}')
    leaves = (seen['cap'] + seen['minpair'] + seen['overlap'] + seen['pairref']
              + seen['survivor'] + seen['feasible'])
    main_nodes = seen['split'] + leaves
    el = time.time() - t0
    return dict(
        ok=True, path=path, name=os.path.basename(path),
        pass_dir=os.path.basename(os.path.dirname(path)),
        sha256=file_hex, sidecar_ok=True, trailer_ok=True,
        eta=str(header.eta), RT=header.RT, chunk_index=header.chunk_index,
        nsplit_pre=header.nsplit_pre, pdepth=header.pdepth, notes=notes,
        root=[[float(x) for x in row] for row in root.tolist()],
        counts=seen_t, main_nodes=main_nodes,
        survivors=len(surv_boxes), survivor_boxes=surv_boxes,
        bytes=size, seconds=el,
    )


if __name__ == '__main__':
    r = replay_file_stream(sys.argv[1])
    r.pop('survivor_boxes')
    print(json.dumps(r, indent=1))
