# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Compact binary certificate format for the four-squares interval search.

File layout (little-endian):

  header:
    magic          8 bytes   b'N4CERT01'
    header_len     u32       number of bytes in the header including magic
    eta_numer      i64
    eta_denom      i64
    RT_bits        u64       exact test circumradius (binary64)
    R0_lo, R0_hi, RT_true_lo, RT_true_hi          4 * u64
    pi_lo, pi_hi, pi2_lo, pi2_hi, twopi_lo, twopi_hi   6 * u64
    two_r_lo, two_r_hi, tammes_lo, tammes_hi      4 * u64
    pdepth         u16
    nvars          u16       = 9
    chunk_index    i32       -1 = whole root domain; >=0 = a pre-split chunk
    nsplit_pre     u16       pre-splits used to form chunks (informational)
    flags          u16       bit 0: zstd-compressed tree (not used in v1)
    root           9 * (lo_bits u64, hi_bits u64)
    reserved       32 bytes  zero
  tree:
    depth-first preorder records (left/low child, then right/high child)
  trailer:
    magic          8 bytes   b'N4END001'
    n_split, n_cap, n_minpair, n_overlap, n_pairref, n_survivor, n_feasible, n_records
                   8 * u64
    sha256         32 bytes  of everything from the start of the file through
                             the last tree byte (not including this trailer)

Record tags (u8):
  0 SPLIT     u8 var,  u64 mid_bits
  1 CAP       u8 pair  (i<<4 | j)
  2 MINPAIR   u8 pair
  3 OVERLAP   u8 pair,  3 * f64  Chebyshev witness point p (proposal, not a bound)
  4 PAIRREF   u8 pair,  u16 nrecords, then nrecords records of a sub-tree
              (SPLIT / CAP / OVERLAP only).  The sub-tree is a preorder
              partition of the parent box in the variables of squares i and j.
              A pairref leaf is accepted if every sub-leaf dies (cap or overlap).
  5 SURVIVOR  no payload   (box reconstructed from the path; not a kill)
  6 FEASIBLE  no payload   (all pairs certified disjoint; not a kill)

A leaf may be accepted on replay if it dies earlier than recorded (for
example a CAP proof on a box that was recorded as OVERLAP or PAIRREF).

Hash sidecar: <path>.sha256 contains the hex digest of the whole file
(including the trailer).  The embedded digest covers only the header+tree,
so the trailer can be checked independently.
"""
from __future__ import annotations
import hashlib
import os
import struct
from dataclasses import dataclass, field
from fractions import Fraction
from typing import BinaryIO, Iterable, Optional

import numpy as np

from n4_iv import bits, from_bits
from n4_const import Spec

MAGIC = b'N4CERT01'
TRAILER_MAGIC = b'N4END001'
HEADER_RESERVED = 32
NVARS = 9

TAG_SPLIT = 0
TAG_CAP = 1
TAG_MINPAIR = 2
TAG_OVERLAP = 3
TAG_PAIRREF = 4
TAG_SURVIVOR = 5
TAG_FEASIBLE = 6

LEAF_TAGS = {TAG_CAP, TAG_MINPAIR, TAG_OVERLAP, TAG_PAIRREF, TAG_SURVIVOR, TAG_FEASIBLE}
KILL_TAGS = {TAG_CAP, TAG_MINPAIR, TAG_OVERLAP, TAG_PAIRREF}

# header after magic + header_len:
# 2*i64 + 4*u64 + 6*u64 + 4*u64 + u16 + u16 + i32 + u16 + u16 + 9*2*u64 + 32
# = 16 + 32 + 48 + 32 + 2+2+4+2+2 + 144 + 32 = 16+32=48, +48=96, +32=128,
#   +12=140, +144=284, +32=316
# plus magic 8 + header_len 4 = 12; total header = 328
_HDR_AFTER = struct.Struct('<' + 'q'*2 + 'Q'*18 + 'HHiHH' + 'Q'*18 + '32s')
# Wait: 2 i64 + (4+6+4)=14 u64, I wrote 18. Let me count named fields:
# RT_bits, R0_lo, R0_hi, RT_true_lo, RT_true_hi  = 5
# pi_lo, pi_hi, pi2_lo, pi2_hi, twopi_lo, twopi_hi = 6   total 11
# two_r_lo, two_r_hi, tammes_lo, tammes_hi = 4            total 15
# that's 1+4+6+4 = 15 u64, not 18. Then 9*2 = 18 u64 for domain.
# 2 i64 + 15 u64 + HHiHH + 18 u64 + 32s

_HDR_BODY = struct.Struct('<' + 'qq' + 'Q'*15 + 'HHiHH' + 'Q'*18 + '32s')
# size of body:
# 16 + 15*8=120, =136; HHIHH=2+2+4+2+2=12, =148; 18*8=144, =292; +32=324
HEADER_LEN = 8 + 4 + _HDR_BODY.size   # 336
_TR = struct.Struct('<' + 'Q'*8 + '32s')
TRAILER_LEN = 8 + _TR.size  # 8+64+32=104


def pack_pair(i: int, j: int) -> int:
    if not (0 <= i < 16 and 0 <= j < 16):
        raise ValueError(f'pair out of range: {i}, {j}')
    return ((int(i) & 15) << 4) | (int(j) & 15)


def unpack_pair(b: int) -> tuple[int, int]:
    return (b >> 4) & 15, b & 15


@dataclass
class Counts:
    n_split: int = 0
    n_cap: int = 0
    n_minpair: int = 0
    n_overlap: int = 0
    n_pairref: int = 0
    n_survivor: int = 0
    n_feasible: int = 0
    n_records: int = 0

    def add_tag(self, tag: int, in_pairref: bool = False) -> None:
        self.n_records += 1
        if tag == TAG_SPLIT:
            self.n_split += 1
        elif tag == TAG_CAP:
            self.n_cap += 1
        elif tag == TAG_MINPAIR:
            self.n_minpair += 1
        elif tag == TAG_OVERLAP:
            self.n_overlap += 1
        elif tag == TAG_PAIRREF:
            self.n_pairref += 1
        elif tag == TAG_SURVIVOR:
            self.n_survivor += 1
        elif tag == TAG_FEASIBLE:
            self.n_feasible += 1

    def as_tuple(self) -> tuple:
        return (self.n_split, self.n_cap, self.n_minpair, self.n_overlap,
                self.n_pairref, self.n_survivor, self.n_feasible, self.n_records)


class CertWriter:
    """Streaming preorder writer.  Call split / leaf methods in depth-first
    preorder (low child, then high child).  close() writes the trailer and
    sidecar hash."""

    def __init__(self, path: str, spec: Spec, root: np.ndarray,
                 chunk_index: int = -1, nsplit_pre: int = 0):
        self.path = path
        self.spec = spec
        self.root = np.asarray(root, dtype=np.float64)
        self.chunk_index = int(chunk_index)
        self.nsplit_pre = int(nsplit_pre)
        self.counts = Counts()
        self._h = hashlib.sha256()
        os.makedirs(os.path.dirname(path) or '.', exist_ok=True)
        self._fp = open(path, 'wb')
        self._write_header()
        self._closed = False

    def _emit(self, data: bytes) -> None:
        self._fp.write(data)
        self._h.update(data)

    def _write_header(self) -> None:
        spec = self.spec
        d = self.root
        body = _HDR_BODY.pack(
            int(spec.eta.numerator), int(spec.eta.denominator),
            bits(spec.RT),
            bits(spec.R0_lo), bits(spec.R0_hi),
            bits(spec.RT_true_lo), bits(spec.RT_true_hi),
            bits(spec.pi_lo), bits(spec.pi_hi),
            bits(spec.pi2_lo), bits(spec.pi2_hi),
            bits(spec.twopi_lo), bits(spec.twopi_hi),
            bits(spec.two_r_lo), bits(spec.two_r_hi),
            bits(spec.tammes_lo), bits(spec.tammes_hi),
            int(spec.pdepth), NVARS, self.chunk_index, self.nsplit_pre, 0,
            *[bits(float(d[i, j])) for i in range(9) for j in range(2)],
            b'\x00' * HEADER_RESERVED,
        )
        self._emit(MAGIC + struct.pack('<I', HEADER_LEN) + body)
        if HEADER_LEN != 8 + 4 + len(body):
            raise RuntimeError('header length mismatch')

    def split(self, var: int, mid: float) -> None:
        self.counts.add_tag(TAG_SPLIT)
        self._emit(struct.pack('<BBd', TAG_SPLIT, int(var), float(mid)))

    def cap(self, i: int, j: int) -> None:
        self.counts.add_tag(TAG_CAP)
        self._emit(struct.pack('<BB', TAG_CAP, pack_pair(i, j)))

    def minpair(self, i: int, j: int) -> None:
        self.counts.add_tag(TAG_MINPAIR)
        self._emit(struct.pack('<BB', TAG_MINPAIR, pack_pair(i, j)))

    def overlap(self, i: int, j: int, p) -> None:
        self.counts.add_tag(TAG_OVERLAP)
        p = np.asarray(p, dtype=np.float64).reshape(3)
        self._emit(struct.pack('<BB3d', TAG_OVERLAP, pack_pair(i, j), p[0], p[1], p[2]))

    def pairref_begin(self, i: int, j: int) -> callable:
        """Return a sub-writer; call it as a CertWriter for the sub-tree, then
        finish() to flush a PAIRREF record with the buffered sub-tree."""
        parent = self

        class _Sub:
            def __init__(self):
                self.buf = bytearray()
                self.nrecords = 0
                self.i, self.j = i, j

            def _emit(self, data: bytes) -> None:
                self.buf.extend(data)
                self.nrecords += 1

            def split(self, var: int, mid: float) -> None:
                self._emit(struct.pack('<BBd', TAG_SPLIT, int(var), float(mid)))

            def cap(self, i2: int, j2: int) -> None:
                self._emit(struct.pack('<BB', TAG_CAP, pack_pair(i2, j2)))

            def overlap(self, i2: int, j2: int, p) -> None:
                p = np.asarray(p, dtype=np.float64).reshape(3)
                self._emit(struct.pack('<BB3d', TAG_OVERLAP, pack_pair(i2, j2),
                                       p[0], p[1], p[2]))

            def finish(self) -> None:
                parent.counts.add_tag(TAG_PAIRREF)
                # nrecords of the sub-tree (not counting the PAIRREF tag itself)
                parent._emit(struct.pack('<BBH', TAG_PAIRREF, pack_pair(self.i, self.j),
                                         self.nrecords))
                parent._emit(bytes(self.buf))
                # Count sub-records in n_records only (already counted as one PAIRREF).
                parent.counts.n_records += self.nrecords

        return _Sub()

    def survivor(self) -> None:
        self.counts.add_tag(TAG_SURVIVOR)
        self._emit(struct.pack('<B', TAG_SURVIVOR))

    def feasible(self) -> None:
        self.counts.add_tag(TAG_FEASIBLE)
        self._emit(struct.pack('<B', TAG_FEASIBLE))

    def close(self) -> str:
        if self._closed:
            return self.digest_hex
        tree_digest = self._h.digest()
        trailer = TRAILER_MAGIC + _TR.pack(*self.counts.as_tuple(), tree_digest)
        self._fp.write(trailer)
        self._fp.flush()
        self._fp.close()
        # sidecar: hash of the whole file (tree hash + trailer; no re-read)
        self._h.update(trailer)
        self.digest_hex = self._h.hexdigest()
        with open(self.path + '.sha256', 'w') as f:
            f.write(self.digest_hex + '  ' + os.path.basename(self.path) + '\n')
        self._closed = True
        return self.digest_hex

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()
        return False


@dataclass
class Header:
    spec_kwargs: dict
    eta: Fraction
    RT: float
    root: np.ndarray
    chunk_index: int
    nsplit_pre: int
    pdepth: int
    flags: int
    header_len: int


@dataclass
class Record:
    tag: int
    var: int = 0
    mid: float = 0.0
    i: int = 0
    j: int = 0
    p: Optional[np.ndarray] = None
    sub: Optional[list] = None   # list[Record] for PAIRREF


def read_header(fp: BinaryIO) -> Header:
    start = fp.read(12)
    if len(start) < 12 or start[:8] != MAGIC:
        raise ValueError(f'bad magic: {start[:8]!r}')
    header_len = struct.unpack_from('<I', start, 8)[0]
    rest = fp.read(header_len - 12)
    if len(rest) != header_len - 12:
        raise ValueError('truncated header')
    if header_len < HEADER_LEN:
        raise ValueError(f'unexpected header_len {header_len}')
    body = rest[:_HDR_BODY.size]
    vals = _HDR_BODY.unpack(body)
    eta_n, eta_d = vals[0], vals[1]
    (RT, R0_lo, R0_hi, RT_true_lo, RT_true_hi,
     pi_lo, pi_hi, pi2_lo, pi2_hi, twopi_lo, twopi_hi,
     two_r_lo, two_r_hi, tammes_lo, tammes_hi) = [from_bits(v) for v in vals[2:17]]
    pdepth, nvars, chunk_index, nsplit_pre, flags = vals[17:22]
    if nvars != NVARS:
        raise ValueError(f'nvars {nvars}')
    coords = [from_bits(v) for v in vals[22:40]]
    root = np.array(coords, dtype=np.float64).reshape(9, 2)
    return Header(
        spec_kwargs=dict(
            eta=Fraction(eta_n, eta_d),
            R0_lo=R0_lo, R0_hi=R0_hi,
            RT_true_lo=RT_true_lo, RT_true_hi=RT_true_hi,
            RT=RT,
            pi_lo=pi_lo, pi_hi=pi_hi,
            pi2_lo=pi2_lo, pi2_hi=pi2_hi,
            twopi_lo=twopi_lo, twopi_hi=twopi_hi,
            two_r_lo=two_r_lo, two_r_hi=two_r_hi,
            tammes_lo=tammes_lo, tammes_hi=tammes_hi,
            domain=root,   # overwritten by caller if needed; this is the cert root
            pdepth=int(pdepth),
        ),
        eta=Fraction(eta_n, eta_d),
        RT=RT,
        root=root,
        chunk_index=int(chunk_index),
        nsplit_pre=int(nsplit_pre),
        pdepth=int(pdepth),
        flags=int(flags),
        header_len=header_len,
    )


def _read_record(fp: BinaryIO) -> Record:
    t = fp.read(1)
    if not t:
        raise EOFError('unexpected end of tree')
    tag = t[0]
    if tag == TAG_SPLIT:
        var, mid = struct.unpack('<Bd', fp.read(1 + 8))
        return Record(tag=tag, var=var, mid=mid)
    if tag in (TAG_CAP, TAG_MINPAIR):
        (pr,) = struct.unpack('<B', fp.read(1))
        i, j = unpack_pair(pr)
        return Record(tag=tag, i=i, j=j)
    if tag == TAG_OVERLAP:
        pr, x, y, z = struct.unpack('<B3d', fp.read(1 + 24))
        i, j = unpack_pair(pr)
        return Record(tag=tag, i=i, j=j, p=np.array([x, y, z], dtype=np.float64))
    if tag == TAG_PAIRREF:
        pr, nrec = struct.unpack('<BH', fp.read(1 + 2))
        i, j = unpack_pair(pr)
        sub = [_read_record(fp) for _ in range(nrec)]
        return Record(tag=tag, i=i, j=j, sub=sub)
    if tag in (TAG_SURVIVOR, TAG_FEASIBLE):
        return Record(tag=tag)
    raise ValueError(f'unknown tag {tag}')


@dataclass
class CertFile:
    path: str
    header: Header
    tree: list  # not always loaded
    counts: Counts
    tree_digest: bytes
    file_digest: str
    ok_embedded_hash: bool


def read_tree_and_trailer(path: str, load_tree: bool = True):
    """Read a certificate.  If load_tree is False, skip the records and only
    verify the trailer hash against the raw header+tree bytes."""
    file_digest = hashlib.sha256()
    with open(path, 'rb') as f:
        data = f.read()
    file_digest.update(data)
    hexd = file_digest.hexdigest()
    if not data.startswith(MAGIC):
        raise ValueError('bad magic')
    # find trailer at the end
    if len(data) < TRAILER_LEN or data[-TRAILER_LEN:-TRAILER_LEN + 8] != TRAILER_MAGIC:
        raise ValueError('missing trailer')
    body, tr = data[:-TRAILER_LEN], data[-TRAILER_LEN:]
    vals = _TR.unpack(tr[8:])
    counts = Counts(*vals[:8])
    tree_digest = vals[8]
    ok = hashlib.sha256(body).digest() == tree_digest
    header = None
    tree = None
    if load_tree:
        import io
        fp = io.BytesIO(body)
        header = read_header(fp)
        tree = []
        # The tree is a sequence of records forming one preorder tree (possibly
        # just the records of one walk).  We read until the buffer is exhausted.
        while fp.tell() < len(body):
            tree.append(_read_record(fp))
    else:
        import io
        header = read_header(io.BytesIO(body))
    # sidecar if present
    side = path + '.sha256'
    if os.path.exists(side):
        text = open(side).read().split()[0]
        if text != hexd:
            raise ValueError(f'sidecar hash mismatch: {text} != {hexd}')
    return CertFile(path=path, header=header, tree=tree, counts=counts,
                    tree_digest=tree_digest, file_digest=hexd,
                    ok_embedded_hash=ok)


def stream_records(path: str):
    """Yield (header, record_iterator).  The iterator is a preorder walk of
    the top-level tree (PAIRREF records include their sub-trees already)."""
    with open(path, 'rb') as f:
        header = read_header(f)
        # We need to stop at the trailer.  Compute tree end from file size.
        f.seek(0, os.SEEK_END)
        end = f.tell() - TRAILER_LEN
        f.seek(header.header_len)

        def recs():
            while f.tell() < end:
                yield _read_record(f)

        # Not quite: _read_record uses fp.read and tell is updated.  Good.
        # But we return the generator after the with-block if we're not careful.
        # Caller should use this as a context.  Simpler: load via BytesIO of body.
    with open(path, 'rb') as f:
        data = f.read()
    body = data[:-TRAILER_LEN]
    import io
    fp = io.BytesIO(body)
    header = read_header(fp)

    def recs2():
        while fp.tell() < len(body):
            yield _read_record(fp)

    return header, recs2()
