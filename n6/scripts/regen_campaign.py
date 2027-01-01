#!/usr/bin/env python3
"""regen_campaign.py WORK [-j N] [--stage problem|tables|bulk|cap|near|fine|all] [--sample K] [--seed S] [--shards A:B]

Regenerates, byte for byte, every file that n6/realfp/gen_ndfull.py reads (the list with sha256 and size is
../checksums/campaign_inputs.sha256) plus the table inputs of gen_tabcert.py / gen_finecert.py, from a clone of this
repository and realfp at the pinned commit. Normally run through regenerate_campaign.sh. Output:
  WORK/bulk/    campaign data (pass0/, shards/, caproots/, nearroots/, MANIFESTS.txt)   -> gen_ndfull.py --bulk WORK/bulk
  WORK/tables/  tab_d2.table, tab_fine_v2.refine, tabjobs/, finejobs/                  -> gen_tabcert.py, gen_finecert.py
  WORK/realfp/  realfp at 10a6f77 (C kernels for the producers); the producers use realfp 10a6f77 deliberately
                to reproduce the recorded campaign data, while lean-n6 pins 1b64833
  WORK/clib/    n6prod, n6prod_near, n6prod_fine;  WORK/work/  scratch (producer outputs, roots, dense tables)
Stages, in order (all = every stage): problem, tables, bulk (pass 0, then the 187 shards), cap (5 cap-root reruns),
near (5 near roots, 2.5 degree collar), fine (12 fine-table chains). --sample K reruns K random jobs per stage (one cap root) instead of
everything and checks each output against the manifests (it still runs pass 0 and the cheap near and fine tops).
Everything except shard manifest.json files is regenerated; those carry wall-clock times, so the committed copies are used
(gen_ndfull.py checks them only by sha256, and each one's manifest_txt_sha256 is checked against the regenerated manifest.txt)."""
import os, sys, json, hashlib, struct, subprocess, random, time, argparse, lzma, tarfile, shutil, resource, inspect, io
from concurrent.futures import ThreadPoolExecutor
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__)); N6 = os.path.dirname(HERE)
G = os.path.join(N6, 'global'); GB = os.path.join(G, 'bulk'); SRC = os.path.join(G, 'producer-src'); GD = os.path.join(G, 'data')
CK_FILE = os.path.join(N6, 'checksums', 'campaign_inputs.sha256')
REALFP_URL = 'https://github.com/schlafly1/realfp'; REALFP_REV = '10a6f77a27cbd12a6318419138ac1131904808cb'
PROBLEM_SHA = '2e4c4f9990b8227c8857643d6f74a8f294b39cd97e15a7c2a81ea640382c9893'   # n6.problem = realfp grid/n6/n6.problem
W25_SHA = 'cbe2f15a0d0b17b6685ad9a7df608129a0d49957b7e3ee21184aa9cadf9db723'       # 2.5 deg collar problem (near stage)
FINEPROB_SHA = 'e0aeb4029c4b65ce612f4c46f9e45d4bdfc98338f551ed695f397eb4c2c320f7'  # = W25 + 'refine' line
TABLE_BODY = '9c8719bd5b785a80f3e619957505a1457ed91a549377a06f5d84f374f88dadaa'; REFINE_BODY = '42be4b53b893f8972d5a7f0525b7605d9541e3ed7f674f8b435fca7c4a11a491'
ROWS_SHA = '226e6edd9d72aba2e5f2dd0f7cee6180c4c38bd7446bb6ecd687f20398c076a0'
NEAR = [7035, 7042, 7043, 8643, 8651]; SHARD = 250; CAP = 10_000_000
TOP0_LEVEL = 20; NEAR_SUBTOP = 14; FINE_SUBTOP = 12; FINE_N = 4800; FINE_MAXDEPTH = 3000
V2_RERUN_TOPS = (3, 11)   # fine tops whose fine-using job records were rerun under the v2 table (FINE_SPEC section 0)
STAGES = ['problem', 'tables', 'bulk', 'cap', 'near', 'fine']

ap = argparse.ArgumentParser(); ap.add_argument('work'); ap.add_argument('-j', type=int, default=max(1, (os.cpu_count() or 2) - 1))
ap.add_argument('--stage', default='all', choices=STAGES + ['all']); ap.add_argument('--sample', type=int, default=0); ap.add_argument('--seed', type=int, default=1)
ap.add_argument('--shards', default=None, help='A:B = only bulk shards A..B-1 (to split the bulk stage across machines)')
A = ap.parse_args()
W = os.path.abspath(A.work); WR = W + '/realfp'; WC = W + '/clib'; WT = W + '/tables'; WB = W + '/bulk'; WX = W + '/work'
for d in (W, WT, WB, WX): os.makedirs(d, exist_ok=True)
RNG = random.Random(A.seed); T0 = time.time()

def log(*a): print(time.strftime('%H:%M:%S'), *a, flush=True)
def sha(b): return hashlib.sha256(b).hexdigest()
def fsha(p): return sha(open(p, 'rb').read())
def fnv64(b):
    h = 0xcbf29ce484222325
    for x in b: h = ((h ^ x) * 0x100000001b3) & 0xFFFFFFFFFFFFFFFF
    return '%016x' % h
def f2b(x): return struct.pack('>d', float(x)).hex()
def body_sha(lines):
    b = ('\n'.join(lines) + '\n').encode(); return b + f'# sha256 {sha(b)}\n'.encode()
def run(cmd, **kw): return subprocess.run(['nice', '-n', '19'] + [str(c) for c in cmd], check=True, capture_output=True, text=True, **kw).stdout
def pmap(f, xs):
    with ThreadPoolExecutor(max_workers=A.j) as ex: return list(ex.map(f, xs))
def tree_line(path):
    line = open(path).read().strip(); w = line.split(); fd = dict(zip(w[0:-2:2], w[1:-2:2])); hx = w[-1] if w[-2] == 'hex' else ''
    return fd, hx
def read_top(pre):
    top = open(pre + '.top').read().strip(); recs = []
    for line in open(pre + '.rec'):
        w = line.split(); recs.append(('job', int(w[1]), w[2]) if w[0] == 'job' else ('open', int(w[1]), None))
    SR = np.fromfile(pre + '.open.f64', '<f8').reshape(-1, 30); SD = np.fromfile(pre + '.open.depth', '<i4')
    return top, recs, SR, SD
CK = {}
for ln in open(CK_FILE):
    h, p, z = ln.split(); CK[p] = h
BAD = []
def check(rel, data):
    """compare regenerated bytes with campaign_inputs.sha256 and write them under WORK/bulk"""
    p = os.path.join(WB, rel); os.makedirs(os.path.dirname(p), exist_ok=True); open(p, 'wb').write(data)
    ok = CK.get(rel) == sha(data)
    if not ok: BAD.append(rel); log('MISMATCH', rel)
    return ok
STATS = {}
def stage_time(name, t, c0):
    ru = resource.getrusage(resource.RUSAGE_CHILDREN); cpu = ru.ru_utime + ru.ru_stime - c0
    STATS[name] = dict(wall_s=round(time.time() - t, 1), child_cpu_s=round(cpu, 1)); log(name, 'done', STATS[name])
def cpu_now(): ru = resource.getrusage(resource.RUSAGE_CHILDREN); return ru.ru_utime + ru.ru_stime

# ---------------------------------------------------------------- setup: realfp + producers
def setup():
    if not os.path.isdir(WR + '/.git'):
        log('cloning realfp'); subprocess.run(['git', 'clone', '-q', '--filter=blob:none', REALFP_URL, WR], check=True)
    if subprocess.run(['git', '-C', WR, 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip() != REALFP_REV:
        subprocess.run(['git', '-C', WR, 'fetch', '-q', 'origin'], check=False); subprocess.run(['git', '-C', WR, 'checkout', '-q', REALFP_REV], check=True)
    assert subprocess.run(['git', '-C', WR, 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip() == REALFP_REV
    stamp = WC + '/BUILT'
    if os.path.exists(stamp) and all(os.path.exists(WC + '/' + p) for p in ('n6prod', 'n6prod_near', 'n6prod_fine')): return
    os.makedirs(WC, exist_ok=True); log('building producers')
    F = ['-fPIC', '-O2', '-ffp-contract=off', '-frounding-math', '-fno-math-errno']; c = WR + '/c'
    def cc(*a): subprocess.run(['gcc', *a], check=True, cwd=WC)
    cc('-c', *F, '-DIV64_FORCE_RNERR', c + '/interval64.c', '-o', 'interval64.o'); cc('-c', *F, c + '/iv64_transc.c', '-o', 'iv64_transc.o')
    for f in 'exp log sin cos atan atan2 tan asin acos sinh cosh tanh log2'.split(): cc('-c', *F, '-mfma', f'{c}/coremath/{f}.c', '-o', f'cm_{f}.o')
    for f in ('log10', 'pow'): cc('-c', *F, '-mfma', f'-I{c}/coremath/{f}', f'{c}/coremath/{f}/{f}.c', '-o', f'cm_{f}.o')
    objs = sorted(x for x in os.listdir(WC) if x.endswith('.o')); subprocess.run(['ar', 'rcs', 'librfk.a', *objs], check=True, cwd=WC)
    for p in ('n6prod', 'n6prod_near', 'n6prod_fine'):   # src/rfx_iv.h is the vendored copy (differs from realfp's only in a comment)
        cc('-O2', '-ffp-contract=off', '-frounding-math', '-fno-math-errno', '-mfma', '-I' + SRC, '-o', p, f'{SRC}/{p}.c', 'librfk.a', '-lquadmath', '-lm')
    open(stamp, 'w').write(REALFP_REV + '\n')

# ---------------------------------------------------------------- problem texts
PROB = G + '/n6.problem'; PROBF = G + '/n6_w25_fine.problem'; PROBW = WX + '/n6_w25.problem'
def problem():
    assert fsha(PROB) == PROBLEM_SHA, 'n6.problem sha256'
    # realfp's former grid/n6/n6.problem (identical to n6/global/n6.problem, so not copied again) is only compared if present:
    # realfp no longer ships it, and the producers' 10a6f77 clone still has it.
    if os.path.exists(WR + '/grid/n6/n6.problem'):
        assert fsha(WR + '/grid/n6/n6.problem') == PROBLEM_SHA, 'realfp grid/n6/n6.problem differs from n6/global/n6.problem'
    assert fsha(PROBF) == FINEPROB_SHA, 'n6_w25_fine.problem sha256'
    lines = open(PROBF, 'rb').read().split(b'\n'); w25 = b'\n'.join(l for l in lines if not l.startswith(b'refine '))
    assert sha(w25) == W25_SHA, 'derived n6_w25.problem sha256'; open(PROBW, 'wb').write(w25)
    log('problem OK: n6.problem', PROBLEM_SHA[:16], '(= realfp grid/n6/n6.problem), n6_w25.problem', W25_SHA[:16], 'n6_w25_fine.problem', FINEPROB_SHA[:16])

# ---------------------------------------------------------------- tables
TAB = WT + '/tab_d2.table'; REF = WT + '/tab_fine_v2.refine'; TABF = WX + '/tab_d2.table.f64'; FINEV2 = WX + '/tab_fine_v2.f64'; FINEPROTO = WX + '/tab_fine_proto.f64'
def trailer_ok(path, want):
    raw = open(path, 'rb').read(); k = raw.rindex(b'# sha256 '); b = raw[:k]; return sha(b) == want and raw[k:].split()[2].decode() == want
def tables():
    sums = dict(reversed(l.split()) for l in open(GD + '/SHA256SUMS') if l.strip() and not l.startswith('#'))
    for name in ('tab_d2.table', 'tab_fine_v2.refine'):
        data = lzma.decompress(open(f'{GD}/{name}.xz', 'rb').read()); assert sha(data) == sums[name], name; open(f'{WT}/{name}', 'wb').write(data)
    assert trailer_ok(TAB, TABLE_BODY) and trailer_ok(REF, REFINE_BODY)
    for name, lst in (('tabjobs', 'tab_jobs.sha256'), ('finejobs', 'fine_jobs.sha256')):
        with tarfile.open(f'{GD}/{name}.tar.xz') as t:
            for m in t.getmembers():
                assert m.isfile() and m.name.startswith(name + '/') and '..' not in m.name
                os.makedirs(WT + '/' + name, exist_ok=True); open(WT + '/' + m.name, 'wb').write(t.extractfile(m).read())
        want = dict(reversed(l.split()) for l in open(f'{N6}/checksums/{lst}'))
        got = {f: fsha(f'{WT}/{name}/{f}') for f in os.listdir(WT + '/' + name)}
        assert got == want, name + ' sha256 mismatch'
    # dense float64 tables for the producers
    raw = open(TAB, 'rb').read(); rows = [l[2:].strip() for l in raw.split(b'\n') if l.startswith(b'L ')]; n = len(rows)
    C = np.frombuffer(bytes.fromhex(b''.join(rows).decode()), dtype='>f8').reshape(n, n).astype('<f8'); C.tofile(TABF)
    sub = FINE_N // n; Fd = np.repeat(np.repeat(C, sub, axis=0), sub, axis=1)
    for l in open(REF, 'rb').read().split(b'\n'):
        if l.startswith(b'C '):
            _, i, j, h = l.split(); i, j = int(i), int(j); Fd[sub*i:sub*i+sub, sub*j:sub*j+sub] = np.frombuffer(bytes.fromhex(h.decode()), dtype='>f8').reshape(sub, sub)
    Fd.astype('<f8').tofile(FINEV2)
    for l in open(GD + '/fine_proto_overlay.txt'):
        w = l.split()
        if len(w) == 3 and not l.startswith('#'): Fd[int(w[0]), int(w[1])] = struct.unpack('>d', bytes.fromhex(w[2]))[0]
    Fd.astype('<f8').tofile(FINEPROTO)
    log('tables OK: tab_d2.table body', TABLE_BODY[:16], 'tab_fine_v2.refine body', REFINE_BODY[:16], '50 tab job files, 66 fine job files; dense tables', fsha(TABF)[:16], fsha(FINEV2)[:16], fsha(FINEPROTO)[:16])

# ---------------------------------------------------------------- pass 0 and bulk shards
ROOTS = WX + '/roots/cuts.open.f64'; DEPTHS = WX + '/roots/cuts.open.depth'
def pass0():
    if os.path.exists(ROOTS) and all(CK['pass0/' + f] == (fsha(f'{WB}/pass0/{f}') if os.path.exists(f'{WB}/pass0/{f}') else '') for f in ('cuts.chunk', 'cuts.roots')):
        log('pass 0 already done'); return
    d = WX + '/pass0'; os.makedirs(d, exist_ok=True); open(d + '/dummy.f64', 'wb').write(bytes(240)); t = time.time()
    run([WC + '/n6prod', PROB, TABF, d + '/dummy.f64', 0, 1, d + '/top', '--top', TOP0_LEVEL, '--depth', 0])
    run([sys.executable, SRC + '/mkchunk.py', PROB, TAB, 'top', '--sample-jobs', 300, '--out-prefix', 'cuts'], cwd=d)
    for f in ('cuts.chunk', 'cuts.roots'): check('pass0/' + f, open(f'{d}/{f}', 'rb').read())
    os.makedirs(WX + '/roots', exist_ok=True); shutil.copy(d + '/top.open.f64', ROOTS); shutil.copy(d + '/top.open.depth', DEPTHS)
    log('pass 0:', round(time.time() - t), 's')
def roots():
    R = np.fromfile(ROOTS, '<f8'); DEP = np.fromfile(DEPTHS, '<i4'); return R.reshape(len(DEP), 30), DEP
def bulk_chunk(k, rec, R, pfnv):
    L = ['# realfp-grid chunk v5', '# draft 2', '# problem fnv ' + pfnv, f'# campaign pass 1 index {k}', '# rows n6_best.json sha256 ' + ROWS_SHA,
         f'root #{k}', 'box ' + ' '.join(f2b(x) for x in R[k]), 'top 0', rec, 'end 1 0' if rec.startswith('job') else 'end 0 1']
    return body_sha(L)
def bulk():
    pass0(); R, DEP = roots(); N = len(DEP); pfnv = fnv64(open(PROB, 'rb').read()); nsh = (N + SHARD - 1) // SHARD
    if A.sample:
        cand = [k for k in range(N) if k not in NEAR and f'shards/s{k // SHARD:03d}/p1_{k:06d}.chunk' in CK]; pick = sorted(RNG.sample(cand, A.sample)); log('bulk sample roots', pick)
        def one(k):
            o = f'{WX}/sample/r{k}'; os.makedirs(os.path.dirname(o), exist_ok=True); t = time.time()
            run([WC + '/n6prod', PROB, TABF, ROOTS, k, k + 1, o, '--depths', DEPTHS, '--nodecap', CAP])
            fd, hx = tree_line(o + '.trees'); rec = f'job {int(DEP[k])} {hx}' if fd['ok'] == '1' else f'open {int(DEP[k])}'
            ok = check(f'shards/s{k // SHARD:03d}/p1_{k:06d}.chunk', bulk_chunk(k, rec, R, pfnv))
            return dict(k=k, ok=ok, nodes=int(fd['nodes']), secs=round(time.time() - t, 2))
        res = pmap(one, pick); log('bulk sample', res); STATS['bulk_sample'] = res; return
    def shard(s):
        d = f'{WB}/shards/s{s:03d}'; os.makedirs(d, exist_ok=True); k0, k1 = s * SHARD, min(N, (s + 1) * SHARD)
        ref = json.load(open(f'{GB}/shards/s{s:03d}/manifest.json'))
        if os.path.exists(d + '/manifest.txt') and sha(open(d + '/manifest.txt', 'rb').read()) == ref['manifest_txt_sha256']: return s, True
        cuts = sorted(k for k in NEAR if k0 <= k < k1); ranges = []; a = k0
        for k in cuts:
            if a < k: ranges.append((a, k))
            a = k + 1
        if a < k1: ranges.append((a, k1))
        lines = {}
        for (a, b) in ranges:   # one producer process per range, exactly as run_bulk.py did
            o = f'{WX}/shards/s{s:03d}_r{a}'; os.makedirs(os.path.dirname(o), exist_ok=True)
            run([WC + '/n6prod', PROB, TABF, ROOTS, a, b, o, '--depths', DEPTHS, '--nodecap', CAP])
            for line in open(o + '.trees'):
                w = line.split(); f = dict(zip(w[0:-2:2], w[1:-2:2])); hx = w[-1] if w[-2] == 'hex' else ''; lines[int(f['root'])] = (f, hx)
        man = []
        for k in range(k0, k1):
            closed = k in lines and lines[k][0]['ok'] == '1'
            rec = f'job {int(DEP[k])} {lines[k][1]}' if closed else f'open {int(DEP[k])}'
            status = 'closed' if closed else ('near' if k in NEAR else ('cap' if int(lines[k][0]['nodes']) > CAP else 'fail'))
            body = bulk_chunk(k, rec, R, pfnv); fn = f'p1_{k:06d}.chunk'; rel = f'shards/s{s:03d}/{fn}'
            if status == 'cap' and rel not in CK:   # replaced by caproots/chunks/ in cap(); sha(body) is still verified via manifest.txt below
                open(os.path.join(WB, rel), 'wb').write(body)
            else:
                check(rel, body)
            man.append(f"{k} {fn} {sha(body)} {status} {int(lines[k][0]['nodes']) if k in lines else 0} {int(lines[k][0]['bits']) if closed else 0}\n")
        mt = ''.join(man).encode(); check(f'shards/s{s:03d}/manifest.txt', mt); shutil.copy(f'{GB}/shards/s{s:03d}/manifest.json', d + '/manifest.json')
        ok = sha(mt) == ref['manifest_txt_sha256'] and CK[f'shards/s{s:03d}/manifest.json'] == fsha(d + '/manifest.json')
        for f in os.listdir(WX + '/shards'):
            if f.startswith(f's{s:03d}_'): os.remove(f'{WX}/shards/{f}')
        log(f'shard s{s:03d}', 'OK' if ok else 'MISMATCH'); return s, ok
    sr = range(*map(int, A.shards.split(':'))) if A.shards else range(nsh); res = pmap(shard, sr); check('MANIFESTS.txt', open(GB + '/MANIFESTS.txt', 'rb').read())
    log('bulk shards:', sum(ok for s, ok in res), 'of', len(res), 'OK')

# ---------------------------------------------------------------- cap-root reruns (no node cap)
def cap():
    R, DEP = roots(); pfnv = fnv64(open(PROB, 'rb').read())
    ent = [l.split() for l in open(GB + '/caproots/manifest.txt')]
    pick = RNG.sample(ent, 1) if A.sample else ent   # each cap root is 11-19 M nodes, so --sample reruns just one
    def one(e):
        k = int(e[0]); o = f'{WX}/cap/cap{k}'; os.makedirs(os.path.dirname(o), exist_ok=True); t = time.time()
        run([WC + '/n6prod', PROB, TABF, ROOTS, k, k + 1, o, '--depths', DEPTHS])
        fd, hx = tree_line(o + '.trees'); assert fd['ok'] == '1', k
        body = bulk_chunk(k, f'job {int(DEP[k])} {hx}', R, pfnv); ok = check(f'caproots/chunks/p1_{k:06d}.chunk', body)
        return dict(k=k, ok=ok, nodes=int(fd['nodes']), secs=round(time.time() - t, 1), line=f"{k} chunks/p1_{k:06d}.chunk {sha(body)} closed {fd['nodes']} {fd['bits']}\n")
    res = pmap(one, pick); log('cap', [{x: r[x] for x in r if x != 'line'} for r in res]); STATS['cap'] = [{x: r[x] for x in r if x != 'line'} for r in res]
    if not A.sample: check('caproots/manifest.txt', ''.join(r['line'] for r in res).encode())

# ---------------------------------------------------------------- near roots (2.5 deg collar): tops, subroots, level-3 tops and leaves
NM = None
def near_struct():
    """regenerate the near-stage tops (cheap); returns pfnv, manifest entries and box/depth lookups for every chunk"""
    R, DEP = roots(); pw = fnv64(open(PROBW, 'rb').read()); d = WX + '/near'; os.makedirs(d, exist_ok=True)
    man = [l.split() for l in open(GB + '/nearroots/manifest.txt')]
    tops = {}
    def top1(k):
        pre = f'{d}/top{k}'
        if not os.path.exists(pre + '.top'): run([WC + '/n6prod_near', PROBW, TABF, ROOTS, k, k + 1, pre, '--depths', DEPTHS, '--subtop', NEAR_SUBTOP])
        return k, read_top(pre)
    for k, v in pmap(top1, NEAR): tops[k] = v
    box = {}; p2ref = {}
    for k in NEAR:
        top, recs, SR, SD = tops[k]; box[f'#{k}'] = (R[k], int(DEP[k]))
        for i in range(len(SR)): box[f'@1:{k}/{i}'] = (SR[i], int(SD[i]))
    t3 = {}
    hard = [e for e in man if e[0] == '2' and e[5] == 'closed-above']
    def top3(e):
        k, i = map(int, e[2][3:].split('/')); pre = f'{d}/t3_{k}_{i}'
        if not os.path.exists(pre + '.top'): run([WC + '/n6prod_near', PROBW, TABF, f'{d}/top{k}.open.f64', i, i + 1, pre, '--depths', f'{d}/top{k}.open.depth', '--subtop', NEAR_SUBTOP])
        return e[1], (k, i, read_top(pre))
    for idx, v in pmap(top3, hard):
        t3[idx] = v; SR, SD = v[2][2], v[2][3]
        for j in range(len(SR)): box[f'@2:{idx}/{j}'] = (SR[j], int(SD[j]))
    return pw, R, DEP, tops, t3, box, man
def near_chunk(pw, pas, idx, ref, bx, top, recs, nj, no):
    L = ['# realfp-grid chunk v5', '# draft 2', '# problem fnv ' + pw, f'# campaign pass {pas} index {idx}', '# rows n6_best.json sha256 ' + ROWS_SHA, f'root {ref}',
         'box ' + ' '.join(f2b(float(x)) for x in bx), 'top ' + top]
    for kind, depth, hx in recs: L.append(f'job {depth} {hx}' if kind == 'job' else f'open {depth}')
    L.append(f'end {nj} {no}'); return body_sha(L)
def leaf(binary, prob, bx, d0, tag, nodes, extra=()):
    """one subroot as its own root (a 1-box roots file); node cap 2x the recorded count (a closed tree does not depend on the cap)"""
    o = f'{WX}/leaves/{tag}'; os.makedirs(os.path.dirname(o), exist_ok=True)
    np.asarray(bx, '<f8').tofile(o + '.f64'); np.array([d0], '<i4').tofile(o + '.depth')
    run([binary, prob, TABF, o + '.f64', 0, 1, o, '--depths', o + '.depth', '--nodecap', 2 * nodes + 1000, *extra])
    fd, hx = tree_line(o + '.trees')
    for x in ('.f64', '.depth', '.trees', '.json'):
        if os.path.exists(o + x): os.remove(o + x)
    return fd, hx
def near():
    t = time.time(); pw, R, DEP, tops, t3, box, man = near_struct(); log('near tops', round(time.time() - t), 's')
    open_ = [e for e in man if e[5] in ('open',)]
    s2 = ['realfp-grid-roots 1', 'draft 2', '# rows n6_best.json sha256 ' + ROWS_SHA, 'problem fnv ' + pw, 'd 15', f'roots {len(NEAR)}']
    s2 += [f'{int(DEP[k])} ' + ' '.join(f2b(x) for x in R[k]) for k in NEAR]; check('nearroots/stage2_roots.txt', body_sha(s2))
    # tops: pass-1 chunks and the closed-above pass-2 chunks
    for e in man:
        pas, idx, ref = int(e[0]), int(e[1]), e[2]
        if e[5] != 'closed-above': continue
        if pas == 1: k = int(ref[1:]); top, recs, SR, SD = tops[k]
        else: k, i, (top, recs, SR, SD) = t3[e[1]]
        bx, d0 = box[ref]; nj = sum(r[0] == 'job' for r in recs)
        check(f'nearroots/chunks/p{pas}_{idx:06d}.chunk', near_chunk(pw, pas, idx, ref, bx, top, recs, nj, len(SR)))
    for e in open_:   # pass-3 leaves left open here; the fine stage replaces them, so gen_ndfull.py does not read these chunks
        pas, idx, ref = int(e[0]), int(e[1]), e[2]; bx, d0 = box[ref]
        if sha(near_chunk(pw, pas, idx, ref, bx, '0', [('open', d0, None)], 0, 1)) != e[4]: BAD.append(f'nearroots/chunks/p{pas}_{idx:06d}.chunk (open, replaced)')
    leaves = [e for e in man if e[5] == 'closed']
    if A.sample: leaves = RNG.sample(leaves, min(A.sample, len(leaves)))
    def one(e):
        pas, idx, ref, nodes = int(e[0]), int(e[1]), e[2], int(e[6]); bx, d0 = box[ref]; t = time.time()
        fd, hx = leaf(WC + '/n6prod_near', PROBW, bx, d0, f'near_{pas}_{idx}', nodes)
        ok = fd['ok'] == '1' and check(f'nearroots/chunks/p{pas}_{idx:06d}.chunk', near_chunk(pw, pas, idx, ref, bx, '0', [('job', d0, hx)], 1, 0))
        return dict(ref=ref, ok=ok, nodes=int(fd['nodes']), secs=round(time.time() - t, 2))
    res = pmap(one, leaves); STATS['near_leaves'] = dict(n=len(res), ok=sum(r['ok'] for r in res), nodes=sum(r['nodes'] for r in res), secs=round(sum(r['secs'] for r in res), 1))
    log('near leaves', STATS['near_leaves'], [r for r in res if not r['ok']][:5])
    if A.sample: STATS['near_sample'] = res
    check('nearroots/manifest.txt', open(GB + '/nearroots/manifest.txt', 'rb').read()) if not A.sample else None
    return pw, box

# ---------------------------------------------------------------- fine chains (refined table) below the 12 open pass-3 leaves
def fine():
    t = time.time(); pw, R, DEP, tops, t3, box, nman = near_struct()
    pf = fnv64(open(PROBF, 'rb').read()); d = WX + '/fine'; os.makedirs(d, exist_ok=True)
    fman = [l.split() for l in open(GB + '/nearroots/fine/manifest.txt')]
    heads = [e for e in fman if e[0] == '3']; assert len(heads) == 12
    B12 = np.array([box[e[2]][0] for e in heads], '<f8'); D12 = np.array([box[e[2]][1] for e in heads], '<i4')
    B12.tofile(d + '/open12.f64'); D12.tofile(d + '/open12.depth')
    sys.path.insert(0, SRC); import mkchunk, selfcheck_fine as SC
    Pp = SC.parse_problem(PROBW); dig, hdr, L = SC.parse_table(TAB); SC.TABL = L; mkchunk.SC.TABL = L
    src = inspect.getsource(mkchunk.decode_top).replace('def decode_top(topbits, recs, box0, P, cuts, L):', 'def decode_top_at(topbits, recs, box0, P, cuts, L, L0):').replace('stack = [(list(box0), 0)]', 'stack = [(list(box0), L0)]')
    g = dict(vars(mkchunk)); exec(src, g); decode_top_at = g['decode_top_at']
    def ftop(n):
        pre = f'{d}/t{n}'   # tops were searched with the provisional dense table (v2 + overlay), default max depth
        if not os.path.exists(pre + '.top'): run([WC + '/n6prod_fine', PROBW, TABF, d + '/open12.f64', n, n + 1, pre, '--depths', d + '/open12.depth', '--subtop', FINE_SUBTOP, '--fine', FINE_N, FINEPROTO])
        top, recs, SR, SD = read_top(pre)
        if n in V2_RERUN_TOPS:   # fine-using job records rerun as roots under v2 (max depth 3000, cap 2M), as in the campaign
            bx = [(float(B12[n, 2*v]), float(B12[n, 2*v+1])) for v in range(15)]
            jobs, opens, ns, nc = decode_top_at(top, recs, bx, Pp, True, L, int(D12[n]))
            jf = f'{d}/jobs{n}'
            if not os.path.exists(jf + '.trees'):
                np.array([[x for lh in b for x in lh] for (b, l, hx) in jobs], '<f8').tofile(jf + '.f64'); np.array([l for (b, l, hx) in jobs], '<i4').tofile(jf + '.depth')
                run([WC + '/n6prod_fine', PROBW, TABF, jf + '.f64', 0, 1000000, jf, '--depths', jf + '.depth', '--nodecap', 2000000, '--maxdepth', FINE_MAXDEPTH, '--fine', FINE_N, FINEV2])
            new = {}
            for line in open(jf + '.trees'):
                w = line.split(); f = dict(zip(w[0:-2:2], w[1:-2:2]))
                if f['ok'] == '1': new[int(f['root'])] = w[-1]
            rr = []; ji = 0
            for kind, d_, hx_ in recs:
                if kind == 'job':
                    b, l, _ = jobs[ji]
                    if ji in new and any(x[0] == 'fine' for x in SC.decode(hx_, b, l, Pp, 'prop1')): hx_ = new[ji]
                    ji += 1
                rr.append((kind, d_, hx_))
            recs = rr
        return n, (top, recs, SR, SD)
    FT = dict(pmap(ftop, range(12))); log('fine tops', round(time.time() - t), 's')
    q4 = 0; p4 = []
    for n, e in enumerate(heads):
        top, recs, SR, SD = FT[n]; idx = int(e[1]); nj = sum(r[0] == 'job' for r in recs)
        Lc = ['# realfp-grid chunk v5', '# draft 2', '# problem fnv ' + pf, f'# campaign pass 3 index {idx}', '# rows n6_best.json sha256 ' + ROWS_SHA, f'root {e[2]}',
              'box ' + ' '.join(f2b(float(x)) for x in B12[n]), 'top ' + top] + [f'job {r[1]} {r[2]}' if r[0] == 'job' else f'open {r[1]}' for r in recs] + [f'end {nj} {len(SR)}']
        check(f'nearroots/fine/chunks/p3_{idx:06d}.chunk', body_sha(Lc))
        for jj in range(len(SR)): p4.append((q4, n, idx, jj)); q4 += 1
    byidx = {int(e[1]): e for e in fman if e[0] == '4'}; assert len(byidx) == len(p4)
    todo = RNG.sample(p4, min(A.sample, len(p4))) if A.sample else p4
    def one(x):
        q, n, idx, jj = x; top, recs, SR, SD = FT[n]; e = byidx[q]; t = time.time()
        fd, hx = leaf(WC + '/n6prod_fine', PROBW, SR[jj], int(SD[jj]), f'fine_{q}', int(e[6]), ('--maxdepth', FINE_MAXDEPTH, '--fine', FINE_N, FINEV2))
        Lc = ['# realfp-grid chunk v5', '# draft 2', '# problem fnv ' + pf, f'# campaign pass 4 index {q}', '# rows n6_best.json sha256 ' + ROWS_SHA,
              f'root @3:{idx}/{jj}', 'box ' + ' '.join(f2b(float(v)) for v in SR[jj]), 'top 0', f'job {int(SD[jj])} {hx}', 'end 1 0']
        ok = fd['ok'] == '1' and check(f'nearroots/fine/chunks/p4_{q:06d}.chunk', body_sha(Lc))
        return dict(q=q, ok=ok, nodes=int(fd['nodes']), secs=round(time.time() - t, 2))
    res = pmap(one, todo); STATS['fine_leaves'] = dict(n=len(res), ok=sum(r['ok'] for r in res), nodes=sum(r['nodes'] for r in res), secs=round(sum(r['secs'] for r in res), 1))
    log('fine leaves', STATS['fine_leaves'], [r for r in res if not r['ok']][:5])
    if A.sample: STATS['fine_sample'] = res
    else: check('nearroots/fine/manifest.txt', open(GB + '/nearroots/fine/manifest.txt', 'rb').read())

# ---------------------------------------------------------------- main
setup()
todo = STAGES if A.stage == 'all' else STAGES[:2] + ([A.stage] if A.stage not in STAGES[:2] else [])
for st in todo:
    t, c0 = time.time(), cpu_now(); log('stage', st, '(sample %d)' % A.sample if A.sample else '(full)'); globals()[st](); stage_time(st, t, c0)
json.dump(dict(stats=STATS, mismatches=BAD, sample=A.sample, seed=A.seed, jobs=A.j), open(W + f'/regen_report_{A.stage}{"_s%d" % A.sample if A.sample else ""}.json', 'w'), indent=1)
log('mismatches:', len(BAD), BAD[:20]); log('total', round(time.time() - T0), 's')
sys.exit(1 if BAD else 0)
