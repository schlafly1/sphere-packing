# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Replay every certificate under RUNDIR/pass*/ in parallel (resumable).

usage: python n4_replay_all.py --run C:\\sd\\grok\\n4cert\\run --out C:\\sd\\grok\\n4cert\\replay --workers 24

Writes OUT/results.jsonl (one JSON line per file), OUT/status.json, and
OUT/progress/*.json for in-flight files.  Files already recorded OK in
results.jsonl are skipped on restart.  Never modifies certificates.
"""
from __future__ import annotations
import argparse, glob, json, os, sys, time, traceback
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from n4_priority import set_below_normal

OUT_DIR = [None]


def _init(out):
    OUT_DIR[0] = out
    set_below_normal()


def work(path):
    from n4_replay_stream import replay_file_stream
    prog = os.path.join(OUT_DIR[0], 'progress',
                        os.path.basename(os.path.dirname(path)) + '__' + os.path.basename(path) + '.json')
    t0 = time.time()
    try:
        r = replay_file_stream(path, progress_path=prog)
    except Exception as e:
        r = dict(ok=False, path=path, name=os.path.basename(path),
                 pass_dir=os.path.basename(os.path.dirname(path)),
                 error=f'{type(e).__name__}: {e}',
                 trace=traceback.format_exc()[-1500:], seconds=time.time() - t0)
    try:
        os.remove(prog)
    except OSError:
        pass
    return r


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--run', required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--workers', type=int, default=24)
    a = ap.parse_args()
    try:
        sys.stdout.reconfigure(line_buffering=True)
    except Exception:
        pass
    out = os.path.abspath(a.out)
    os.makedirs(os.path.join(out, 'progress'), exist_ok=True)
    res_path = os.path.join(out, 'results.jsonl')
    done_ok = set()
    if os.path.exists(res_path):
        for ln in open(res_path, encoding='utf-8'):
            try:
                d = json.loads(ln)
            except Exception:
                continue
            if d.get('ok'):
                done_ok.add(d['path'])
    files = []
    for p in sorted(glob.glob(os.path.join(a.run, 'pass*', '*.n4c'))):
        files.append((os.path.getsize(p), p))
    total_bytes = sum(s for s, _ in files)
    todo = [p for s, p in sorted(files, reverse=True) if p not in done_ok]
    sizes = dict((p, s) for s, p in files)
    st = dict(started=time.strftime('%Y-%m-%dT%H:%M:%S'), files_total=len(files),
              files_resumed_ok=len(done_ok), workers=a.workers, priority=set_below_normal(),
              ok=0, failed=0, nodes=0, survivors=0, bytes_done=sum(sizes[p] for p in done_ok),
              bytes_total=total_bytes, done=False)
    t0 = time.time()
    print(f'replaying {len(todo)} files ({len(done_ok)} already ok) with {a.workers} workers', flush=True)

    def write_status():
        el = time.time() - t0
        st['elapsed_s'] = el
        st['updated'] = time.strftime('%Y-%m-%dT%H:%M:%S')
        prog = {}
        for f in glob.glob(os.path.join(out, 'progress', '*.json')):
            try:
                prog[os.path.basename(f)] = json.load(open(f))
            except Exception:
                pass
        inflight = sum(v['pos'] for v in prog.values())
        done_b = st['bytes_done'] - sum(sizes.get(p, 0) for p in done_ok) + 0
        frac_bytes = (st['bytes_done'] + inflight) / max(total_bytes, 1)
        st['frac_bytes'] = frac_bytes
        st['inflight'] = {k: dict(frac=v['pos'] / v['size'], nodes=v['nodes'], t=v['t']) for k, v in prog.items()}
        new_b = st['bytes_done'] - sum(sizes[p] for p in done_ok) + inflight
        st['rate_bytes_per_s'] = new_b / max(el, 1e-6)
        st['eta_s_bytes_naive'] = ((total_bytes - st['bytes_done'] - inflight) / st['rate_bytes_per_s']
                                   if st['rate_bytes_per_s'] > 0 else None)
        tmp = os.path.join(out, 'status.json.tmp')
        json.dump(st, open(tmp, 'w'), indent=1)
        os.replace(tmp, os.path.join(out, 'status.json'))

    write_status()
    last = time.time()
    with Pool(processes=a.workers, initializer=_init, initargs=(out,)) as pool, \
            open(res_path, 'a', encoding='utf-8') as rf:
        for r in pool.imap_unordered(work, todo, chunksize=1):
            rf.write(json.dumps(r) + '\n')
            rf.flush()
            if r.get('ok'):
                st['ok'] += 1
                st['nodes'] += r['main_nodes']
                st['survivors'] += r['survivors']
                st['bytes_done'] += r['bytes']
                if r['seconds'] > 600:
                    print(f"  big {r['pass_dir']}/{r['name']} nodes={r['main_nodes']} {r['seconds']:.0f}s "
                          f"{r['main_nodes']/r['seconds']:.1f} n/s", flush=True)
            else:
                st['failed'] += 1
                print('FAIL', r['path'], r.get('error'), flush=True)
            if time.time() - last > 15:
                write_status()
                last = time.time()
                print(f"  ok={st['ok']} failed={st['failed']} nodes={st['nodes']} "
                      f"frac_bytes={st['frac_bytes']:.3f} elapsed={st['elapsed_s']:.0f}s", flush=True)
    st['done'] = True
    write_status()
    print('DONE', json.dumps({k: st[k] for k in ('ok', 'failed', 'nodes', 'survivors', 'elapsed_s')}), flush=True)
    return 0 if st['failed'] == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
