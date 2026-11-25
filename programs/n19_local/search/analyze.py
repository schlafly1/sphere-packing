# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
import json, glob, collections
TS = 72.028937739719986
rows = []
for f in sorted(glob.glob('res_*.jsonl')):
    for l in open(f):
        r = json.loads(l); rows.append(r)
print('runs', len(rows))
for mode in sorted(set(r['mode'] for r in rows)):
    R = [r for r in rows if r['mode'] == mode]
    c = collections.Counter()
    for r in R:
        th = r['final_theta']
        key = 'theta*' if abs(th - TS) < 1e-6 else ('ico 72' if abs(th - 72) < 1e-6 else ('>=theta*-1e-6' if th >= TS - 1e-6 else '%.3f' % th))
        c[key] += 1
    ico_first = sum(1 for r in R if r['ico'])
    print(mode, len(R), 'ico-trap hits', ico_first, dict(sorted(c.items(), key=lambda kv: -kv[1])[:12]))
best = sorted(rows, key=lambda r: -r['final_theta'])[:8]
print('top:', ['%.10f %s' % (r['final_theta'], r['mode']) for r in best])
above = [r for r in rows if r['final_theta'] > TS + 1e-7]
print('strictly above theta* + 1e-7:', len(above), ['%.10f' % r['final_theta'] for r in above])
near = [r for r in rows if TS - 1e-6 <= r['final_theta'] and abs(r['final_theta'] - TS) > 1e-8]
print('within 1e-6 below/above but not equal:', len(near))
hist = collections.Counter(round(r['final_theta'], 2) for r in rows)
print('histogram (0.01 deg):', sorted(hist.items()))
