import json, glob, hashlib, os
os.chdir((os.environ['N6PROTO'] + '/producer/bulk/nearroots'))
m = json.load(open('manifest.json'))
for r in m['roots']:
    p1 = r['pass1']; l2 = r['l2_leaf_stats']
    print(r['k'], r['status'], 'nodes', r['nodes_total'], 'bits', r['bits_total'], 'cpu_leaf_s', r['cpu_secs_leaf_runs'], 'depth0', r['root_depth'], 'top jobs/opens', p1['jobs'], p1['opens'],
          'l2 closed', l2['closed'], 'fam_l2', l2['fam_leaves'], 'l3 units', [(u['i'], u['leaves'], u['closed']) for u in r['l3_units']], 'open', r['open_leaves'])
    print('   vl pass1', p1['verify_lean']['line'], '| sc', p1['selfcheck']['checked'], p1['selfcheck']['bad'], '| vl l2', l2['verify_lean']['line'], '| sc l2', l2['selfcheck']['checked'], l2['selfcheck']['bad'])
    for u in r['l3_units']: print('   l3', u['i'], u['top']['verify_lean']['line'], 'sc', u['top']['selfcheck']['checked'], u['top']['selfcheck']['bad'], '|', u['verify_lean']['line'], 'sc', u['selfcheck']['checked'], u['selfcheck']['bad'])
print('chunks', len(m['chunks']), 'by pass', {p: sum(1 for c in m['chunks'] if c['pass_'] == p) for p in (1, 2, 3)}, 'status', {s: sum(1 for c in m['chunks'] if c['status'] == s) for s in set(c['status'] for c in m['chunks'])})
print('total nodes (sum)', sum(r['nodes_total'] for r in m['roots']), 'bits', sum(r['bits_total'] for r in m['roots']), 'cpu', sum(r['cpu_secs_leaf_runs'] for r in m['roots']))
print('manifest.json sha', hashlib.sha256(open('manifest.json', 'rb').read()).hexdigest(), 'manifest.txt sha', hashlib.sha256(open('manifest.txt', 'rb').read()).hexdigest())
w = 0; ws = 0
for f in glob.glob('sub/capped*/*.trees') + glob.glob('out/*.trees'):
    t = open(f).read().split()
    if t: d = dict(zip(t[0:-2:2], t[1:-2:2])); w += int(d['nodes']); ws += float(d['secs'])
print('discarded capped attempts nodes', w, 'secs', round(ws))
# open leaves
for f in sorted(glob.glob('sub/out3/s*.trees')):
    t = open(f).read().split(); d = dict(zip(t[0:-2:2], t[1:-2:2]))
    if d['ok'] != '1': print('open', f.split('/s')[-1], 'depth', d['depth'], 'maxd', d['maxd'], 'fail', d['fail'], 'fam', d['fam'])
PY
