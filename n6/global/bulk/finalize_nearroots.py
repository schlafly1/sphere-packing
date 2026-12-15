#!/usr/bin/env python3
"""Finalize the N=6 near-root stage (2.5 deg collar, problem data/near25/n6_w25.problem).  usage: python3 bulk/finalize_nearroots.py
Structure per near root K (chunk v5, mode A chain):
  pass 1 chunk  p1_K : top tree below root K (n6prod_near --subtop 14): job records + open records (subroots)
  pass 2 chunks      : one per open leaf of pass 1 (in near-root order, then preorder): a single job, OR (hard subroots) a top tree again
  pass 3 chunks      : one per open leaf of those pass-2 tops: a job, or open
Checks: each top decodes to its records and its open boxes equal the .open.f64 bit for bit; verify_lean (lean's rfg_check_x) on every
job record and every closed leaf tree; mpmath selfcheck on samples; negative test against the 2.0 deg problem (data/lean/n6.problem)."""
import os, sys, json, hashlib, subprocess, ast, inspect, random
import numpy as np
B = os.path.dirname(os.path.abspath(__file__)); P = os.path.dirname(B); sys.path.insert(0, P + '/src'); sys.path.insert(0, B)
import mkchunk, selfcheck as SC
from run_bulk import TABT, ROOTS, ROWS_SHA, DEP, R as ROOTBOX, fnv64, f2b
PROB = P + '/data/near25/n6_w25.problem'; PROB20 = P + '/data/lean/n6.problem'
PFNV = fnv64(open(PROB, 'rb').read()); PSHA = hashlib.sha256(open(PROB, 'rb').read()).hexdigest()
N = B + '/nearroots'; os.makedirs(N + '/chunks', exist_ok=True); os.makedirs(N + '/check', exist_ok=True)
NEAR = [7035, 7042, 7043, 8643, 8651]
src = inspect.getsource(mkchunk.decode_top).replace('def decode_top(topbits, recs, box0, P, cuts, L):', 'def decode_top_at(topbits, recs, box0, P, cuts, L, L0):').replace('stack = [(list(box0), 0)]', 'stack = [(list(box0), L0)]')
assert 'L0)]' in src; g = dict(vars(mkchunk)); exec(src, g); decode_top_at = g['decode_top_at']
Pp = mkchunk.parse_problem(PROB); dig, hdr, L = mkchunk.parse_table(TABT); SC.TABL = L; SC.ZLO_V = mkchunk.b2f(hdr['zlo'][0][0])
def body_sha(lines):
    body = ('\n'.join(lines) + '\n').encode(); return body + f'# sha256 {hashlib.sha256(body).hexdigest()}\n'.encode()
def vl(prob, trees, roots):
    r = subprocess.run([P + '/clib/verify_lean', prob, TABT, trees, roots], capture_output=True, text=True)
    last = [l for l in r.stdout.splitlines() if l.startswith('lean rfg_check_x')][-1]; x = last.split()
    return dict(tested=int(x[2]), accepted=int(x[4]), rejected=int(x[6]), line=last, fails=[l for l in r.stdout.splitlines() if l.startswith('FAIL')])
def sc(trees, roots, depths, seed, per=150):
    so = subprocess.run(['python3', P + '/src/selfcheck_nl.py', PROB, TABT, trees, '--roots', roots, '--depths', depths, '--max-leaves-per-root', str(per), '--seed', str(seed)], capture_output=True, text=True).stdout.strip().splitlines()
    return ast.literal_eval(so[-1])
def parse_tree_line(fn):
    line = open(fn).read().strip(); w = line.split(); fd = dict(zip(w[0:-2:2], w[1:-2:2])); hx = w[-1] if w[-2] == 'hex' else ''
    return line, fd, hx
man = []; summ = []; allok = True; cnt = {2: 0, 3: 0}; neg = dict(tested=0, accepted=0, rejected=0, rejected_with_fam0=0, trees_fam0=0, trees_fam0_rejected=0)
def chunk(pas, idx, ref, box, top, recs, nj, no):
    L5 = ['# realfp-grid chunk v5', '# draft 2', '# problem fnv ' + PFNV, f'# campaign pass {pas} index {idx}', '# rows n6_best.json sha256 ' + ROWS_SHA, f'root {ref}', 'box ' + ' '.join(f2b(float(x)) for x in box), 'top ' + top]
    for kind, depth, hx in recs: L5.append(f'job {depth} {hx}' if kind == 'job' else f'open {depth}')
    L5.append(f'end {nj} {no}'); body = body_sha(L5); fn = f'p{pas}_{idx:06d}.chunk'; open(f'{N}/chunks/{fn}', 'wb').write(body); return fn, body
def add(pas, idx, ref, fn, body, status, nodes, bits):
    man.append(dict(pass_=pas, index=idx, root=ref, file='chunks/' + fn, sha256=hashlib.sha256(body).hexdigest(), status=status, nodes=nodes, bits=bits, bytes=len(body)))
def top_unit(pre, box, d0, tag, seed):
    """decode a top below one box, check its job records, return (top, recs, jobs, opens, SR, SD, info)."""
    top = open(pre + '.top').read().strip(); recs = []
    for line in open(pre + '.rec'):
        w = line.split(); recs.append(('job', int(w[1]), w[2]) if w[0] == 'job' else ('open', int(w[1]), None))
    jobs, opens, nsplit, ncut = decode_top_at(top, recs, box, Pp, True, L, d0)
    SR = np.fromfile(pre + '.open.f64', '<f8').reshape(-1, Pp.d, 2); SD = np.fromfile(pre + '.open.depth', '<i4'); assert len(SR) == len(opens) == len(SD)
    for i, (b, l, _) in enumerate(opens): assert SD[i] == l and all(SR[i, v, 0] == b[v][0] and SR[i, v, 1] == b[v][1] for v in range(Pp.d)), (tag, i)
    jf = f'{N}/check/{tag}.jobs'
    np.array([[x for lh in b for x in lh] for (b, l, hx) in jobs], dtype='<f8').tofile(jf + '.f64'); np.array([l for (b, l, hx) in jobs], dtype='<i4').tofile(jf + '.depth')
    lines = [f'open 0 root {i} depth {l} ok 1 nodes 0 bits {4*len(hx)} hex {hx}' for i, (b, l, hx) in enumerate(jobs)]
    open(jf + '.trees', 'w').write('\n'.join(lines) + '\n'); v = vl(PROB, jf + '.trees', jf + '.f64')
    pick = sorted(random.Random(seed).sample(range(len(jobs)), min(200, len(jobs)))); open(jf + '.sc.trees', 'w').write('\n'.join(lines[i] for i in pick) + '\n')
    s = sc(jf + '.sc.trees', jf + '.f64', jf + '.depth', seed, 50)
    ok = v['accepted'] == v['tested'] == len(jobs) and v['rejected'] == 0 and s['bad'] == 0
    info = dict(tag=tag, jobs=len(jobs), opens=len(opens), splits=nsplit, cuts=ncut, topbits=len(top) * 4, nodes=len(jobs) + nsplit + ncut + len(opens), verify_lean=v, selfcheck=s, ok=ok)
    info['bits'] = info['topbits'] + sum(4 * len(r[2]) for r in recs if r[0] == 'job')
    return top, recs, jobs, opens, SR, SD, info
def leaf_batch(tag, items, rootsf, seed):
    """items: list of (leaf_index, tree_line, fields). verify_lean + selfcheck on closed ones + negative test with the 2.0 problem."""
    closed = [it for it in items if it[2]['ok'] == '1']; tf = f'{N}/check/{tag}.trees'; open(tf, 'w').write(''.join(it[1] + '\n' for it in closed))
    v = vl(PROB, tf, rootsf) if closed else dict(tested=0, accepted=0, rejected=0, line='none', fails=[])
    small = [it for it in closed if int(it[2]['nodes']) <= 50000]; pick = random.Random(seed).sample(small, min(12, len(small)))
    open(f'{N}/check/{tag}.sc.trees', 'w').write(''.join(it[1] + '\n' for it in pick))
    s = sc(f'{N}/check/{tag}.sc.trees', rootsf, rootsf[:-4] + '.depth', seed, 150) if pick else dict(bad=0, checked=0)
    if closed:   # negative test against the 2.0 deg problem
        n = vl(PROB20, tf, rootsf); failed = {int(x.split()[2]) for x in n['fails']}
        neg['tested'] += n['tested']; neg['accepted'] += n['accepted']; neg['rejected'] += n['rejected']
        f0 = [it for it in closed if int(it[2]['fam']) == 0]; neg['trees_fam0'] += len(f0); neg['trees_fam0_rejected'] += sum(1 for it in f0 if it[0] in failed)
        neg['rejected_with_fam0'] += sum(1 for it in f0 if it[0] in failed)
    return v, s, len(closed)
q2 = 0; q3 = 0
for k in NEAR:
    box = [(float(ROOTBOX[k][2*i]), float(ROOTBOX[k][2*i+1])) for i in range(Pp.d)]; d0 = int(DEP[k]); pre = f'{N}/sub/top{k}'
    top, recs, jobs, opens, SR, SD, info1 = top_unit(pre, box, d0, f'top{k}', k)
    fn, body = chunk(1, k, f'#{k}', ROOTBOX[k], top, recs, len(jobs), len(opens)); add(1, k, f'#{k}', fn, body, 'closed-above', info1['nodes'], info1['bits'])
    ent = dict(k=k, collar_deg=2.5, collar_bits='3feff833f9e64369', root_depth=d0, pass1=info1, level2=[], l2_leaf_stats={}, l3_units=[])
    items2 = []; st2 = {}
    for i in range(len(opens)):
        o = f'{N}/sub/out/s{k}_{i}'; t3 = f'{N}/sub/t3_{k}_{i}'
        if os.path.exists(o + '.trees') and ' ok 1 ' in open(o + '.trees').read():
            line, fd, hx = parse_tree_line(o + '.trees'); assert int(fd['root']) == i; items2.append((i, line, fd)); st2[i] = (fd, hx)
    v2, s2, nc2 = leaf_batch(f'sub2_{k}', items2, pre + '.open.f64', 200 + k)
    ent['l2_leaf_stats'] = dict(closed=nc2, verify_lean=v2, selfcheck=s2, nodes=sum(int(it[2]['nodes']) for it in items2), bits=sum(int(it[2]['bits']) for it in items2), secs=round(sum(float(it[2]['secs']) for it in items2), 1), fam_leaves=sum(int(it[2]['fam']) for it in items2), max_nodes=max(int(it[2]['nodes']) for it in items2))
    ok = info1['ok'] and v2['accepted'] == v2['tested'] == nc2 and v2['rejected'] == 0 and s2['bad'] == 0
    nodes_all = info1['nodes'] + ent['l2_leaf_stats']['nodes']; bits_all = info1['bits'] + ent['l2_leaf_stats']['bits']; secs_all = ent['l2_leaf_stats']['secs']; open_final = []
    q2_start = q2
    # pass-2 chunks, one per open leaf i of pass 1, in order; hard ones are tops
    pass2 = {}
    for i in range(len(opens)): pass2[i] = q2; q2 += 1
    for i in range(len(opens)):
        ref = f'@1:{k}/{i}'; bx = SR[i]; di = int(SD[i]); idx = pass2[i]
        if i in st2:
            fd, hx = st2[i]; fn, body = chunk(2, idx, ref, bx.reshape(-1), '0', [('job', di, hx)], 1, 0); add(2, idx, ref, fn, body, 'closed', int(fd['nodes']), int(fd['bits']))
        else:
            t3 = f'{N}/sub/t3_{k}_{i}'; assert os.path.exists(t3 + '.top'), (k, i)
            bxl = [(float(bx[v, 0]), float(bx[v, 1])) for v in range(Pp.d)]
            top3, recs3, jobs3, opens3, SR3, SD3, info3 = top_unit(t3, bxl, di, f'top3_{k}_{i}', 1000 * k + i)
            fn, body = chunk(2, idx, ref, bx.reshape(-1), top3, recs3, len(jobs3), len(opens3)); add(2, idx, ref, fn, body, 'closed-above', info3['nodes'], info3['bits'])
            items3 = []; fin = []
            for j in range(len(opens3)):
                o = f'{N}/sub/out3/s{k}_{i}_{j}.trees'; line, fd, hx = parse_tree_line(o); items3.append((j, line, fd))
            v3, s3, nc3 = leaf_batch(f'sub3_{k}_{i}', items3, t3 + '.open.f64', 5000 + 1000 * k + i)
            for (j, line, fd) in items3:
                hx = line.split()[-1] if fd['ok'] == '1' else ''; ref3 = f'@2:{idx}/{j}'; di3 = int(SD3[j]); idx3 = q3; q3 += 1
                if fd['ok'] == '1': fn, body = chunk(3, idx3, ref3, SR3[j].reshape(-1), '0', [('job', di3, hx)], 1, 0); add(3, idx3, ref3, fn, body, 'closed', int(fd['nodes']), int(fd['bits']))
                else: fn, body = chunk(3, idx3, ref3, SR3[j].reshape(-1), '0', [('open', di3, None)], 0, 1); add(3, idx3, ref3, fn, body, 'open', int(fd['nodes']), 0); open_final.append((k, i, j))
            n3 = sum(int(it[2]['nodes']) for it in items3); b3 = sum(int(it[2]['bits']) for it in items3 if it[2]['ok'] == '1'); c3 = round(sum(float(it[2]['secs']) for it in items3), 1)
            u = dict(i=i, top=info3, leaves=len(items3), closed=nc3, verify_lean=v3, selfcheck=s3, nodes=n3, bits=b3, secs=c3, fam_leaves=sum(int(it[2]['fam']) for it in items3), max_nodes=max(int(it[2]['nodes']) for it in items3))
            ent['l3_units'].append(u); ok &= info3['ok'] and v3['accepted'] == v3['tested'] == nc3 and v3['rejected'] == 0 and s3['bad'] == 0
            nodes_all += info3['nodes'] + n3; bits_all += info3['bits'] + b3; secs_all += c3
            # the capped level-2 attempt for this subroot is wasted work; recorded separately
    ent.update(ok=ok, open_leaves=open_final, nodes_total=nodes_all, bits_total=bits_all, cpu_secs_leaf_runs=round(secs_all, 1), status='closed' if ok and not open_final else 'open')
    allok &= ok; summ.append(ent)
    print(k, ent['status'], 'nodes', nodes_all, 'bits', bits_all, 'cpu', round(secs_all), 'subroots', len(opens), 'hard', len(ent['l3_units']), 'open', open_final, 'ok', ok, flush=True)
mt = ''.join(f"{m['pass_']} {m['index']} {m['root']} {m['file']} {m['sha256']} {m['status']} {m['nodes']} {m['bits']}\n" for m in man)
open(N + '/manifest.txt', 'w').write(mt)
json.dump(dict(problem='data/near25/n6_w25.problem', problem_fnv=PFNV, problem_sha256=PSHA, collar_bits='3feff833f9e64369', collar_deg=2.5, rows_sha256=ROWS_SHA, table='data/tab_d2.table',
               producer='clib/n6prod_near (src/n6prod_near.c = n6prod.c + --subtop)', all_ok=allok, negative_test_vs_2deg_problem=neg, roots=summ, chunks=man,
               chunk_bytes=sum(m['bytes'] for m in man), manifest_txt_sha256=hashlib.sha256(mt.encode()).hexdigest()), open(N + '/manifest.json', 'w'), indent=1)
print('all_ok', allok, 'problem fnv', PFNV, 'sha256', PSHA, 'chunks', len(man), 'bytes', sum(m['bytes'] for m in man), 'manifest.txt sha256', hashlib.sha256(mt.encode()).hexdigest()); print('negative', neg)
