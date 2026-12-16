import os, sys, hashlib, struct, json
sys.path.insert(0, (os.environ['N6PROTO'] + '/producer/bulk'))
from run_bulk import chunk_text, R, DEP, PFNV, ROWS_SHA, fnv64, f2b
N = (os.environ['N6PROTO'] + '/producer/bulk/nearroots'); O = N + '/stage1_open'; os.makedirs(O, exist_ok=True)
NEAR = [7035, 7042, 7043, 8643, 8651]; assert PFNV == '7f22e4c5bf7fbd96'
man = []
for k in NEAR:
    body = chunk_text(k, f'open {int(DEP[k])}'); fn = f'p1_{k:06d}.chunk'; open(f'{O}/{fn}', 'wb').write(body)
    man.append(f'{k} {fn} {hashlib.sha256(body).hexdigest()} open {int(DEP[k])}\n')
open(O + '/manifest.txt', 'w').write(''.join(man))
P2 = fnv64(open((os.environ['N6PROTO'] + '/producer/data/near25/n6_w25.problem'), 'rb').read())
L5 = ['realfp-grid-roots 1', 'draft 2', '# rows n6_best.json sha256 ' + ROWS_SHA, 'problem fnv ' + P2, 'd 15', f'roots {len(NEAR)}']
for k in NEAR: L5.append(f'{int(DEP[k])} ' + ' '.join(f2b(x) for x in R[k]))
body = ('\n'.join(L5) + '\n').encode(); open(N + '/stage2_roots.txt', 'wb').write(body + f'# sha256 {hashlib.sha256(body).hexdigest()}\n'.encode())
# cross-check: boxes in the stage-1 open chunks == stage-2 roots, bit for bit
s1 = {}
for k in NEAR:
    t = open(f'{O}/p1_{k:06d}.chunk').read().splitlines(); s1[k] = (t[6], [l for l in t if l.startswith('open ')][0].split()[1])
s2 = open(N + '/stage2_roots.txt').read().splitlines()[6:11]
for k, l in zip(NEAR, s2):
    d, *hx = l.split(); assert s1[k][0] == 'box ' + ' '.join(hx) and s1[k][1] == d, k
    assert [struct.unpack('>d', bytes.fromhex(h))[0] for h in hx] == list(map(float, R[k]))
print(open(O + '/manifest.txt').read()); print('stage2 fnv', P2, 'boxes identical')
for f in [O + '/manifest.txt', N + '/stage2_roots.txt']: print(f, hashlib.sha256(open(f, 'rb').read()).hexdigest())
