import numpy as np, hashlib, shutil, sys, os
os.chdir((os.environ['N6PROTO'] + '/producer')); sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'realfp'))); from n6ref import bits   # n6ref.py: this repository's n6/realfp/ (formerly realfp grid/n6/)
z = np.load('data/fine/cert/lower_v2.npz')
shutil.copy('data/fine/tab_fine_v1.f64', 'data/fine/tab_fine_v2.f64')
V = np.memmap('data/fine/tab_fine_v2.f64', '<f8', 'r+', shape=(4800, 4800)); V[z['I'], z['J']] = z['L']; V.flush()
# refine text: rewrite the C lines from the dense file
raw = open('data/fine/tab_fine_v1.refine', 'rb').read(); k = raw.rindex(b'# sha256 '); lines = raw[:k].decode().split('\n')
out = []
for l in lines:
    if l.startswith('C '):
        _, i, j, _h = l.split(); i, j = int(i), int(j)
        out.append('C %d %d %s' % (i, j, ''.join(bits(float(V[4 * i + a, 4 * j + b])) for a in range(4) for b in range(4))))
    else: out.append(l)
body = '\n'.join(out).encode(); sha = hashlib.sha256(body).hexdigest(); open('data/fine/tab_fine_v2.refine', 'wb').write(body + ('# sha256 %s\n' % sha).encode())
# consistency: parse back and compare with dense
chk = 0
for l in out:
    if l.startswith('C '):
        _, i, j, h = l.split(); i, j = int(i), int(j); vals = np.frombuffer(bytes.fromhex(h), '>f8').reshape(4, 4)
        assert (vals == V[4 * i:4 * i + 4, 4 * j:4 * j + 4]).all(); chk += 1
L = open('data/near25/n6_w25.problem').read().split('\n'); t = [n for n, l in enumerate(L) if l.startswith('table ')][0]
L.insert(t + 1, 'refine %s 4800 4800 4' % sha); open('data/fine/n6_w25_fine.problem', 'w').write('\n'.join(L))
for f in ['data/fine/tab_fine_v2.refine', 'data/fine/tab_fine_v2.f64', 'data/fine/n6_w25_fine.problem']: print(f, hashlib.sha256(open(f, 'rb').read()).hexdigest())
print('refine body sha', sha, 'C lines checked', chk, 'changed cells', len(z['I']))
   # n6ref.py: this repository's n6/realfp/ (formerly realfp grid/n6/)