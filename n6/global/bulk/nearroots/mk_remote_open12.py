import os, numpy as np, shutil, subprocess, hashlib
os.chdir((os.environ['N6PROTO'] + '/producer/bulk/nearroots')); P = (os.environ['N6PROTO'] + '/producer')
open12 = [(7035,218,43),(7042,251,182),(7042,251,198),(7042,251,240),(7042,251,252),(8643,487,90),(8643,487,91),(8643,487,93),(8651,861,169),(8651,861,177),(8651,861,243),(8651,861,251)]
d = 'remote_open12/n6remote'; shutil.rmtree('remote_open12', ignore_errors=True); os.makedirs(d)
D = 15; boxes = []; deps = []
for k, i, j in open12:
    R = np.fromfile(f'sub/t3_{k}_{i}.open.f64', '<f8').reshape(-1, 2 * D); S = np.fromfile(f'sub/t3_{k}_{i}.open.depth', '<i4'); boxes.append(R[j]); deps.append(S[j])
np.array(boxes, dtype='<f8').tofile(d + '/open12.f64'); np.array(deps, dtype='<i4').tofile(d + '/open12.depth')
open(d + '/open12.index.txt', 'w').write(''.join(f'{n} {k} {i} {j} depth {dd}\n' for n, ((k, i, j), dd) in enumerate(zip(open12, deps))))
shutil.copy(P + '/clib/n6prod_near_static', d + '/n6prod_near_static'); shutil.copy(P + '/data/near25/n6_w25.problem', d + '/n6_w25.problem'); shutil.copy(P + '/data/tab_d2.table.f64', d + '/tab_d2.table.f64')
open(d + '/run.sh', 'w').write('#!/bin/sh\n# usage: sh run.sh N [CAP]   runs open leaf N (0..11, see open12.index.txt) -> out/leafN.trees/json (nice 19)\ncd "$(dirname "$0")"; mkdir -p out; n=$1; cap=$2; [ -z "$cap" ] && cap=50000000\nnice -n 19 ./n6prod_near_static n6_w25.problem tab_d2.table.f64 open12.f64 $n $((n+1)) out/leaf$n --depths open12.depth --nodecap $cap > out/leaf$n.json 2> out/leaf$n.err\n')
os.chmod(d + '/run.sh', 0o755)
subprocess.run(['tar', 'czf', 'n6remote_open12.tgz', '-C', 'remote_open12', 'n6remote'], check=True)
h = hashlib.sha256(open('n6remote_open12.tgz', 'rb').read()).hexdigest(); print(os.path.getsize('n6remote_open12.tgz'), h); open('n6remote_open12.tgz.sha256', 'w').write(h + '  n6remote_open12.tgz\n')
