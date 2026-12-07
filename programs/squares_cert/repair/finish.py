# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Repair script as run on cyber1 on Dec 6, 2026 (absolute Windows paths kept; this header added).
import os, sys, json, time, shutil, glob, subprocess
sys.path.insert(0, r'C:\sd\grok\n4cert')
from n4_priority import set_below_normal
set_below_normal()
from n4_replay_stream import replay_file_stream
B = r'C:\sd\grok\n4cert'
RG = B + r'\regen'
PY = r'C:\Users\rschl\miniconda3\envs\math\python.exe'
def log(*a):
    print(time.strftime('%H:%M:%S'), *a, flush=True)
# 1. stream replay of 73, 74 now (76 once regen is done)
rows = {}
def do(i):
    p = rf'{RG}\pass1_tail1\chunk_{i:05d}.n4c'
    log('stream replay', i)
    try:
        r = replay_file_stream(p)
    except Exception as e:
        r = dict(ok=False, path=p, pass_dir='pass1_tail1', error=repr(e))
    log('  ->', i, r.get('ok'), r.get('main_nodes'), r.get('survivors'), r.get('error'))
    rows[i] = r
    with open(RG + r'\results_regen.jsonl', 'a', encoding='utf-8') as f:
        f.write(json.dumps(r) + '\n')
for i in (73, 74):
    do(i)
# 2. wait for regen of 76
while True:
    t = open(RG + r'\regen1.out').read()
    if 'DONE 76' in t:
        break
    time.sleep(30)
log('regen 76 done; sidecar:', open(RG + r'\pass1_tail1\chunk_00076.n4c.sha256').read().strip())
# independent serial n4_replay.py on 76 in parallel
sp = subprocess.Popen([PY, '-u', B + r'\n4_replay.py', RG + r'\pass1_tail1\chunk_00076.n4c'],
                      stdout=open(RG + r'\replay76_serial.out', 'w'), stderr=subprocess.STDOUT, cwd=B,
                      creationflags=0x00004000)
do(76)
log('waiting for serial n4_replay on 76')
sp.wait()
log('serial replay exit', sp.returncode)
# 3. merged results + merged surv.json run dir
bad = {rf'{B}\run\pass1_tail1\chunk_{i:05d}.n4c' for i in (73, 74, 76)}
out = RG + r'\results_merged.jsonl'
n = 0
with open(out, 'w', encoding='utf-8') as g:
    for ln in open(B + r'\replay\results.jsonl', encoding='utf-8'):
        d = json.loads(ln)
        if d['path'] in bad:
            continue
        g.write(ln if ln.endswith('\n') else ln + '\n'); n += 1
    for i in (73, 74, 76):
        g.write(json.dumps(rows[i]) + '\n'); n += 1
log('merged rows', n)
md = RG + r'\merged_run'
for pd_ in ('pass0_main', 'pass1_tail1', 'pass2_tail2'):
    os.makedirs(f'{md}\\{pd_}', exist_ok=True)
    for f in glob.glob(f'{B}\\run\\{pd_}\\*.surv.json'):
        shutil.copy(f, f'{md}\\{pd_}\\' + os.path.basename(f))
for i in (73, 74, 76):
    shutil.copy(rf'{RG}\pass1_tail1\chunk_{i:05d}.surv.json', rf'{md}\pass1_tail1\chunk_{i:05d}.surv.json')
r = subprocess.run([PY, B + r'\n4_chain_check.py', '--results', out, '--run', md, '--out', RG + r'\chain_merged.json'],
                   capture_output=True, text=True, cwd=B)
open(RG + r'\chain_merged.out', 'w').write(r.stdout + r.stderr)
log('chain check exit', r.returncode)
# totals
tot = 0; surv = 0; ok = 0
for ln in open(out, encoding='utf-8'):
    d = json.loads(ln)
    if d.get('ok'):
        ok += 1; tot += d['main_nodes']; surv += d['survivors']
log('TOTAL ok', ok, 'nodes', tot, 'survivors', surv)
log('FINISHED')
