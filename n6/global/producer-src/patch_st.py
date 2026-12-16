import os

p=(os.environ['N6PROTO'] + '/producer/src/n6prod.c')
s=open(p).read()
s=s.replace('''/* --selftest-am FILE''','''/* --selftest-split FILE: lean's split_vectors.txt (l, expected variable, 15 boxes, 15 weights) */
static int selftest_split(const char *fn) {
  FILE *f = fopen(fn, "r"); char tok[64]; unsigned l; int e, n = 0, bad = 0; D = 15; PI_LO = hexd("400921fb54442d18"); PIW = PI_LO;
  while (f && fscanf(f, "%u %d", &l, &e) == 2) {
    iv box[MAXD];
    for (int i = 0; i < 15; i++) { fscanf(f, "%63s", tok); box[i].lo = hexd(tok); fscanf(f, "%63s", tok); box[i].hi = hexd(tok); }
    for (int i = 0; i < 15; i++) { fscanf(f, "%63s", tok);
      if (tok[0] == 'c') { wkind[i] = 0; fscanf(f, "%63s", tok); wval[i] = hexd(tok); }
      else { wkind[i] = 1; fscanf(f, "%d", &wg[i]); fscanf(f, "%63s", tok); wval[i] = hexd(tok); } }
    int got = split_var(box, (int)l); n++; if (got != e) bad++;
  }
  printf("split vectors %d mismatches %d\\n", n, bad); return bad != 0;
}
/* --selftest-am FILE''',1)
s=s.replace('''if (!strcmp(argv[1], "--selftest-idx")) return selftest_idx(argv[2]); return selftest_am(argv[2]); }''','''if (!strcmp(argv[1], "--selftest-idx")) return selftest_idx(argv[2]); if (!strcmp(argv[1], "--selftest-split")) return selftest_split(argv[2]); return selftest_am(argv[2]); }''',1)
open(p,'w').write(s)
v=(os.environ['N6PROTO'] + '/producer/src/verify_d2.py')
t=open(v).read()
t=t.replace("    ref = n6ref.index_range(a, b, n0, hlo0, hhi0)\n","    try: ref = n6ref.index_range(a, b, n0, hlo0, hhi0)\n    except OverflowError: ref = None      # the reference's float(Fraction) overflows exactly when |q| > 2^50: whole axis\n")
t+="""o = subprocess.run([PROD, '--selftest-split', os.path.join(co, 'grid', 'n6', 'split_vectors.txt')], capture_output=True, text=True).stdout.strip()
print('4. sr = 2 split vs lean vectors:', o)
"""
open(v,'w').write(t)
