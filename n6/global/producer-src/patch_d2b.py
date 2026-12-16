import os

p=(os.environ['N6PROTO'] + '/producer/src/n6prod.c')
s=open(p).read()
def rep(old,new,cnt=1):
    global s
    assert s.count(old)==cnt, (old[:70], s.count(old))
    s=s.replace(old,new)
rep('''  if (CUTS && !ENC_PROP) die("--cuts needs --enc prop1");''','''  if (CUTS && !ENC_PROP) die("--cuts needs --enc prop1");
  if (argc > 1 && !strcmp(argv[1], "--selftest-idx")) return selftest_idx(argv[2]);
  if (argc > 1 && !strcmp(argv[1], "--selftest-am")) return selftest_am(argv[2]);''')
rep('''  if (argc < 7) {''','''  if (argc > 2 && !strncmp(argv[1], "--selftest", 10)) { if (!strcmp(argv[1], "--selftest-idx")) return selftest_idx(argv[2]); return selftest_am(argv[2]); }
  if (argc < 7) {''')
rep('''static int USEBOX0 = 0; static const char *DEPTHS = NULL;''','''static int USEBOX0 = 0; static const char *DEPTHS = NULL;
/* --selftest-idx FILE: lines "ulo uhi n hlo hhi" (bits); prints W or "kmin kmax" for draft 2 section 3.4.2 */
static int selftest_idx(const char *fn) {
  FILE *f = fopen(fn, "r"); char a[40], b[40], c[40], d[40]; int n;
  while (f && fscanf(f, "%39s %39s %d %39s %39s", a, b, &n, c, d) == 5) {
    iv U = {hexd(a), hexd(b)}; long k0, k1;
    if (!idx_range(U, n, hexd(c), hexd(d), &k0, &k1)) puts("W"); else printf("%ld %ld\\n", k0, k1);
  }
  return 0;
}
/* --selftest-am FILE: lean's argmod2_vectors.txt; prints the number of mismatches of this producer's wrapper */
static int selftest_am(const char *fn) {
  FILE *f = fopen(fn, "r"); char line[256]; int n = 0, bad = 0;
  while (f && fgets(line, sizeof line, f)) {
    unsigned long long a, b, c, d, e, g; char w[32]; if (sscanf(line, "%llx %llx %llx %llx %31s", &a, &b, &c, &d, w) < 5) continue;
    iv Y = {hexd_u(a), hexd_u(b)}, X = {hexd_u(c), hexd_u(d)}, A; int got = argmod2(Y, X, &A), ok;
    if (!strcmp(w, "none")) ok = !got; else { sscanf(line, "%*llx %*llx %*llx %*llx %llx %llx", &e, &g); ok = got && bitsof(A.lo) == e && bitsof(A.hi) == g; }
    n++; if (!ok) bad++;
  }
  printf("argmod2 vectors %d mismatches %d\\n", n, bad); return bad != 0;
}''')
rep('static double hexd(const char *h)','static double hexd_u(unsigned long long u) { double x; memcpy(&x, &u, 8); return x; }\nstatic unsigned long long bitsof(double x) { unsigned long long u; memcpy(&u, &x, 8); return u; }\nstatic double hexd(const char *h)')
# table lift
rep('''  ROWMIN = malloc(sizeof(double) * TN0);''','''  TLR = malloc(sizeof(double) * TN0 * TN1); memcpy(TLR, TL, sizeof(double) * (size_t)TN0 * TN1);
  for (size_t q = 0; q < (size_t)TN0 * TN1; q++) { if (!isfinite(TL[q])) die("table entry not finite"); if (TL[q] < ZLO) TL[q] = ZLO; }   /* TL = max(L, zlo) (draft 2, E3) */
  ROWMIN = malloc(sizeof(double) * TN0);''')
# roots depths
rep('''  long k0 = atol(argv[4]), k1 = atol(argv[5]); if (k1 > N) k1 = N;''','''  long k0 = atol(argv[4]), k1 = atol(argv[5]); if (k1 > N) k1 = N;
  int32_t *RDEP = NULL; if (DEPTHS) { RDEP = malloc(4 * N); FILE *g = fopen(DEPTHS, "rb"); if (!g || fread(RDEP, 4, N, g) != (size_t)N) die("depths file"); fclose(g); }''')
rep('''  if (OPENAT) { char ofn[1024]; snprintf(ofn, sizeof ofn, "%s.open.f64", argv[6]); OPENF = fopen(ofn, "wb"); }''','''  if (OPENAT) { char ofn[1024]; snprintf(ofn, sizeof ofn, "%s.open.f64", argv[6]); OPENF = fopen(ofn, "wb"); snprintf(ofn, sizeof ofn, "%s.open.depth", argv[6]); OPEND = fopen(ofn, "wb"); }''')
rep('''    st_open = 0; st_contract = 0;''','''    int d0 = RDEP ? RDEP[k] : depth0; st_jobs = 0;
    st_open = 0; st_contract = 0;''')
rep('st_maxd = depth0; BT.n = 0;','st_maxd = d0; BT.n = 0;')
rep('int ok = process(box, depth0);','int ok = process(box, d0);')
rep('''"open %ld root %ld depth %d ok''','''"open %ld root %ld depth %d ok''')
rep('st_open, k, depth0, ok,','st_open, k, d0, ok,')
rep('''    fprintf(out, "open %ld root''','''    if (TOPMODE) {   /* pass 0 (chunk v5 top): OUT.top = top bits, OUT.rec = job/open records in preorder (mkchunk.py assembles the chunk) */
      char tf[1024]; snprintf(tf, sizeof tf, "%s.top", argv[6]); FILE *g = fopen(tf, "w");
      for (size_t i = 0; i < BT.n; i += 4) fputc("0123456789abcdef"[BT.b[i]*8 + BT.b[i+1]*4 + BT.b[i+2]*2 + (i+3 < BT.n ? BT.b[i+3] : 0)], g); fclose(g);
      snprintf(tf, sizeof tf, "%s.rec", argv[6]); g = fopen(tf, "w"); fwrite(REC, 1, RECN, g); fclose(g);
      fclose(OPENF); fclose(OPEND);
      printf("{\\"top\\": true, \\"jobs\\": %ld, \\"opens\\": %ld, \\"nodes\\": %ld, \\"split\\": %ld, \\"cut\\": %ld, \\"contract\\": %ld, \\"topbits\\": %zu, \\"secs\\": %.2f}\\n", st_jobs, st_open, st_nodes, st_split, st_cut, st_contract, BT.n, secs);
      return ok ? 0 : 1;
    }
    fprintf(out, "open %ld root''')
open(p,'w').write(s); print('ok')
