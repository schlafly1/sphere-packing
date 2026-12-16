/* verify_lean: run lean's C checker rfg_check_x (vendor_d4/grid_x.c, wip-n6mvs d2a2ba9 (D4), unmodified) on n6prod trees.
   Builds the Lean data objects (Array / ByteArray / FloatArray / String) that checkGridXTImpl would pass, from the
   producer's problem text and table text, then calls rfg_check_x once per root tree.
   usage: verify_lean PROBLEM5 TABLE TREES ROOTS.f64 [--limit N] [--first K]   (TREES: n6prod .trees lines, ok 1 only) */
#include "vendor_d4/grid_x.c"
#include <stdio.h>
extern void lean_initialize_runtime_module(void);

/* Stand-ins for the Lean closures the tape needs (Tape.unaryFns: sin/cos slow path = Interval64.sin/cos with the exact
   'avoids', and acos). The slow path here decides 'avoids' with 113-bit quad arithmetic (independent of the producer's
   double-double code); the fast path and everything else is lean's C. */
#include <quadmath.h>
static const __float128 QPI_ = 3.14159265358979323846264338327950288Q;
static int avoids_q(double a, double b, int c) {
  __float128 u = ((__float128)a * 2 / QPI_ - c) / 4; __float128 n = floorq(u);
  return (__float128)b <= (4 * n + c + 4) * QPI_ / 2;
}
static iv trig_full(int cosine, iv a) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  if (isinf(a.lo) || isinf(a.hi)) { iv r = {-1.0, 1.0}; return r; }
  int okl = avoids_q(a.lo, a.hi, cosine ? 2 : 3), oku = avoids_q(a.lo, a.hi, cosine ? 0 : 1); iv r;
  if (cosine) { r.lo = okl ? fmin_l(iv64_dir_cos_down(a.lo), iv64_dir_cos_down(a.hi)) : -1.0; r.hi = oku ? fmax_l(iv64_dir_cos_up(a.lo), iv64_dir_cos_up(a.hi)) : 1.0; }
  else { r.lo = okl ? fmin_l(iv64_dir_sin_down(a.lo), iv64_dir_sin_down(a.hi)) : -1.0; r.hi = oku ? fmax_l(iv64_dir_sin_up(a.lo), iv64_dir_sin_up(a.hi)) : 1.0; }
  return r;
}
static lean_object *fn_sin(lean_object *x) { iv a = iv_unbox(x); lean_dec(x); return iv_box(trig_full(0, a)); }
static lean_object *fn_cos(lean_object *x) { iv a = iv_unbox(x); lean_dec(x); return iv_box(trig_full(1, a)); }
extern double iv64_dir_acos_down(double), iv64_dir_acos_up(double);
static lean_object *fn_acos(lean_object *x) {
  iv a = iv_unbox(x); lean_dec(x); iv r;
  if (isnan(a.lo) || isnan(a.hi)) r = IV_INVALID;
  else { double hi = a.hi, lo = a.lo; r.lo = hi < -1 ? D_of(0x400921fb54442d18ULL) : 1 < hi ? 0.0 : iv64_dir_acos_down(hi); r.hi = lo < -1 ? D_of(0x400921fb54442d19ULL) : 1 < lo ? 0.0 : iv64_dir_acos_up(lo); }
  return iv_box(r);
}
static char *LP;
static char *nextline(void) { if (!*LP) return NULL; char *s = LP; char *e = strchr(LP, '\n'); if (e) { *e = 0; LP = e + 1; } else LP += strlen(LP); return s; }
static double hexdb(const char *h) { uint64_t u = strtoull(h, NULL, 16); double x; memcpy(&x, &u, 8); return x; }
static void die(const char *m) { fprintf(stderr, "verify_lean: %s\n", m); exit(2); }
static char *slurp(const char *fn, long *n) { FILE *f = fopen(fn, "rb"); if (!f) die(fn); fseek(f, 0, SEEK_END); *n = ftell(f); fseek(f, 0, SEEK_SET); char *b = malloc(*n + 1); if (fread(b, 1, *n, f) != (size_t)*n) die("read"); b[*n] = 0; fclose(f); return b; }
static lean_object *mk_bytes(const void *p, size_t n) { lean_object *o = lean_alloc_sarray(1, n, n); memcpy(lean_sarray_cptr(o), p, n); return o; }
static lean_object *mk_floats(const double *p, size_t n) { lean_object *o = lean_alloc_sarray(8, n, n); memcpy(lean_sarray_cptr(o), p, 8 * n); return o; }
typedef struct { lean_object *code, *ks; int nout; int out[8]; } tp_t;
static tp_t read_tape(void) {
  tp_t t; char *l = nextline(); int nk, nc; sscanf(l, "consts %d", &nk);
  double *ks = malloc(sizeof(double) * 2 * (nk + 1));
  for (int i = 0; i < nk; i++) { char a[40], b[40]; l = nextline(); sscanf(l, "%39s %39s", a, b); ks[2*i] = hexdb(a); ks[2*i+1] = hexdb(b); }
  l = nextline(); sscanf(l, "tape %d", &nc); uint32_t *cd = malloc(12 * nc);
  for (int i = 0; i < nc; i++) { unsigned o, a, b; l = nextline(); sscanf(l, "%u %u %u", &o, &a, &b); cd[3*i] = o; cd[3*i+1] = a; cd[3*i+2] = b; }
  l = nextline(); sscanf(l, "outs %d", &t.nout); l = nextline(); char *p = l; for (int i = 0; i < t.nout; i++) t.out[i] = (int)strtol(p, &p, 10);
  t.code = mk_bytes(cd, 12 * nc); t.ks = mk_floats(ks, 2 * nk); return t;
}
int main(int argc, char **argv) {
  if (argc < 5) die("usage: verify_lean PROBLEM5 TABLE TREES ROOTS.f64 [--limit N] [--first K]");
  long LIM = 1L << 60, FIRST = 0; for (int i = 5; i < argc; i++) { if (!strcmp(argv[i], "--limit")) LIM = atol(argv[++i]); else if (!strcmp(argv[i], "--first")) FIRST = atol(argv[++i]); }
  lean_initialize_runtime_module();
  long n; LP = slurp(argv[1], &n); char *l;
  nextline(); nextline(); int D; l = nextline(); sscanf(l, "d %d", &D); l = nextline(); uint32_t AUTOF = 0; if (!strcmp(l, "auto 1")) { AUTOF = 1; l = nextline(); }   /* [D4] */
  l = nextline(); int nw; sscanf(l, "weights %d", &nw);
  uint32_t wk[32], wg[32]; double wv[32];
  for (int i = 0; i < nw; i++) { char a[40], b[40]; l = nextline(); if (l[0] == 'c') { sscanf(l, "c %39s", a); wk[i] = 0; wg[i] = 0; wv[i] = hexdb(a); } else { unsigned g; sscanf(l, "sinmax %u %39s", &g, b); wk[i] = 1; wg[i] = g; wv[i] = hexdb(b); } }
  for (int i = 0; i < D; i++) nextline();    /* box lines (the roots file gives the boxes) */
  l = nextline(); int NA; sscanf(l, "atoms %d", &NA);
  lean_object *codes = lean_alloc_array(NA, NA), *kss = lean_alloc_array(NA, NA), *outss = lean_alloc_array(NA, NA), *condss = lean_alloc_array(NA, NA);
  uint32_t *PM = calloc(5 * NA, 4);
  for (int a = 0; a < NA; a++) {
    char g[8], c[40]; l = nextline(); sscanf(l, "goal %7s %39s", g, c); uint64_t cb = strtoull(c, NULL, 16);
    PM[5*a] = !strcmp(g, "le"); PM[5*a+1] = (uint32_t)cb; PM[5*a+2] = (uint32_t)(cb >> 32); PM[5*a+3] = 0; PM[5*a+4] = 0;
    nextline(); tp_t t = read_tape(); nextline(); nextline();
    uint32_t *o = malloc(4 * (D + 1)); for (int j = 0; j <= D; j++) o[j] = t.out[0];
    lean_array_set_core(codes, a, t.code); lean_array_set_core(kss, a, t.ks); lean_array_set_core(outss, a, mk_bytes(o, 4 * (D + 1))); lean_array_set_core(condss, a, mk_bytes(o, 0));
  }
  lean_object *meta = mk_bytes(PM, 20 * NA);
  l = nextline(); int NTBL; sscanf(l, "tables %d", &NTBL);
  uint32_t tn[4][2]; double th[4][5]; 
  for (int b = 0; b < NTBL; b++) { char h[80], a[40], bb[40], c[40], d2[40], z[40]; int num, den; l = nextline();
    sscanf(l, "table %79s %u %u %d %d %39s %39s %39s %39s %39s", h, &tn[b][0], &tn[b][1], &num, &den, a, bb, c, d2, z);
    th[b][0] = hexdb(a); th[b][1] = hexdb(bb); th[b][2] = hexdb(c); th[b][3] = hexdb(d2); th[b][4] = hexdb(z); }
  l = nextline(); int NT; sscanf(l, "tabatoms %d", &NT);
  lean_object *tc[64], *tk[64]; uint32_t tm[64][10];
  for (int t = 0; t < NT; t++) { l = nextline(); unsigned ti; sscanf(l, "tab %u", &ti); tp_t T = read_tape(); tc[t] = T.code; tk[t] = T.ks;
    for (int e = 0; e < 7; e++) tm[t][e] = T.out[e]; tm[t][7] = ti; l = nextline(); char a0[8], a1[8]; sscanf(l, "axes %7s %7s", a0, a1); tm[t][8] = !strcmp(a0, "arg"); tm[t][9] = !strcmp(a1, "arg"); }
  l = nextline(); int NF; sscanf(l, "fams %d", &NF);
  lean_object *fc[128], *fk[128]; uint32_t fm[8][4], fam_a[128][4]; int nfa = 0; double *frows[8]; int fK[8], fC[8];
  for (int f = 0; f < NF; f++) { int c, K, r; l = nextline(); sscanf(l, "fam %d %d %d", &c, &K, &r); fC[f] = c; fK[f] = K; fm[f][0] = c; fm[f][1] = K; fm[f][2] = nfa; fm[f][3] = r;
    for (int j = 0; j < r; j++) { char g[8], cc[40]; l = nextline(); sscanf(l, "goal %7s %39s", g, cc); uint64_t cb = strtoull(cc, NULL, 16); nextline(); tp_t T = read_tape(); nextline(); nextline();
      fc[nfa] = T.code; fk[nfa] = T.ks; fam_a[nfa][0] = T.out[0]; fam_a[nfa][1] = !strcmp(g, "le"); fam_a[nfa][2] = (uint32_t)cb; fam_a[nfa][3] = (uint32_t)(cb >> 32); nfa++; }
    frows[f] = malloc(sizeof(double) * 2 * c * K);
    for (int k = 0; k < K; k++) { l = nextline(); char *p = l; for (int u = 0; u < 2 * c; u++) { while (*p == ' ') p++; char h[17]; memcpy(h, p, 16); h[16] = 0; frows[f][(size_t)k * 2 * c + u] = hexdb(h); p += 16; } } }
  /* xmeta / xf / xcodes / xks */
  size_t nm = 8 + 2 * nw + 10 * NT + 2 * NTBL + 4 * NF + 4 * nfa; uint32_t *XM = calloc(nm, 4); size_t p = 0;
  XM[p++] = D; XM[p++] = 2; XM[p++] = NT; XM[p++] = NTBL; XM[p++] = NF; XM[p++] = nfa; XM[p++] = nw; XM[p++] = AUTOF;
  for (int i = 0; i < nw; i++) { XM[p++] = wk[i]; XM[p++] = wg[i]; }
  for (int t = 0; t < NT; t++) for (int e = 0; e < 10; e++) XM[p++] = tm[t][e];
  for (int b = 0; b < NTBL; b++) { XM[p++] = tn[b][0]; XM[p++] = tn[b][1]; }
  for (int f = 0; f < NF; f++) for (int e = 0; e < 4; e++) XM[p++] = fm[f][e];
  for (int a = 0; a < nfa; a++) for (int e = 0; e < 4; e++) XM[p++] = fam_a[a][e];
  size_t nxf = nw + 5 * NTBL; for (int f = 0; f < NF; f++) nxf += 2 * (size_t)fC[f] * fK[f];
  double *XF = malloc(8 * nxf); size_t q = 0; for (int i = 0; i < nw; i++) XF[q++] = wv[i];
  for (int b = 0; b < NTBL; b++) for (int e = 0; e < 5; e++) XF[q++] = th[b][e];
  for (int f = 0; f < NF; f++) { memcpy(XF + q, frows[f], 8 * 2 * (size_t)fC[f] * fK[f]); q += 2 * (size_t)fC[f] * fK[f]; }
  lean_object *xcodes = lean_alloc_array(NT + nfa, NT + nfa), *xks = lean_alloc_array(NT + nfa, NT + nfa);
  for (int t = 0; t < NT; t++) { lean_array_set_core(xcodes, t, tc[t]); lean_array_set_core(xks, t, tk[t]); }
  for (int a = 0; a < nfa; a++) { lean_array_set_core(xcodes, NT + a, fc[a]); lean_array_set_core(xks, NT + a, fk[a]); }
  /* table literal */
  long tn_; char *tf = slurp(argv[2], &tn_); char *Lbuf = malloc((size_t)tn[0][0] * tn[0][1] * 16 + 1); size_t Lp = 0;
  for (char *s = tf; s && *s; ) { char *e = strchr(s, '\n'); if (!e) e = s + strlen(s); if (s[0] == 'L' && s[1] == ' ') { memcpy(Lbuf + Lp, s + 2, e - s - 2); Lp += e - s - 2; } s = *e ? e + 1 : e; }
  if (Lp != (size_t)tn[0][0] * tn[0][1] * 16) die("table literal size"); Lbuf[Lp] = 0;
  lean_object *Ls = lean_alloc_array(NTBL, NTBL); lean_array_set_core(Ls, 0, lean_mk_string(Lbuf));
  lean_object *fns = lean_alloc_array(16, 16); for (int i = 0; i < 16; i++) lean_array_set_core(fns, i, lean_box(0));
  lean_array_set_core(fns, 2, lean_alloc_closure((void *)fn_sin, 1, 0)); lean_array_set_core(fns, 3, lean_alloc_closure((void *)fn_cos, 1, 0)); lean_array_set_core(fns, 12, lean_alloc_closure((void *)fn_acos, 1, 0));
  lean_object *xmeta = mk_bytes(XM, 4 * nm), *xf = mk_floats(XF, nxf), *qk = mk_floats(NULL, 0);
  /* roots and trees */
  long rn; double *RT = (double *)slurp(argv[4], &rn); FILE *tfp = fopen(argv[3], "r"); if (!tfp) die("trees");
  static char line[1 << 26]; long tested = 0, passed = 0, idx = 0; double secs = 0;
  while (fgets(line, sizeof line, tfp)) {
    char *hx = strstr(line, " hex "); if (!hx) continue; hx += 5; char *nl = strchr(hx, '\n'); if (nl) *nl = 0;
    long root, depth, ok; char *s;
    if (!(s = strstr(line, " root "))) continue; root = atol(s + 6); if (!(s = strstr(line, " depth "))) continue; depth = atol(s + 7); if (!(s = strstr(line, " ok "))) continue; ok = atol(s + 4);
    if (!ok) continue; if (idx++ < FIRST) continue; if (tested >= LIM) break;
    lean_object *box = mk_floats(RT + (size_t)root * 2 * D, 2 * D), *hexo = lean_mk_string(hx);
    struct timespec a, b; clock_gettime(CLOCK_MONOTONIC, &a);
    uint8_t r = rfg_check_x(codes, kss, outss, condss, meta, qk, xcodes, xks, xmeta, xf, Ls, (uint32_t)depth, hexo, box, fns, lean_box(0));
    clock_gettime(CLOCK_MONOTONIC, &b); secs += (b.tv_sec - a.tv_sec) + 1e-9 * (b.tv_nsec - a.tv_nsec);
    tested++; passed += r; if (!r) printf("FAIL root %ld depth %ld\n", root, depth);
    lean_dec(box); lean_dec(hexo);
  }
  printf("lean rfg_check_x: %ld trees, %ld accepted, %ld rejected, %.1f s\n", tested, passed, tested - passed, secs);
  return passed == tested ? 0 : 1;
}
