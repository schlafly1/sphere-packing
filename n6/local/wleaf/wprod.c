/* wprod.c - N=6 local collar: producer of extended format-5 trees (docs/wleaf.md) from local25's certificate, and a
   driver for lean's C checker rfg_check_w (realfp wip-wleaf 3507a00, RealFPMathlib/c/grid_w.c, unmodified, included).

   usage: wprod PROBLEM TASKDIR OUTDIR TASK... [--tau T] [--fdepth N] [--checkonly]
   For each task t: reads TASKDIR/tNNNNN.bin (export_tasks.py), builds the tree, writes OUTDIR/tNNNNN.hex and a JSON
   line OUTDIR/tNNNNN.json, then checks the hex with rfg_check_w on the task's root box (l0 = 0). Resumable: a task with
   an existing .json is skipped (--checkonly re-runs only the check of an existing .hex).

   The producer evaluates every candidate leaf with the checker's own static leaf routines (conj_ok, guard_ok,
   w_core) on its own state, so a produced leaf passes in the check unless a bug in this file assembles the bits
   differently. The final verdict is always the separate rfg_check_w call. Lean closures (sin/cos slow path) are
   stand-ins: the exact 'avoids' decision in 113-bit quad arithmetic, as in producer/src/verify_lean.c. */
#include "grid_w.c"
#include <quadmath.h>
#include <stdio.h>
#include <sys/stat.h>
extern void lean_initialize_runtime_module(void);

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

static void die(const char *m) { fprintf(stderr, "wprod: %s\n", m); exit(2); }
static char *slurp(const char *fn, long *n) { FILE *f = fopen(fn, "rb"); if (!f) die(fn); fseek(f, 0, SEEK_END); *n = ftell(f); fseek(f, 0, SEEK_SET); char *b = malloc(*n + 1); if (fread(b, 1, *n, f) != (size_t)*n) die("read"); b[*n] = 0; fclose(f); return b; }
static char *LP;
static char *nextline(void) { if (!*LP) die("unexpected end of problem"); char *s = LP; char *e = strchr(LP, '\n'); if (e) { *e = 0; LP = e + 1; } else LP += strlen(LP); return s; }
static double hexdb(const char *h) { uint64_t u = strtoull(h, NULL, 16); double x; memcpy(&x, &u, 8); return x; }
static lean_object *mk_bytes(const void *p, size_t n) { lean_object *o = lean_alloc_sarray(1, n, n); if (n) memcpy(lean_sarray_cptr(o), p, n); return o; }
static lean_object *mk_floats(const double *p, size_t n) { lean_object *o = lean_alloc_sarray(8, n, n); if (n) memcpy(lean_sarray_cptr(o), p, 8 * n); return o; }

/* ------------------------------------------------------------------ problem */
typedef struct { int upper, ord, ne; uint64_t cb; uint32_t *code; int ncode; double *ks; int nk; uint32_t *outs; int nouts; uint32_t *conds; int ncond; } patom_t;
static int D, DS, NSLOT, NCOMP, NA;
static uint32_t SLOT[1024][3];
static patom_t *CA;                     /* C atoms: slots then components */
static iv PBOX[RFG_MAXD];
static lean_object *Lcodes, *Lkss, *Louts, *Lconds, *Lmeta, *Lqk, *Lxcodes, *Lxks, *Lxmeta, *Lxf, *LLs, *Lwmeta, *Lfns;

static void read_block(patom_t *A) {
  char g[8], c[40]; char *l = nextline();
  if (sscanf(l, "goal %7s %39s", g, c) != 2) die("goal");
  A->upper = !strcmp(g, "le"); A->cb = strtoull(c, NULL, 16);
  l = nextline(); if (sscanf(l, "ord %d", &A->ord) != 1) die("ord");
  l = nextline(); if (sscanf(l, "consts %d", &A->nk) != 1) die("consts");
  A->ks = malloc(sizeof(double) * 2 * (A->nk + 1));
  for (int i = 0; i < A->nk; i++) { char a[40], b[40]; l = nextline(); sscanf(l, "%39s %39s", a, b); A->ks[2*i] = hexdb(a); A->ks[2*i+1] = hexdb(b); }
  l = nextline(); if (sscanf(l, "tape %d", &A->ncode) != 1) die("tape");
  A->code = malloc(12 * (size_t)A->ncode);
  for (int i = 0; i < A->ncode; i++) { unsigned o, a, b; l = nextline(); if (sscanf(l, "%u %u %u", &o, &a, &b) != 3) die("ins"); A->code[3*i] = o; A->code[3*i+1] = a; A->code[3*i+2] = b; }
  l = nextline(); if (sscanf(l, "outs %d", &A->nouts) != 1) die("outs");
  A->outs = malloc(4 * (size_t)A->nouts); l = nextline(); char *p = l;
  for (int i = 0; i < A->nouts; i++) A->outs[i] = (uint32_t)strtoul(p, &p, 10);
  l = nextline(); if (sscanf(l, "econds %d", &A->ne) != 1) die("econds");
  l = nextline(); if (sscanf(l, "conds %d", &A->ncond) != 1) die("conds");
  A->conds = malloc(8 * (size_t)(A->ncond + 1));
  for (int i = 0; i < A->ncond; i++) { unsigned k, r; l = nextline(); sscanf(l, "%u %u", &k, &r); A->conds[2*i] = k; A->conds[2*i+1] = r; }
}

static void load_problem(const char *fn) {
  long n; LP = slurp(fn, &n); char *l;
  if (strcmp(nextline(), "realfp-grid-problem 5") || strcmp(nextline(), "draft 1")) die("header");
  l = nextline(); sscanf(l, "d %d", &D); DS = D;
  l = nextline(); if (!strncmp(l, "split ", 6)) { sscanf(l, "split %d", &DS); l = nextline(); }
  if (strcmp(l, "wleaf 1")) die("expected wleaf 1"); l = nextline();
  if (strcmp(l, "xcut 1")) die("expected xcut 1"); l = nextline();
  if (strcmp(l, "splitrule widest")) die("expected splitrule widest");
  for (int i = 0; i < D; i++) { char a[40], b[40]; l = nextline(); sscanf(l, "box %39s %39s", a, b); PBOX[i].lo = hexdb(a); PBOX[i].hi = hexdb(b); }
  l = nextline(); sscanf(l, "atoms %d", &NSLOT);
  patom_t *comps = calloc(4096, sizeof(patom_t)); NCOMP = 0;
  for (int s = 0; s < NSLOT; s++) {
    if (!strncmp(LP, "conj ", 5)) {
      int r; l = nextline(); sscanf(l, "conj %d", &r);
      SLOT[s][0] = 1; SLOT[s][1] = NCOMP; SLOT[s][2] = r;
      for (int i = 0; i < r; i++) read_block(&comps[NCOMP++]);
    } else die("single atoms not used by this problem");
  }
  if (strcmp(nextline(), "tables 0") || strcmp(nextline(), "tabatoms 0") || strcmp(nextline(), "fams 0") || strcmp(nextline(), "end")) die("trailer");
  NA = NSLOT + NCOMP; CA = calloc(NA, sizeof(patom_t));
  for (int s = 0; s < NSLOT; s++) {            /* slotDummy: e = rat 0, upper, c = -1, ord 0 */
    patom_t *A = &CA[s]; A->upper = 1; double m1 = -1.0; memcpy(&A->cb, &m1, 8); A->ord = 0; A->ne = 0;
    A->ncode = 1; A->code = calloc(3, 4); A->code[0] = 1; A->nk = 1; A->ks = calloc(2, 8);
    A->nouts = D + 1; A->outs = calloc(D + 1, 4); A->ncond = 0; A->conds = NULL;
  }
  for (int i = 0; i < NCOMP; i++) CA[NSLOT + i] = comps[i];
  /* Lean objects (wData) */
  Lcodes = lean_alloc_array(NA, NA); Lkss = lean_alloc_array(NA, NA); Louts = lean_alloc_array(NA, NA); Lconds = lean_alloc_array(NA, NA);
  uint32_t *PM = calloc(5 * NA, 4);
  for (int a = 0; a < NA; a++) {
    patom_t *A = &CA[a];
    lean_array_set_core(Lcodes, a, mk_bytes(A->code, 12 * (size_t)A->ncode));
    lean_array_set_core(Lkss, a, mk_floats(A->ks, 2 * (size_t)A->nk));
    lean_array_set_core(Louts, a, mk_bytes(A->outs, 4 * (size_t)A->nouts));
    lean_array_set_core(Lconds, a, mk_bytes(A->conds, 8 * (size_t)A->ncond));
    PM[5*a] = A->upper; PM[5*a+1] = (uint32_t)A->cb; PM[5*a+2] = (uint32_t)(A->cb >> 32); PM[5*a+3] = A->ne; PM[5*a+4] = A->ord;
  }
  Lmeta = mk_bytes(PM, 20 * (size_t)NA);
  double q2[6] = {0, 0, 2, 2, 0.5, 0.5}; Lqk = mk_floats(q2, 6);
  Lxcodes = lean_alloc_array(0, 0); Lxks = lean_alloc_array(0, 0); LLs = lean_alloc_array(0, 0);
  uint32_t xm[8] = {(uint32_t)D, 1, 0, 0, 0, 0, 0, 0}; Lxmeta = mk_bytes(xm, 32); Lxf = mk_floats(NULL, 0);
  size_t nw = 7 + 3 * (size_t)NSLOT + 4 * (size_t)NA; uint32_t *WM = calloc(nw, 4);
  WM[0] = DS; WM[1] = 1; WM[2] = 1; WM[3] = NSLOT; WM[4] = NA; WM[5] = 0; WM[6] = 0;     /* zeroAtom.cb = bits 0 */
  for (int s = 0; s < NSLOT; s++) for (int e = 0; e < 3; e++) WM[7 + 3*s + e] = SLOT[s][e];
  for (int a = 0; a < NA; a++) { uint32_t *q = WM + 7 + 3 * NSLOT + 4 * a; q[0] = q[2] = (uint32_t)CA[a].cb; q[1] = q[3] = (uint32_t)(CA[a].cb >> 32); }
  Lwmeta = mk_bytes(WM, 4 * nw);
  Lfns = lean_alloc_array(16, 16); for (int i = 0; i < 16; i++) lean_array_set_core(Lfns, i, lean_box(0));
  lean_array_set_core(Lfns, 2, lean_alloc_closure((void *)fn_sin, 1, 0)); lean_array_set_core(Lfns, 3, lean_alloc_closure((void *)fn_cos, 1, 0));
}

static int lean_check(const char *hex, const iv *box, uint32_t l0) {
  double bx[2 * RFG_MAXD]; for (int i = 0; i < D; i++) { bx[2*i] = box[i].lo; bx[2*i+1] = box[i].hi; }
  lean_object *b = mk_floats(bx, 2 * D), *h = lean_mk_string(hex);
  uint8_t r = rfg_check_w(Lcodes, Lkss, Louts, Lconds, Lmeta, Lqk, Lxcodes, Lxks, Lxmeta, Lxf, LLs, Lwmeta, l0, h, b, Lfns, lean_box(0));
  lean_dec(b); lean_dec(h); return r;
}

/* ------------------------------------------------------------------ producer state (mirrors rfg_check_w's setup) */
static xctx_t PX; static wctx_t PW; static st_t PS; static struct atom_s *PA;
static void pinit(void) {
  memset(&PX, 0, sizeof PX); PX.d = DS; PX.sr = 1; PX.wt = wOf(0); PX.wf = wOf(0);
  const uint32_t *WM = (const uint32_t *)lean_sarray_cptr(Lwmeta);
  PW.X = &PX; PW.ds = DS; PW.wleaf = 1; PW.xcut = 1; PW.nslots = NSLOT; PW.natoms = NA; PW.zc = 0;
  PW.slot = WM + 7; PW.cm = WM + 7 + 3 * (size_t)NSLOT;
  PA = calloc(NA, sizeof(struct atom_s)); uint32_t nreg = 1;
  for (int a = 0; a < NA; a++) {
    patom_t *A = &CA[a]; struct atom_s *Y = &PA[a];
    Y->code = A->code; Y->n = A->ncode; Y->k = A->ks; Y->nk = A->nk; Y->outs = A->outs; Y->conds = A->conds;
    Y->ncondAll = A->ncond; Y->ncond = A->ne; Y->upper = A->upper; Y->c = A->cb; Y->ord = A->ord;
    if (A->ord < 2 && A->ne != A->ncond) die("ncond");
    if ((size_t)A->nouts != (A->ord >= 2 ? 1 + (size_t)D + (size_t)D * D : (size_t)D + 1)) die("nouts");
    if (Y->n > nreg) nreg = Y->n;
    if (!cen_lists(Y, D)) die("cen_lists");
  }
  memset(&PS, 0, offsetof(st_t, env)); PS.fmt2 = 1; PS.qk = lean_float_array_cptr(Lqk);
  PS.atoms = PA; PS.natoms = NA; PS.nreg = nreg; PS.reg = malloc(sizeof(iv) * nreg);
  PS.wk = wOf(NSLOT); PS.wd = wOf(DS); PS.fns = Lfns; PS.atan2fn = lean_box(0); PS.d = D; PS.ds = DS; PS.sr = 1;
}

/* ------------------------------------------------------------------ bits */
typedef struct { uint8_t *b; size_t n, cap; } bits_t;
static void bput(bits_t *B, int v) { if (B->n == B->cap) { B->cap = B->cap ? 2 * B->cap : 256; B->b = realloc(B->b, B->cap); } B->b[B->n++] = (uint8_t)(v != 0); }
static void bputn(bits_t *B, uint64_t v, int w) { for (int i = w - 1; i >= 0; i--) bput(B, (v >> i) & 1); }
static void bcat(bits_t *B, const bits_t *S) { for (size_t i = 0; i < S->n; i++) bput(B, S->b[i]); }
static char *tohex(const bits_t *B) {
  size_t nc = (B->n + 3) / 4; char *s = malloc(nc + 1);
  for (size_t c = 0; c < nc; c++) { int v = 0; for (int k = 0; k < 4; k++) { size_t i = 4 * c + k; v = 2 * v + (i < B->n ? B->b[i] : 0); } s[c] = "0123456789abcdef"[v]; }
  s[nc] = 0; return s;
}

/* ------------------------------------------------------------------ leaves */
#define HSLOT 90
static int slot_of(int i, int p, int j) { return ((i * 5 + (j < i ? j : j - 1)) * 3 + p); }
typedef struct { int type; int j, k; int o, M; int js[32], ss[32], es[32], ms[32]; } leaf_t;   /* type 0 conj, 1 wleaf */
static long NTEST, NTEST_OK;
static int leaf_test(const leaf_t *L, const iv *X) {
  memcpy(PS.env, X, sizeof(iv) * D); NTEST++;
  int ok;
  if (L->type == 0) ok = conj_ok(&PW, &PS, L->j, L->k);
  else {
    uint32_t aidx[32]; double sw[32];
    for (int m = 0; m < L->M; m++) { aidx[m] = w_atom(&PW, L->js[m], L->ss[m]); double w = ldexp((double)L->ms[m], -L->es[m]); sw[m] = PA[aidx[m]].upper ? w : -w; }
    ok = 1;
    for (int m = 0; m < L->M && ok; m++) {
      const uint32_t *q = PW.slot + 3 * L->js[m];
      if (!q[0]) continue;
      for (uint32_t i = 0; i < q[2] && ok; i++) if ((int)i != L->ss[m] && !guard_ok(&PS, PW.nslots + q[1] + i)) ok = 0;
    }
    if (ok) ok = w_core(&PW, &PS, L->o, (uint32_t)L->M, aidx, sw);
  }
  NTEST_OK += ok; return ok;
}
static void leaf_bits(bits_t *B, const leaf_t *L) {
  int wk = wOf(NSLOT);
  if (L->type == 0) { bput(B, 0); bputn(B, L->k == 0 ? 0 : L->k == 1 ? 1 : 2, 2); bputn(B, L->j, wk); return; }
  bput(B, 0); bput(B, 1); bput(B, 1); bput(B, 1); bput(B, 1); bput(B, 0); bput(B, 1); bput(B, L->o);
  bputn(B, L->M - 1, 5);
  for (int m = 0; m < L->M; m++) { bputn(B, L->js[m], wk); bputn(B, L->ss[m], wOf(SLOT[L->js[m]][2])); bputn(B, L->es[m], 6); bputn(B, L->ms[m], 16); }
}
static leaf_t mk_conj(int j, int k) { leaf_t L; memset(&L, 0, sizeof L); L.type = 0; L.j = j; L.k = k; return L; }
static leaf_t mk_edge(int i, int p, int j, int a, int o) { leaf_t L; memset(&L, 0, sizeof L); L.type = 1; L.o = o; L.M = 1; L.js[0] = slot_of(i, p, j); L.ss[0] = a; L.es[0] = 0; L.ms[0] = 1; return L; }

static long ST_MIDCUT;
static uint32_t widest(const iv *X) { uint32_t b = 0; double bw = -1; for (uint32_t i = 0; i < (uint32_t)DS; i++) { double w = X[i].hi - X[i].lo; if (w > bw) { bw = w; b = i; } } return b; }
static void cut_bits(bits_t *B, int v, double p, const iv *X) {
  bput(B, 0); bputn(B, 0x1f, 5); bputn(B, v, wOf(DS));
  double m = midF(X[v].lo, X[v].hi);
  if (p == m) { bputn(B, 1, 2); ST_MIDCUT++; return; }
  uint64_t u; memcpy(&u, &p, 8); bputn(B, 3, 2); bput(B, 1); bputn(B, u, 64);
}

/* ------------------------------------------------------------------ task tree */
typedef struct { double lo[15], hi[15], clo[15], chi[15]; int parent, kind, nt; signed char ti[16], tp[16], tj[16], ta[16]; double tw[16]; int c0, c1; } node_t;
static node_t *NN; static int NNODE;
static void load_task(const char *fn) {
  long n; char *b = slurp(fn, &n), *p = b;
  memcpy(&NNODE, p, 4); p += 4; NN = calloc(NNODE, sizeof(node_t));
  for (int k = 0; k < NNODE; k++) {
    node_t *N = &NN[k]; double t[60]; memcpy(t, p, 480); p += 480;
    memcpy(N->lo, t, 120); memcpy(N->hi, t + 15, 120); memcpy(N->clo, t + 30, 120); memcpy(N->chi, t + 45, 120);
    int h[3]; memcpy(h, p, 12); p += 12; N->parent = h[0]; N->kind = h[1]; N->nt = h[2];
    if (N->nt > 16) die("nt");
    for (int m = 0; m < N->nt; m++) { N->ti[m] = p[0]; N->tp[m] = p[1]; N->tj[m] = p[2]; N->ta[m] = p[3]; memcpy(&N->tw[m], p + 4, 8); p += 12; }
    N->c0 = N->c1 = -1;
  }
  for (int k = 0; k < NNODE; k++) { int q = NN[k].parent; if (q < 0) continue; if (NN[q].c0 < 0) NN[q].c0 = k; else if (NN[q].c1 < 0) NN[q].c1 = k; else die("3 children"); }
  free(b);
}

/* candidate edges for slabs and fallback: the node's own terms, then the subtree's leaf terms (BFS, capped) */
#define MAXC 96
typedef struct { int n; signed char e[MAXC][4]; } cand_t;
static void cand_add(cand_t *C, int i, int p, int j, int a) {
  for (int k = 0; k < C->n; k++) if (C->e[k][0] == i && C->e[k][1] == p && C->e[k][2] == j && C->e[k][3] == a) return;
  if (C->n < MAXC) { C->e[C->n][0] = i; C->e[C->n][1] = p; C->e[C->n][2] = j; C->e[C->n][3] = a; C->n++; }
}
static void cands(int n0, cand_t *C) {
  C->n = 0; int q[512], h = 0, t = 0; q[t++] = n0;
  while (h < t && C->n < MAXC) {
    node_t *N = &NN[q[h++]];
    for (int m = 0; m < N->nt; m++) {
      if (N->ta[m] >= 0) cand_add(C, N->ti[m], N->tp[m], N->tj[m], N->ta[m]);
      else for (int a = 0; a < 3; a++) cand_add(C, N->ti[m], N->tp[m], N->tj[m], a);
    }
    if (N->c0 >= 0 && t < 510) q[t++] = N->c0;
    if (N->c1 >= 0 && t < 510) q[t++] = N->c1;
  }
}

/* the node's own leaf candidates, in order */
static int own_leaves(const node_t *N, leaf_t *out) {
  int k = 0;
  if (N->kind == 1) { out[k++] = mk_conj(HSLOT, 0); return k; }
  if (N->kind == 2) { int j = slot_of(N->ti[0], N->tp[0], N->tj[0]); out[k++] = mk_conj(j, 1); out[k++] = mk_conj(j, 2); out[k++] = mk_conj(j, 0); return k; }
  if (N->kind == 3 || N->kind == 4) {
    out[k++] = mk_edge(N->ti[0], N->tp[0], N->tj[0], N->ta[0], 1); out[k++] = mk_edge(N->ti[0], N->tp[0], N->tj[0], N->ta[0], 0);
    out[k++] = mk_conj(slot_of(N->ti[0], N->tp[0], N->tj[0]), 1); return k;
  }
  if (N->kind == 5) {
    double wmax = 0; for (int m = 0; m < N->nt; m++) if (N->tw[m] > wmax) wmax = N->tw[m];
    int e = (int)floor(log2(65535.0 / wmax)); if (e > 63) e = 63; if (e < 0) e = 0;
    while (e > 0 && nearbyint(ldexp(wmax, e)) > 65535) e--;
    leaf_t L; memset(&L, 0, sizeof L); L.type = 1; L.M = N->nt;
    for (int m = 0; m < N->nt; m++) {
      L.js[m] = slot_of(N->ti[m], N->tp[m], N->tj[m]); L.ss[m] = N->ta[m]; L.es[m] = e;
      double mm = nearbyint(ldexp(N->tw[m], e)); L.ms[m] = mm < 1 ? 1 : (int)mm;
    }
    L.o = 1; out[k++] = L; L.o = 0; out[k++] = L; return k;
  }
  return 0;
}

static long ST_CUT_SLAB, ST_CUT_SPLIT, ST_LEAF_OWN, ST_LEAF_FB, ST_SPLIT_FB, ST_SLAB_FAIL, ST_FAILS, ST_LEAF_SPLITNODE;
static double TAU = 0.0; static int FDEPTH = 14, NPASS = 6, NPART = 3, SLABSEARCH = 10; static long ST_SLAB_SEARCH;
static leaf_t MTF[64]; static int NMTF;           /* move-to-front cache of slab leaves */

static int find_slab_leaf(const iv *X, const cand_t *C, leaf_t *out) {
  for (int k = 0; k < NMTF; k++) if (leaf_test(&MTF[k], X)) {
    leaf_t L = MTF[k]; memmove(MTF + 1, MTF, sizeof(leaf_t) * k); MTF[0] = L; *out = L; return 1; }
  for (int c = 0; c < C->n; c++) {
    leaf_t L = mk_edge(C->e[c][0], C->e[c][1], C->e[c][2], C->e[c][3], 1);
    int in = 0; for (int k = 0; k < NMTF; k++) if (!memcmp(&MTF[k], &L, sizeof L)) in = 1;
    if (in) continue;
    if (leaf_test(&L, X)) {
      if (NMTF < 64) NMTF++;
      memmove(MTF + 1, MTF, sizeof(leaf_t) * (NMTF - 1)); MTF[0] = L; *out = L; return 1;
    }
  }
  return 0;
}

/* slots whose three components are negative at the centre point of X (value registers only), most negative first */
static int ACTIVE = 24;
/* edges (slot, a) whose other two components are negative at the centre of X, as local25's FBBT constraints
   (cnt == 1 edges); the most negative second-largest component first */
static void add_active(const iv *X, cand_t *C) {
  if (ACTIVE <= 0) return;
  iv P[RFG_MAXD];
  for (int k = 0; k < D; k++) { double m = (X[k].lo < X[k].hi) ? midF(X[k].lo, X[k].hi) : X[k].lo; P[k].lo = P[k].hi = m; }
  memcpy(PS.env, P, sizeof(iv) * D);
  int sl[128], aa[128], n = 0; double key[128];
  for (int s = 0; s < NSLOT; s++) {
    if (s == HSLOT) continue;
    const uint32_t *q = PW.slot + 3 * s; if (q[2] != 3) continue;
    double v[3]; int ok = 1;
    for (uint32_t i = 0; i < 3; i++) { sel_atom(&PS, PW.nslots + q[1] + i); if (!eval_tape(&PS, PS.outs[0])) { ok = 0; break; } v[i] = PS.reg[PS.outs[0]].hi; }
    if (!ok) continue;
    int a = 0; for (int i = 1; i < 3; i++) if (v[i] > v[a]) a = i;
    double sec = -1e300; for (int i = 0; i < 3; i++) if (i != a && v[i] > sec) sec = v[i];
    if (!(sec < 0)) continue;
    int k = n++; while (k > 0 && key[k - 1] > sec) { sl[k] = sl[k - 1]; aa[k] = aa[k - 1]; key[k] = key[k - 1]; k--; } sl[k] = s; aa[k] = a; key[k] = sec;
  }
  for (int t = 0; t < n && t < ACTIVE; t++) {
    int s = sl[t], p = s % 3, r = s / 3, i = r / 5, jj = r % 5, j = jj < i ? jj : jj + 1;
    cand_add(C, i, p, j, aa[t]);
  }
}
static int vin_center_slots(const iv *X, int *out) {
  iv P[RFG_MAXD]; double key[128];
  for (int k = 0; k < D; k++) { double m = (X[k].lo < X[k].hi) ? midF(X[k].lo, X[k].hi) : X[k].lo; P[k].lo = P[k].hi = m; }
  memcpy(PS.env, P, sizeof(iv) * D);
  int n = 0;
  for (int s = 0; s < NSLOT; s++) {
    if (s == HSLOT) continue;
    const uint32_t *q = PW.slot + 3 * s; double mx = -1e300; int all = 1;
    for (uint32_t i = 0; i < q[2]; i++) {
      sel_atom(&PS, PW.nslots + q[1] + i);
      if (!eval_tape(&PS, PS.outs[0])) { all = 0; break; }
      iv v = PS.reg[PS.outs[0]];
      if (!(v.hi < 0)) { all = 0; break; }
      if (v.hi > mx) mx = v.hi;
    }
    if (all) { int k = n++; while (k > 0 && key[k - 1] > mx) { out[k] = out[k - 1]; key[k] = key[k - 1]; k--; } out[k] = s; key[k] = mx; }
  }
  return n;
}
static long ST_LEAF_VC;
static int try_vin_center(bits_t *B, const iv *X) {
  int sl[128]; int n = vin_center_slots(X, sl);
  for (int t = 0; t < n && t < 6; t++) for (int k = 1; k <= 2; k++) {
    leaf_t L = mk_conj(sl[t], k); if (leaf_test(&L, X)) { leaf_bits(B, &L); ST_LEAF_VC++; return 1; } }
  return 0;
}
/* pure search: H leaf, centre-filtered vin leaves, else a plain split (checker's rule) */
static long ST_SEARCH_SPLIT;
static int search(bits_t *B, const iv *X, uint32_t l, int depth) {
  { leaf_t L = mk_conj(HSLOT, 0); if (leaf_test(&L, X)) { leaf_bits(B, &L); ST_LEAF_FB++; return 1; } }
  if (try_vin_center(B, X)) return 1;
  if (depth == 0) return 0;
  uint32_t v = widest(X); double m = midF(X[v].lo, X[v].hi);
  if (!(X[v].lo < m && m < X[v].hi)) return 0;
  cut_bits(B, v, m, X); ST_SEARCH_SPLIT++;
  iv Y[RFG_MAXD]; memcpy(Y, X, sizeof(iv) * D); Y[v].hi = m;
  if (!search(B, Y, l + 1, depth - 1)) return 0;
  memcpy(Y, X, sizeof(iv) * D); Y[v].lo = m;
  return search(B, Y, l + 1, depth - 1);
}

/* fallback: plain splits (checker's split rule) below box X at level l */
static int fallback(bits_t *B, const iv *X, uint32_t l, const leaf_t *own, int nown, const cand_t *C, int depth) {
  for (int k = 0; k < nown; k++) if (leaf_test(&own[k], X)) { leaf_bits(B, &own[k]); ST_LEAF_FB++; return 1; }
  for (int c = 0; c < C->n; c++) { leaf_t L = mk_edge(C->e[c][0], C->e[c][1], C->e[c][2], C->e[c][3], 1); if (leaf_test(&L, X)) { leaf_bits(B, &L); ST_LEAF_FB++; return 1; } }
  for (int c = 0; c < C->n; c++) { leaf_t L = mk_conj(slot_of(C->e[c][0], C->e[c][1], C->e[c][2]), 1); if (leaf_test(&L, X)) { leaf_bits(B, &L); ST_LEAF_FB++; return 1; } }
  { leaf_t L = mk_conj(HSLOT, 0); if (leaf_test(&L, X)) { leaf_bits(B, &L); ST_LEAF_FB++; return 1; } }
  if (try_vin_center(B, X)) return 1;
  if (depth == 0) return 0;
  uint32_t v = widest(X); double m = midF(X[v].lo, X[v].hi);
  if (!(X[v].lo < m && m < X[v].hi)) return 0;
  cut_bits(B, v, m, X); ST_SPLIT_FB++;     /* a midpoint cut (12 bits), not a plain split: independent of the level l */
  iv Y[RFG_MAXD]; memcpy(Y, X, sizeof(iv) * D); Y[v].hi = m;
  if (!fallback(B, Y, l + 1, own, nown, C, depth - 1)) return 0;
  memcpy(Y, X, sizeof(iv) * D); Y[v].lo = m;
  return fallback(B, Y, l + 1, own, nown, C, depth - 1);
}

typedef struct { int q, side; double p; leaf_t L; bits_t *sub; } cut_t;   /* sub: a searched slab subtree (else the leaf L) */
static int emit_node(bits_t *B, int n, const iv *X, uint32_t l);

/* continuation after the contraction cuts */
static int cont(bits_t *B, int n, const iv *X, uint32_t l) {
  node_t *N = &NN[n]; leaf_t own[4]; int nown = own_leaves(N, own);
  if (N->kind != 0) {
    for (int k = 0; k < nown; k++) if (leaf_test(&own[k], X)) { leaf_bits(B, &own[k]); ST_LEAF_OWN++; return 1; }
    cand_t C; cands(n, &C); add_active(X, &C);
    size_t mark = B->n;
    if (fallback(B, X, l, own, nown, &C, FDEPTH)) return 1;
    B->n = mark; ST_FAILS++;
    if (getenv("WPROD_DEBUG")) {
      fprintf(stderr, "FAIL node %d kind %d nt %d:", n, N->kind, N->nt);
      for (int m = 0; m < N->nt; m++) fprintf(stderr, " (%d %d %d %d %.3g)", N->ti[m], N->tp[m], N->tj[m], N->ta[m], N->tw[m]);
      fprintf(stderr, "\n  X vs C (lo excess, hi excess, Cwidth):");
      for (int q = 0; q < 15; q++) fprintf(stderr, " [%d %.2e %.2e %.2e]", q, N->clo[q] - X[q].lo, X[q].hi - N->chi[q], N->chi[q] - N->clo[q]);
      fprintf(stderr, "\n");
      iv Cb[RFG_MAXD]; memcpy(Cb, X, sizeof(iv) * D); for (int q = 0; q < 15; q++) { Cb[q].lo = N->clo[q]; Cb[q].hi = N->chi[q]; }
      for (int k = 0; k < nown; k++) fprintf(stderr, "  own leaf %d on C: %d\n", k, leaf_test(&own[k], Cb));
      if (N->kind == 5) {  /* U on C without quantization check: report with o=1 the guards */
        for (int m = 0; m < own[0].M; m++) { const uint32_t *q = PW.slot + 3 * own[0].js[m]; int g = 1; memcpy(PS.env, Cb, sizeof(iv) * D);
          for (uint32_t i = 0; i < q[2]; i++) if ((int)i != own[0].ss[m] && !guard_ok(&PS, PW.nslots + q[1] + i)) g = 0;
          fprintf(stderr, "   term %d slot %d s %d m %d e %d guards %d\n", m, own[0].js[m], own[0].ss[m], own[0].ms[m], own[0].es[m], g); }
      }
    }
    return 0;
  }
  if (N->c0 < 0 || N->c1 < 0) die("split without children");
  node_t *A = &NN[N->c0], *Bn = &NN[N->c1];
  int q = -1; for (int i = 0; i < 15; i++) if (A->hi[i] == Bn->lo[i] && A->hi[i] < Bn->hi[i] && A->lo[i] < A->hi[i] && A->hi[i] < N->chi[i]) { q = i; break; }
  if (q < 0) die("split variable");
  double m = A->hi[q];
  if (!(X[q].lo < m && m < X[q].hi)) die("split point outside box");
  cut_bits(B, q, m, X); ST_CUT_SPLIT++;
  iv Y[RFG_MAXD]; memcpy(Y, X, sizeof(iv) * D); Y[q].hi = m;
  if (!emit_node(B, N->c0, Y, l + 1)) return 0;
  memcpy(Y, X, sizeof(iv) * D); Y[q].lo = m;
  return emit_node(B, N->c1, Y, l + 1);
}

static int emit_cuts(bits_t *B, int n, const cut_t *cuts, int k, int nc, const iv *X, uint32_t l) {
  if (k == nc) return cont(B, n, X, l);
  const cut_t *c = &cuts[k];
  cut_bits(B, c->q, c->p, X); ST_CUT_SLAB++;
  iv Y[RFG_MAXD]; memcpy(Y, X, sizeof(iv) * D);
  if (c->side == 0) { if (c->sub) bcat(B, c->sub); else leaf_bits(B, &c->L); Y[c->q].lo = c->p; return emit_cuts(B, n, cuts, k + 1, nc, Y, l + 1); }
  Y[c->q].hi = c->p;
  if (!emit_cuts(B, n, cuts, k + 1, nc, Y, l + 1)) return 0;
  if (c->sub) bcat(B, c->sub); else leaf_bits(B, &c->L); return 1;
}

static int emit_node(bits_t *B, int n, const iv *X0, uint32_t l) {
  node_t *N = &NN[n]; leaf_t own[4]; int nown = own_leaves(N, own);
  for (int k = 0; k < nown; k++) if (leaf_test(&own[k], X0)) { leaf_bits(B, &own[k]); ST_LEAF_OWN++; return 1; }
  /* contraction toward the recorded box C (slabs closed by one-term weighted leaves) */
  iv X[RFG_MAXD]; memcpy(X, X0, sizeof(iv) * D);
  cut_t cuts[64]; int nc = 0; cand_t C; cands(n, &C); add_active(X0, &C);
  for (int pass = 0; pass < NPASS; pass++) {
    int prog = 0;
    for (int q = 0; q < 15; q++) for (int side = 0; side < 2; side++) {
      double t = side == 0 ? N->clo[q] : N->chi[q], w = X[q].hi - X[q].lo;
      if (!(X[q].lo < t && t < X[q].hi)) continue;
      double rem = side == 0 ? t - X[q].lo : X[q].hi - t;
      if (rem <= TAU * w) continue;
      /* the full slab to the recorded bound; else partial slabs (FBBT reached C in several rounds) */
      for (int f = 0; f < NPART && nc < 64; f++) {
        double tt = f == 0 ? t : (side == 0 ? X[q].lo + ldexp(rem, -f) : X[q].hi - ldexp(rem, -f));
        if (!(X[q].lo < tt && tt < X[q].hi)) break;
        iv S[RFG_MAXD]; memcpy(S, X, sizeof(iv) * D);
        if (side == 0) S[q].hi = tt; else S[q].lo = tt;
        leaf_t L;
        if (find_slab_leaf(S, &C, &L)) { cuts[nc].q = q; cuts[nc].side = side; cuts[nc].p = tt; cuts[nc].L = L; cuts[nc].sub = NULL; nc++; if (side == 0) X[q].lo = tt; else X[q].hi = tt; prog = 1; break; }
        ST_SLAB_FAIL++;
      }
    }
    if (!prog) {
      /* stuck: close one remaining slab (the largest relative one) by a small searched subtree, then go on */
      if (SLABSEARCH <= 0 || N->kind == 0 || nc >= 64) break;
      int bq = -1, bs = 0; double br = 0;
      for (int q = 0; q < 15; q++) for (int side = 0; side < 2; side++) {
        double t = side == 0 ? N->clo[q] : N->chi[q], w = X[q].hi - X[q].lo;
        if (!(X[q].lo < t && t < X[q].hi)) continue;
        double r = (side == 0 ? t - X[q].lo : X[q].hi - t) / w;
        if (r > br) { br = r; bq = q; bs = side; }
      }
      if (bq < 0) break;
      double t = bs == 0 ? N->clo[bq] : N->chi[bq];
      iv S[RFG_MAXD]; memcpy(S, X, sizeof(iv) * D); if (bs == 0) S[bq].hi = t; else S[bq].lo = t;
      leaf_t own2[4]; int nown2 = own_leaves(N, own2);
      bits_t *sb = calloc(1, sizeof(bits_t));
      if (!fallback(sb, S, l, own2, nown2, &C, SLABSEARCH)) { free(sb->b); free(sb); break; }
      ST_SLAB_SEARCH++;
      cuts[nc].q = bq; cuts[nc].side = bs; cuts[nc].p = t; cuts[nc].sub = sb; nc++;
      if (bs == 0) X[bq].lo = t; else X[bq].hi = t;
      pass = -1;   /* restart the leaf passes on the smaller box */
    }
  }
  int ok = emit_cuts(B, n, cuts, 0, nc, X0, l);
  for (int k = 0; k < nc; k++) if (cuts[k].sub) { free(cuts[k].sub->b); free(cuts[k].sub); }
  return ok;
}

static double now(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec + 1e-9 * ts.tv_nsec; }

int main(int argc, char **argv) {
  if (argc < 5) die("usage: wprod PROBLEM TASKDIR OUTDIR TASK... [--tau T] [--fdepth N] [--checkonly]");
  int checkonly = 0; uint32_t L0 = 20; int tasks[2048], nt = 0; const char *searchf = NULL; int sdepth = 60;
  for (int i = 4; i < argc; i++) {
    if (!strcmp(argv[i], "--tau")) TAU = atof(argv[++i]);
    else if (!strcmp(argv[i], "--fdepth")) FDEPTH = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--npass")) NPASS = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--npart")) NPART = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--slabsearch")) SLABSEARCH = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--active")) ACTIVE = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--checkonly")) checkonly = 1;
    else if (!strcmp(argv[i], "--l0")) L0 = (uint32_t)atoi(argv[++i]);
    else if (!strcmp(argv[i], "--search")) searchf = argv[++i];
    else if (!strcmp(argv[i], "--sdepth")) sdepth = atoi(argv[++i]);
    else tasks[nt++] = atoi(argv[i]);
  }
  lean_initialize_runtime_module();
  double t0 = now(); load_problem(argv[1]); pinit();
  fprintf(stderr, "problem: d %d ds %d slots %d comps %d (%.1f s)\n", D, DS, NSLOT, NCOMP, now() - t0);
  if (getenv("WPROD_CHECKROOT")) {     /* check one tree (hex file) on the whole problem box at level L0 */
    long hn; char *hex = slurp(getenv("WPROD_CHECKROOT"), &hn); while (hn > 0 && hex[hn-1] == '\n') hex[--hn] = 0;
    double a = now(); int ok = lean_check(hex, PBOX, L0);
    printf("{\"checkroot\": \"%s\", \"hexchars\": %ld, \"l0\": %u, \"accepted\": %d, \"check_s\": %.2f}\n", getenv("WPROD_CHECKROOT"), hn, L0, ok, now() - a);
    return ok ? 0 : 1;
  }
  if (searchf) {          /* boxes: n x (15 lo, 15 hi) f64; trees OUTDIR/sNNNN.{hex,json}; TASK args select indices (none = all) */
    long fnb; double *SB = (double *)slurp(searchf, &fnb); int nb = (int)(fnb / (30 * 8));
    if (nt == 0) for (int i = 0; i < nb; i++) tasks[nt++] = i;
    for (int ti = 0; ti < nt; ti++) {
      int t = tasks[ti]; char fo[1024], fj[1024]; struct stat st;
      snprintf(fo, sizeof fo, "%s/s%04d.hex", argv[3], t); snprintf(fj, sizeof fj, "%s/s%04d.json", argv[3], t);
      if (stat(fj, &st) == 0) continue;
      iv R[RFG_MAXD]; for (int i = 0; i < 15; i++) { R[i].lo = SB[30 * t + i]; R[i].hi = SB[30 * t + 15 + i]; } for (int i = 15; i < D; i++) R[i] = PBOX[i];
      ST_LEAF_FB = ST_LEAF_VC = ST_SEARCH_SPLIT = 0; NTEST = NTEST_OK = 0;
      double a = now(); bits_t B = {0}; int built = search(&B, R, L0, sdepth); double tp = now() - a;
      char *hex = tohex(&B); FILE *f = fopen(fo, "w"); fputs(hex, f); fputc('\n', f); fclose(f);
      a = now(); int ok = built ? lean_check(hex, R, L0) : 0; double tc = now() - a;
      char js[1024]; snprintf(js, sizeof js, "{\"box\": %d, \"built\": %d, \"accepted\": %d, \"bits\": %zu, \"produce_s\": %.3f, \"check_s\": %.3f, \"splits\": %ld, \"leaves_H\": %ld, \"leaves_vin\": %ld, \"tests\": %ld}",
        t, built, ok, B.n, tp, tc, ST_SEARCH_SPLIT, ST_LEAF_FB, ST_LEAF_VC, NTEST);
      printf("%s\n", js); fflush(stdout); f = fopen(fj, "w"); fputs(js, f); fputc('\n', f); fclose(f); free(hex); free(B.b);
    }
    return 0;
  }
  for (int ti = 0; ti < nt; ti++) {
    int t = tasks[ti]; char fn[1024], fo[1024], fj[1024];
    snprintf(fn, sizeof fn, "%s/t%05d.bin", argv[2], t); snprintf(fo, sizeof fo, "%s/t%05d.hex", argv[3], t); snprintf(fj, sizeof fj, "%s/t%05d.json", argv[3], t);
    struct stat st; if (!checkonly && stat(fj, &st) == 0) continue;
    load_task(fn);
    iv R[RFG_MAXD]; for (int i = 0; i < 15; i++) { R[i].lo = NN[0].lo[i]; R[i].hi = NN[0].hi[i]; } for (int i = 15; i < D; i++) R[i] = PBOX[i];
    char *hex; size_t nbits = 0; int built = 1; double tp = 0;
    ST_SLAB_SEARCH = ST_LEAF_VC = ST_CUT_SLAB = ST_CUT_SPLIT = ST_LEAF_OWN = ST_LEAF_FB = ST_SPLIT_FB = ST_SLAB_FAIL = ST_FAILS = ST_MIDCUT = 0; NTEST = NTEST_OK = 0; NMTF = 0;
    if (checkonly) { long hn; hex = slurp(fo, &hn); while (hn > 0 && (hex[hn-1] == '\n')) hex[--hn] = 0; nbits = 4 * (size_t)hn; }
    else {
      double a = now(); bits_t B = {0};
      built = emit_node(&B, 0, R, L0);
      tp = now() - a; nbits = B.n; hex = tohex(&B); free(B.b);
      FILE *f = fopen(fo, "w"); fputs(hex, f); fputc('\n', f); fclose(f);
    }
    double a = now(); int ok = lean_check(hex, R, L0); double tc = now() - a;
    char js[2048];
    snprintf(js, sizeof js, "{\"task\": %d, \"local25_nodes\": %d, \"built\": %d, \"accepted\": %d, \"bits\": %zu, \"produce_s\": %.3f, \"check_s\": %.3f, "
      "\"leaves_vin_centre\": %ld, \"cuts_split\": %ld, \"cuts_slab\": %ld, \"cuts_mid\": %ld, \"slab_fail\": %ld, \"leaves_own\": %ld, \"leaves_fallback\": %ld, \"splits_fallback\": %ld, \"fallback_fail\": %ld, \"slab_searches\": %ld, \"tests\": %ld, \"tests_ok\": %ld, \"tau\": %g, \"l0\": %u}",
      t, NNODE, built, ok, nbits, tp, tc, ST_LEAF_VC, ST_CUT_SPLIT, ST_CUT_SLAB, ST_MIDCUT, ST_SLAB_FAIL, ST_LEAF_OWN, ST_LEAF_FB, ST_SPLIT_FB, ST_FAILS, ST_SLAB_SEARCH, NTEST, NTEST_OK, TAU, L0);
    printf("%s\n", js); fflush(stdout);
    if (!checkonly) { FILE *f = fopen(fj, "w"); fputs(js, f); fputc('\n', f); fclose(f); }
    free(hex); free(NN);
  }
  return 0;
}
