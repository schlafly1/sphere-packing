/* n4shell: proof-grade producer for the body-coordinate shell  rho_in <= |w|_2 <= rho_out  around the exact D2 candidate
   (square 0 frozen, w = rotation vectors of squares 1..3 in candidate labels, radius R*).
   Leaves: O (box outside the rho_out ball), C (box inside the rho_in ball, rho_in <= rho_cert of center_rig.py),
           W (weighted leaf: sum_m w_m h_m < 0 on the box, wedge-valid contacts only).
   h_m(w) = -(E(w_j) n_m).(E(w_i) P_m),  E = exp(hat w).  For a packing at radius R* every wedge-valid h_m >= 0.
   Bound on the box c + delta:  sum w h(c) + sum_a (sum w dh/dw_a(c)) delta_a + sum w (1/2)|n||P| L_m^2,  L_m = |delta_i| + |delta_j|
   (|d^2/dt^2 h| <= |n||P| L^2 along segments).  Wedge on the box: (E_j o).(E_i P)(c) - |o||P| L_m > 0 for the 3 other edges o of j.
   The LP (dense simplex, untrusted) proposes weights; every leaf is re-verified in realfp interval arithmetic (rfiv.h).
   usage: n4shell run CAND RHO_IN RHO_OUT TOPD CERT      (writes the certificate)
          n4shell probe CAND RHO_IN RHO_OUT w0..w8      (descend along a point; RHO_IN = 0 disables C) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
#include "rfiv.h"
#define NC 24
static iv CP[NC][3], CN[NC][3], CO[NC][3][3], NPn[NC], OPn[NC][3]; static int CI_[NC], CJ_[NC];
static void load_cand(const char *fn) {
  FILE *f = fopen(fn, "r"); if (!f) { perror(fn); exit(2); }
  char line[8192]; int got = 0;
  while (fgets(line, sizeof line, f)) {
    if (strncmp(line, "contact ", 8)) continue;
    char *s = line + 8; int k = strtol(s, &s, 10); CI_[k] = strtol(s, &s, 10); CJ_[k] = strtol(s, &s, 10);
    iv *dst[15]; for (int a = 0; a < 3; a++) { dst[a] = &CP[k][a]; dst[3+a] = &CN[k][a]; }
    for (int o = 0; o < 3; o++) for (int a = 0; a < 3; a++) dst[6+3*o+a] = &CO[k][o][a];
    for (int q = 0; q < 15; q++) { char *e; double lo = bits2d(strtoull(s, &e, 16)); s = e; double hi = bits2d(strtoull(s, &e, 16)); s = e; *dst[q] = I(lo, hi); }
    got++;
  }
  fclose(f); if (got != NC) { fprintf(stderr, "expected %d contacts, got %d\n", NC, got); exit(2); }
  for (int k = 0; k < NC; k++) {
    iv pn = isqrt(idot(CP[k], CP[k])), nn = isqrt(idot(CN[k], CN[k])); NPn[k] = imul(pn, nn);
    for (int o = 0; o < 3; o++) OPn[k][o] = imul(pn, isqrt(idot(CO[k][o], CO[k][o])));
  }
}
/* exp(hat w) and its 3 directional derivatives at a point w (interval-rigorous, series to order KS + tail bound) */
#define KS 18
static void hatm(const iv w[3], imat *W) { iv z = P(0); imat M = {{{z, ineg(w[2]), w[1]}, {w[2], z, ineg(w[0])}, {ineg(w[1]), w[0], z}}}; *W = M; }
static void expder(const double *wp, imat *E, imat dE[3]) {
  iv w[3] = {P(wp[0]), P(wp[1]), P(wp[2])}; imat W; hatm(w, &W);
  iv th = isqrt(iadd(iadd(isqr(w[0]), isqr(w[1])), isqr(w[2])));
  imat Id; for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) Id.m[i][j] = P(i == j);
  imat Wk = Id, S[3]; imat D[3];
  for (int a = 0; a < 3; a++) { iv e[3] = {P(a == 0), P(a == 1), P(a == 2)}; hatm(e, &D[a]); for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) { S[a].m[i][j] = P(0); dE[a].m[i][j] = P(0); } }
  *E = Id; iv fact = P(1);
  for (int k = 1; k <= KS; k++) {
    fact = imul(fact, P(k));
    for (int a = 0; a < 3; a++) { imat t1 = imm(&D[a], &Wk), t2 = imm(&W, &S[a]);   /* S_k = D W^{k-1} + W S_{k-1} */
      for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) { S[a].m[i][j] = iadd(t1.m[i][j], t2.m[i][j]); dE[a].m[i][j] = iadd(dE[a].m[i][j], idiv(S[a].m[i][j], fact)); } }
    Wk = imm(&W, &Wk);
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) E->m[i][j] = iadd(E->m[i][j], idiv(Wk.m[i][j], fact));
  }
  /* tails (operator norm; theta <= 1): sum_{k>KS} th^k/k! <= 2 th^{KS+1}/(KS+1)! ; derivative tail <= 2 th^KS/KS! */
  if (th.hi > 1) { fprintf(stderr, "theta > 1\n"); exit(4); }
  iv p = P(1); for (int k = 0; k < KS; k++) p = imul(p, th);
  iv tD = imul(P(2), idiv(p, fact)); iv tE = imul(P(2), idiv(imul(p, th), imul(fact, P(KS + 1))));
  for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) { E->m[i][j] = iadd(E->m[i][j], I(-tE.hi, tE.hi)); for (int a = 0; a < 3; a++) dE[a].m[i][j] = iadd(dE[a].m[i][j], I(-tD.hi, tD.hi)); }
}
typedef struct { iv h[NC], g[NC][9], rem[NC], L[NC]; int valid[NC]; iv del[9]; } boxdata;
static double RHO_IN, RHO_OUT;
static void eval_box(const double *lo, const double *hi, boxdata *B) {
  double c[9]; for (int a = 0; a < 9; a++) c[a] = 0.5*lo[a] + 0.5*hi[a];
  imat E[4], dE[4][3];
  for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) { E[0].m[i][j] = P(i == j); for (int a = 0; a < 3; a++) dE[0][a].m[i][j] = P(0); }
  for (int q = 1; q < 4; q++) expder(c + 3*(q - 1), &E[q], dE[q]);
  iv dq[4]; dq[0] = P(0);
  for (int a = 0; a < 9; a++) B->del[a] = I(iv64_dir_sub_down(lo[a], c[a]), iv64_dir_sub_up(hi[a], c[a]));
  for (int q = 1; q < 4; q++) { iv s = P(0); for (int a = 0; a < 3; a++) s = iadd(s, isqr(B->del[3*(q-1)+a])); dq[q] = isqrt(s); }
  for (int m = 0; m < NC; m++) {
    int i = CI_[m], j = CJ_[m]; iv Pw[3], nw[3]; imv(&E[i], CP[m], Pw); imv(&E[j], CN[m], nw);
    B->h[m] = ineg(idot(nw, Pw));
    for (int a = 0; a < 9; a++) B->g[m][a] = P(0);
    if (i > 0) for (int a = 0; a < 3; a++) { iv t[3]; imv(&dE[i][a], CP[m], t); B->g[m][3*(i-1)+a] = ineg(idot(nw, t)); }
    if (j > 0) for (int a = 0; a < 3; a++) { iv t[3]; imv(&dE[j][a], CN[m], t); B->g[m][3*(j-1)+a] = ineg(idot(t, Pw)); }
    B->L[m] = iadd(dq[i], dq[j]);
    B->rem[m] = imul(imul(P(0.5), NPn[m]), isqr(B->L[m]));
    int ok = 1;
    for (int o = 0; o < 3 && ok; o++) { iv ow[3]; imv(&E[j], CO[m][o], ow); iv v = isub(idot(ow, Pw), imul(OPn[m][o], B->L[m])); if (!(v.lo > 0)) ok = 0; }
    B->valid[m] = ok;
  }
}
/* rigorous value bound of the weighted leaf */
static iv leaf_value(const boxdata *B, const double *w) {
  iv v = P(0);
  for (int m = 0; m < NC; m++) if (w[m] != 0) { if (!B->valid[m] || w[m] < 0) return P(INFINITY); v = iadd(v, imul(P(w[m]), iadd(B->h[m], B->rem[m]))); }
  for (int a = 0; a < 9; a++) { iv s = P(0); for (int m = 0; m < NC; m++) if (w[m] != 0) s = iadd(s, imul(P(w[m]), B->g[m][a])); v = iadd(v, imul(s, B->del[a])); }
  return v;
}
/* ---- untrusted dense simplex:  max c^T x  s.t.  A x <= b (b >= 0), x >= 0 ---- */
static int simplex(int M, int N, double *A, double *b, double *cobj, double *x) {
  int W = N + M + 1; double *T = calloc((M + 1)*W, sizeof(double)); int *basis = malloc(M*sizeof(int));
  for (int i = 0; i < M; i++) { for (int j = 0; j < N; j++) T[i*W + j] = A[i*N + j]; T[i*W + N + i] = 1; T[i*W + W - 1] = b[i]; basis[i] = N + i; }
  for (int j = 0; j < N; j++) T[M*W + j] = -cobj[j];
  int it, status = 1;
  for (it = 0; it < 400; it++) {
    int pc = -1; double best = -1e-12;
    for (int j = 0; j < N + M; j++) if (T[M*W + j] < best) { best = T[M*W + j]; pc = j; if (it > 200) break; }
    if (pc < 0) { status = 0; break; }
    int pr = -1; double rat = INFINITY;
    for (int i = 0; i < M; i++) if (T[i*W + pc] > 1e-12) { double r = T[i*W + W - 1]/T[i*W + pc]; if (r < rat - 1e-15) { rat = r; pr = i; } }
    if (pr < 0) { status = 2; break; }
    double pv = T[pr*W + pc]; for (int j = 0; j < W; j++) T[pr*W + j] /= pv;
    for (int i = 0; i <= M; i++) if (i != pr && T[i*W + pc] != 0) { double f = T[i*W + pc]; for (int j = 0; j < W; j++) T[i*W + j] -= f*T[pr*W + j]; }
    basis[pr] = pc;
  }
  for (int j = 0; j < N; j++) x[j] = 0;
  for (int i = 0; i < M; i++) if (basis[i] < N) x[basis[i]] = T[i*W + W - 1];
  free(T); free(basis); return status;
}
/* propose weights: returns 1 and fills w if a verified negative leaf was found */
static int try_leaf(const boxdata *B, double *w) {
  int idx[NC], mm = 0; double r[9];
  for (int a = 0; a < 9; a++) r[a] = fmax(-B->del[a].lo, B->del[a].hi);
  for (int m = 0; m < NC; m++) if (B->valid[m]) idx[mm++] = m;
  if (!mm) return 0;
  /* single contacts */
  for (int t = 0; t < mm; t++) { for (int m = 0; m < NC; m++) w[m] = 0; w[idx[t]] = 1; if (leaf_value(B, w).hi < 0) return 1; }
  if (mm < 2) return 0;
  /* LP: variables (w_1..w_mm, s_1..s_9), max -(a.w + r.s); rows: G w - s <= 0, -G w - s <= 0, w <= 1 */
  int N = mm + 9, M = 18 + mm; double *A = calloc(M*N, sizeof(double)), *b = calloc(M, sizeof(double)), co[NC + 9], x[NC + 9];
  for (int a = 0; a < 9; a++) { for (int t = 0; t < mm; t++) { double g = 0.5*(B->g[idx[t]][a].lo + B->g[idx[t]][a].hi); A[a*N + t] = g; A[(9 + a)*N + t] = -g; } A[a*N + mm + a] = -1; A[(9 + a)*N + mm + a] = -1; }
  for (int t = 0; t < mm; t++) { A[(18 + t)*N + t] = 1; b[18 + t] = 1; co[t] = -(B->h[idx[t]].hi + B->rem[idx[t]].hi); }
  for (int a = 0; a < 9; a++) co[mm + a] = -r[a];
  simplex(M, N, A, b, co, x); free(A); free(b);
  for (int m = 0; m < NC; m++) w[m] = 0; for (int t = 0; t < mm; t++) if (x[t] > 1e-14) w[idx[t]] = x[t];
  return leaf_value(B, w).hi < 0;
}
static int box_outside(const double *lo, const double *hi) {
  iv s = P(0); for (int a = 0; a < 9; a++) { double d = (lo[a] > 0) ? lo[a] : (hi[a] < 0 ? -hi[a] : 0); s = iadd(s, isqr(P(d))); }
  return s.lo > isqr(P(RHO_OUT)).hi;
}
static int box_center(const double *lo, const double *hi) {
  if (RHO_IN <= 0) return 0;
  iv s = P(0); for (int a = 0; a < 9; a++) s = iadd(s, isqr(P(fmax(fabs(lo[a]), fabs(hi[a])))));
  return s.hi <= isqr(P(RHO_IN)).lo;
}
static int split_var(const double *lo, const double *hi) { int v = 0; double b = -1; for (int a = 0; a < 9; a++) if (hi[a] - lo[a] > b) { b = hi[a] - lo[a]; v = a; } return v; }
/* certificate buffer */
typedef struct { char *s; size_t n, cap; long nodes, nO, nC, nW1, nWlp, open; int maxd; } cbuf;
static void cput(cbuf *c, const char *t) { size_t l = strlen(t); if (c->n + l + 1 > c->cap) { c->cap = 2*(c->cap + l + 1024); c->s = realloc(c->s, c->cap); } memcpy(c->s + c->n, t, l); c->n += l; c->s[c->n] = 0; }
static void hexd(char *o, double x) { uint64_t u; memcpy(&u, &x, 8); sprintf(o, "%016llx", (unsigned long long)u); }
static void bb(double *lo, double *hi, int d, cbuf *c) {
  c->nodes++; if (d > c->maxd) c->maxd = d;
  if (box_outside(lo, hi)) { cput(c, "O\n"); c->nO++; return; }
  if (box_center(lo, hi)) { cput(c, "C\n"); c->nC++; return; }
  boxdata B; eval_box(lo, hi, &B); double w[NC];
  if (d >= 3 && try_leaf(&B, w)) {
    char line[2048] = "W", t[64]; int nz = 0; for (int m = 0; m < NC; m++) if (w[m] != 0) nz++;
    sprintf(t, " %d", nz); strcat(line, t);
    for (int m = 0; m < NC; m++) if (w[m] != 0) { char h[20]; hexd(h, w[m]); sprintf(t, " %d %s", m, h); strcat(line, t); }
    strcat(line, "\n"); cput(c, line); if (nz == 1) c->nW1++; else c->nWlp++; return;
  }
  if (d >= 80) { cput(c, "X\n"); c->open++; return; }
  int v = split_var(lo, hi); double m = 0.5*lo[v] + 0.5*hi[v];
  cput(c, "S\n");
  double h2 = hi[v]; hi[v] = m; bb(lo, hi, d + 1, c); hi[v] = h2;
  double l2 = lo[v]; lo[v] = m; bb(lo, hi, d + 1, c); lo[v] = l2;
}
int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: see source\n"); return 2; }
  load_cand(argv[2]); RHO_IN = strtod(argv[3], 0); RHO_OUT = strtod(argv[4], 0);
  if (!strcmp(argv[1], "probe")) {
    double p[9], lo[9], hi[9]; for (int a = 0; a < 9; a++) { p[a] = strtod(argv[5 + a], 0); lo[a] = -RHO_OUT; hi[a] = RHO_OUT; }
    for (int d = 0; d < 60; d++) {
      if (box_outside(lo, hi)) { printf("outside@%d\n", d); return 0; }
      if (box_center(lo, hi)) { printf("center@%d\n", d); return 0; }
      boxdata B; eval_box(lo, hi, &B); double w[NC];
      if (d >= 3 && try_leaf(&B, w)) { printf("KILLED@%d\n", d); return 1; }
      int v = split_var(lo, hi); double m = 0.5*lo[v] + 0.5*hi[v]; if (p[v] >= m) lo[v] = m; else hi[v] = m;
    }
    printf("alive@60\n"); return 0;
  }
  int TOPD = atoi(argv[5]); int NS = 1 << TOPD; cbuf *cb = calloc(NS, sizeof(cbuf)); double t0 = omp_get_wtime();
  #pragma omp parallel for schedule(dynamic, 1)
  for (int k = 0; k < NS; k++) {
    double lo[9], hi[9]; for (int a = 0; a < 9; a++) { lo[a] = -RHO_OUT; hi[a] = RHO_OUT; }
    for (int l = TOPD - 1; l >= 0; l--) { int v = split_var(lo, hi); double m = 0.5*lo[v] + 0.5*hi[v]; if ((k >> l) & 1) lo[v] = m; else hi[v] = m; }
    bb(lo, hi, TOPD, &cb[k]);
  }
  FILE *f = fopen(argv[6], "w"); char h1[20], h2[20]; hexd(h1, RHO_IN); hexd(h2, RHO_OUT);
  fprintf(f, "N4SHELL 1 rho_in %s rho_out %s topd %d\n", h1, h2, TOPD);
  /* top levels: preorder of the complete binary tree of depth TOPD */
  long tot = 0, nO = 0, nC = 0, n1 = 0, nl = 0, op = 0; int md = 0;
  int stack[64], sp = 0; (void)stack; (void)sp;
  /* emit: recursive preorder writing S for internal top nodes and the subtree buffers at depth TOPD */
  int k = 0;
  void emit(int d) { if (d == TOPD) { fputs(cb[k].s ? cb[k].s : "", f); k++; return; } fputs("S\n", f); emit(d + 1); emit(d + 1); }
  emit(0); fclose(f);
  for (int q = 0; q < NS; q++) { tot += cb[q].nodes; nO += cb[q].nO; nC += cb[q].nC; n1 += cb[q].nW1; nl += cb[q].nWlp; op += cb[q].open; if (cb[q].maxd > md) md = cb[q].maxd; }
  printf("shell rho_in %.6g rho_out %.6g nodes %ld (+%d top) leaves: outside %ld center %ld single %ld lp %ld OPEN %ld maxd %d secs %.1f\n",
         RHO_IN, RHO_OUT, tot, NS - 1, nO, nC, n1, nl, op, md, omp_get_wtime() - t0);
  return op ? 1 : 0;
}
