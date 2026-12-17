/* n4glob: realfp-backed global producer for four squares at a test radius R (R_d = R* - 1e-10), with chunk certificates.
   Atoms (each sound by itself for packings at radius R in the gauge):
     m p     minpair : c_i.c_j > cos t1 for a pair p other than (0,1)              (contradicts closest pair (0,1))
     c p     cap     : c_i.c_j > cos 2r                                              (inscribed caps overlap)
     k K0 K1 K2 K3  collar : body distance to the exact candidate <= RHO for the whole box (quarter-turns K)
     t p     tab     : pair p: w < L(a,b) for all table cells meeting the box's (a,b) range
     v p d k h vert  : boundary point (vertex k, h=0, or edge midpoint, h=1) of one square of pair p strictly inside the other
   Certificate per chunk: preorder lines "S" (split; rule: widest coordinate, midpoint) or a leaf line as above; "X" = open.
   usage:
     n4glob table R G OUT.tab
     n4glob run   R TAB CAND IMG RHO D0 K0 K1 CAP CERTDIR      (OpenMP over chunks; progress lines on stdout)
     n4glob probe R TAB CAND IMG RHO x0..x8
     n4glob local R TAB CAND IMG RHO HW CAP CERTFILE            (box x* +- HW) */
#include <omp.h>
#include <time.h>
#include "n4glob_common.h"
/* ---------------- pair table construction ---------------- */
static int witness(iv a, iv b, iv w) {
  imat RA = iRz(a), RyW = iRy(w), RB0 = iRz(b); imat RB = imm(&RyW, &RB0);
  imat RAt = imT(&RA), RBt = imT(&RB); imat MBA = imm(&RBt, &RA), MAB = imm(&RAt, &RB);
  static const double cs[4] = {1, 0, -1, 0}, sn[4] = {0, 1, 0, -1};
  for (int dir = 0; dir < 2; dir++) { const imat *M = dir ? &MAB : &MBA;
    for (int k = 0; k < 4; k++) { int k2 = (k + 1) & 3;
      for (int s8 = 0; s8 < 8; s8++) { double s = s8/8.0;
        iv v[3] = { imul(sR, P((1-s)*cs[k] + s*cs[k2])), imul(sR, P((1-s)*sn[k] + s*sn[k2])), cR };
        iv q[3]; imv(M, v, q); if (inside(q).lo > 0) return 1; } } }
  return 0;
}
static int certify(iv a, iv b, iv w, int depth) {
  if (witness(a, b, w)) return 1;
  if (depth > 26) return 0;
  double wa = a.hi - a.lo, wb = b.hi - b.lo, ww = w.hi - w.lo;
  if (ww >= wa && ww >= wb) { double m = 0.5*w.lo + 0.5*w.hi; return certify(a, b, I(w.lo, m), depth+1) && certify(a, b, I(m, w.hi), depth+1); }
  if (wa >= wb) { double m = 0.5*a.lo + 0.5*a.hi; return certify(I(a.lo, m), b, w, depth+1) && certify(I(m, a.hi), b, w, depth+1); }
  double m = 0.5*b.lo + 0.5*b.hi; return certify(a, I(b.lo, m), w, depth+1) && certify(a, I(m, b.hi), w, depth+1);
}
static double cell_L(int i, int j) {
  iv a = cell_iv(i), b = cell_iv(j); double L = tworlo, step = 0.02;
  while (step > 2e-7) { if (L + step < 3.1 && certify(a, b, I(L, L + step), 0)) { L += step; step *= 1.5; } else step *= 0.5; }
  return L;
}
static void make_table(double G, const char *out) {
  TG = G; TN = (int)lround(90.0/G); TL = malloc(sizeof(float)*TN*TN); double t0 = omp_get_wtime();
  #pragma omp parallel for schedule(dynamic, 1)
  for (int i = 0; i < TN; i++) for (int j = 0; j < TN; j++) {     /* full (non-symmetric) table */
    double L = cell_L(i, j); float f = (float)L; while ((double)f > L) f = nextafterf(f, 0); TL[i*TN + j] = f; }
  FILE *fo = fopen(out, "wb"); fwrite("N4TABRF1", 1, 8, fo); fwrite(&TN, 4, 1, fo); fwrite(&G, 8, 1, fo); fwrite(&R_, 8, 1, fo); fwrite(TL, 4, TN*TN, fo); fclose(fo);
  double mn = 1e9, mx = 0; for (int q = 0; q < TN*TN; q++) { mn = fmin(mn, TL[q]); mx = fmax(mx, TL[q]); }
  printf("table N=%d G=%g R=%.17g 2r_lo=%.17g Lmin=%.9f Lmax=%.9f secs=%.1f\n", TN, G, R_, tworlo, mn, mx, omp_get_wtime() - t0);
}
/* ---------------- body collar ---------------- */
static double RHO = 0; static int DBG = 0;
static int body_collar(const iv *x, const imat *F, int *K) {
  for (int v = 0; v < 9; v++) { double w = x[v].hi - x[v].lo; if (w > 2*RHO) return 0;
    double c = IMG[v], m = 0.5*(x[v].lo + x[v].hi); int spin = (v == 1 || v == 2 || v == 5 || v == 8);
    if (spin) { double Q = M_PI/2; c = c + Q*round((m - c)/Q); } if (fabs(m - c) > 10*RHO) return 0; }
  iv xm[9]; for (int v = 0; v < 9; v++) xm[v] = P(0.5*x[v].lo + 0.5*x[v].hi);
  imat Fm[4]; frames(xm, Fm);
  int K0 = 0, KQ[4] = {0}; double bm = 1e9;
  for (int k0 = 0; k0 < 4; k0++) {
    imat Z0 = iRzq(k0), T0 = imm(&FST[0], &Z0), F0mT = imT(&Fm[0]), Am = imm(&T0, &F0mT); double s2 = 0; int kq[4] = {0};
    for (int q = 1; q < 4; q++) { double tb = -9; imat M1 = imm(&Am, &Fm[q]);
      for (int k = 0; k < 4; k++) { imat Z = iRzq(k), M = imm(&M1, &Z); iv t = P(0);
        for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) t = iadd(t, imul(M.m[a][b], FST[q].m[a][b]));
        double tm = 0.5*(t.lo + t.hi); if (tm > tb) { tb = tm; kq[q] = k; } }
      double th = acos(fmin(1, fmax(-1, 0.5*(tb - 1)))); s2 += th*th; }
    if (s2 < bm) { bm = s2; K0 = k0; memcpy(KQ, kq, sizeof kq); }
  }
  if (DBG) fprintf(stderr, "  mid s2 %.4g", bm);
  if (bm > RHO*RHO) { if (DBG) fprintf(stderr, "\n"); return 0; }
  imat Z0 = iRzq(K0), T0 = imm(&FST[0], &Z0), F0T = imT(&F[0]), A = imm(&T0, &F0T); iv s2 = P(0);
  for (int q = 1; q < 4; q++) {
    imat Z = iRzq(KQ[q]), M1 = imm(&A, &F[q]), M = imm(&M1, &Z), FT = imT(&FST[q]), Rq = imm(&M, &FT);
    iv c = imul(isub(iadd(iadd(Rq.m[0][0], Rq.m[1][1]), Rq.m[2][2]), P(1)), P(0.5)); if (!(c.lo > 0)) return 0;
    iv v0 = imul(isub(Rq.m[2][1], Rq.m[1][2]), P(0.5)), v1 = imul(isub(Rq.m[0][2], Rq.m[2][0]), P(0.5)), v2 = imul(isub(Rq.m[1][0], Rq.m[0][1]), P(0.5));
    iv sn = isqrt(iadd(iadd(isqr(v0), isqr(v1)), isqr(v2)));
    double th = iv64_dir_atan_up(iv64_dir_div_up(sn.hi, c.lo)); s2 = iadd(s2, isqr(P(th)));
  }
  if (DBG) fprintf(stderr, " iv s2 %.4g\n", s2.hi);
  if (!(s2.hi <= isqr(P(RHO)).lo)) return 0;
  K[0] = K0; K[1] = KQ[1]; K[2] = KQ[2]; K[3] = KQ[3]; return 1;
}
/* ---------------- box test ---------------- */
enum { A_MIN, A_CAP, A_COL, A_TAB, A_VERT, A_N };
static const char *AN[A_N] = {"minpair", "cap", "collar", "tab", "vert"};
static int box_kill(const iv *x, char *rec) {   /* returns atom + 1 and writes the certificate leaf line */
  imat F[4]; frames(x, F);
  iv c1t = icos(x[0]); iv dots[6];
  for (int p = 0; p < 6; p++) { int i = PR[p][0], j = PR[p][1];
    dots[p] = iadd(iadd(imul(F[i].m[0][2], F[j].m[0][2]), imul(F[i].m[1][2], F[j].m[1][2])), imul(F[i].m[2][2], F[j].m[2][2])); }
  for (int p = 1; p < 6; p++) if (isub(dots[p], c1t).lo > 0) { sprintf(rec, "m %d", p); return A_MIN + 1; }
  for (int p = 0; p < 6; p++) if (dots[p].lo > cos2r.hi) { sprintf(rec, "c %d", p); return A_CAP + 1; }
  int K[4]; if (RHO > 0 && body_collar(x, F, K)) { sprintf(rec, "k %d %d %d %d", K[0], K[1], K[2], K[3]); return A_COL + 1; }
  imat G[6];
  for (int p = 0; p < 6; p++) { int i = PR[p][0], j = PR[p][1]; imat Ft = imT(&F[i]); G[p] = imm(&Ft, &F[j]); }
  for (int p = 0; p < 6; p++) {
    iv cz = G[p].m[2][2]; cz.lo = fmax(cz.lo, dots[p].lo); cz.hi = fmin(cz.hi, dots[p].hi);
    iv w = iacos(cz); if (isnan(w.lo) || w.hi >= TLmax) continue;
    iv be, bp; if (!iatan2(G[p].m[1][2], G[p].m[0][2], &be) || !iatan2(G[p].m[2][1], G[p].m[2][0], &bp)) continue;
    if (w.hi < tab_min(ineg(be), ineg(bp))) { sprintf(rec, "t %d", p); return A_TAB + 1; }
  }
  static const double cs[4] = {1, 0, -1, 0}, sn[4] = {0, 1, 0, -1};
  for (int p = 0; p < 6; p++) for (int dir = 0; dir < 2; dir++) {
    imat M = G[p]; if (dir == 0) M = imT(&G[p]);
    for (int k = 0; k < 4; k++) for (int h = 0; h < 2; h++) { int k2 = (k + 1) & 3; double s = 0.5*h;
      iv v[3] = { imul(sR, P((1-s)*cs[k] + s*cs[k2])), imul(sR, P((1-s)*sn[k] + s*sn[k2])), cR };
      iv q[3]; imv(&M, v, q); if (inside(q).lo > 0) { sprintf(rec, "v %d %d %d %d", p, dir, k, h); return A_VERT + 1; } }
  }
  return 0;
}
typedef struct { long nodes, leaves, kind[A_N], open; int maxd; } stats;
typedef struct { char *s; size_t n, cap; } sbuf;
static void sput(sbuf *b, const char *t) { size_t l = strlen(t); if (b->n + l + 2 > b->cap) { b->cap = 2*(b->cap + l + 4096); b->s = realloc(b->s, b->cap); } memcpy(b->s + b->n, t, l); b->n += l; b->s[b->n++] = '\n'; b->s[b->n] = 0; }
static void bb(const iv *x0, long cap, stats *st, sbuf *out) {
  /* explicit-stack DFS in preorder: push hi child first so the lo child is processed first */
  static __thread iv stack[512][9]; static __thread int dep[512]; int sp = 0;
  memcpy(stack[0], x0, sizeof(iv)*9); dep[0] = 0; sp = 1; char rec[64];
  while (sp > 0) {
    sp--; iv x[9]; memcpy(x, stack[sp], sizeof x); int d = dep[sp];
    st->nodes++; if (d > st->maxd) st->maxd = d;
    int k = box_kill(x, rec);
    if (k) { st->leaves++; st->kind[k-1]++; if (out) sput(out, rec); continue; }
    if (st->nodes >= cap || d >= 400 || sp >= 508) { st->open++; if (out) sput(out, "X"); continue; }
    if (out) sput(out, "S");
    int v = split_var(x); double m = split_mid(x, v);
    memcpy(stack[sp], x, sizeof x); stack[sp][v].lo = m; dep[sp++] = d + 1;      /* hi child (processed second) */
    memcpy(stack[sp], x, sizeof x); stack[sp][v].hi = m; dep[sp++] = d + 1;      /* lo child (processed first) */
  }
}
static void write_cert(const char *fn, const char *hdr, sbuf *b) { FILE *f = fopen(fn, "w"); if (!f) { perror(fn); exit(2); } fputs(hdr, f); if (b->s) fwrite(b->s, 1, b->n, f); fclose(f); }
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: see source\n"); return 2; }
  setR(strtod(argv[2], 0));
  if (!strcmp(argv[1], "table")) { make_table(strtod(argv[3], 0), argv[4]); return 0; }
  load_table(argv[3]); load_cand_frames(argv[4], argv[5]); RHO = strtod(argv[6], 0);
  char hx[20]; { uint64_t u; memcpy(&u, &R_, 8); sprintf(hx, "%016llx", (unsigned long long)u); }
  DBG = getenv("N4DBG") != 0;
  if (!strcmp(argv[1], "probe")) {
    double p[9]; for (int v = 0; v < 9; v++) p[v] = strtod(argv[7+v], 0);
    iv x[9]; root_box(x); char rec[64];
    for (int v = 0; v < 9; v++) if (p[v] < x[v].lo || p[v] > x[v].hi) { printf("outside_root\n"); return 0; }
    for (int d = 0; d < 400; d++) {
      int k = box_kill(x, rec); if (k) { printf("%s depth %d by %s\n", k == A_COL + 1 ? "COLLAR" : "KILLED", d, AN[k-1]); return k == A_COL + 1 ? 0 : 1; }
      int v = split_var(x); double m = split_mid(x, v); if (p[v] >= m) x[v].lo = m; else x[v].hi = m;
    }
    printf("alive to depth 400\n"); return 0;
  }
  if (!strcmp(argv[1], "local")) {
    double HW = strtod(argv[7], 0); long cap = atol(argv[8]); iv r0[9], x[9]; root_box(r0);
    for (int v = 0; v < 9; v++) x[v] = I(fmax(r0[v].lo, IMG[v] - HW), fmin(r0[v].hi, IMG[v] + HW));
    stats st; memset(&st, 0, sizeof st); sbuf b = {0}; double t0 = omp_get_wtime(); bb(x, cap, &st, &b);
    char hdr[1024]; int o = sprintf(hdr, "N4GLOB 1 R %s rho %.17g local", hx, RHO);
    for (int v = 0; v < 9; v++) { uint64_t u1, u2; memcpy(&u1, &x[v].lo, 8); memcpy(&u2, &x[v].hi, 8); o += sprintf(hdr + o, " %016llx %016llx", (unsigned long long)u1, (unsigned long long)u2); }
    sprintf(hdr + o, "\n"); write_cert(argv[9], hdr, &b);
    printf("local HW %g nodes %ld leaves %ld open %ld maxd %d secs %.2f", HW, st.nodes, st.leaves, st.open, st.maxd, omp_get_wtime() - t0);
    for (int q = 0; q < A_N; q++) printf(" %s %ld", AN[q], st.kind[q]); printf("\n"); return st.open ? 1 : 0;
  }
  if (!strcmp(argv[1], "run")) {
    int D0 = atoi(argv[7]), K0 = atoi(argv[8]), K1 = atoi(argv[9]); long cap = atol(argv[10]); const char *dir = argv[11];
    double t0 = omp_get_wtime(); long tn = 0, to = 0, done = 0;
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:tn,to)
    for (int k = K0; k < K1; k++) {
      iv x[9]; chunk_box(D0, k, x); stats st; memset(&st, 0, sizeof st); sbuf b = {0};
      double t1 = omp_get_wtime(); bb(x, cap, &st, &b); double dt = omp_get_wtime() - t1;
      char fn[4096], hdr[256]; snprintf(fn, sizeof fn, "%s/c%05d.cert", dir, k);
      sprintf(hdr, "N4GLOB 1 R %s rho %.17g D0 %d chunk %d\n", hx, RHO, D0, k); write_cert(fn, hdr, &b); free(b.s);
      tn += st.nodes; to += st.open;
      #pragma omp critical
      { done++; printf("chunk %d nodes %ld leaves %ld open %ld maxd %d secs %.3f", k, st.nodes, st.leaves, st.open, st.maxd, dt);
        for (int q = 0; q < A_N; q++) printf(" %s %ld", AN[q], st.kind[q]);
        printf("  [%ld/%d done, %.0f s elapsed]\n", done, K1 - K0, omp_get_wtime() - t0); fflush(stdout); }
    }
    fprintf(stderr, "run D0 %d chunks %d..%d nodes %ld open %ld secs %.1f\n", D0, K0, K1 - 1, tn, to, omp_get_wtime() - t0);
    return to ? 1 : 0;
  }
  return 2;
}
