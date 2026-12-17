/* Shared definitions for the N=4 global producer / checkers (gauge, data files, pair table, split rule).
   Gauge (realfp grid/pilot/foursq): x = (t1,p0,p1,t2,f2,p2,t3,f3,p3), F0 = Rz(p0), F1 = Ry(t1)Rz(p1), Fk = Rz(fk)Ry(tk)Rz(pk).
   Square k: vertices F_k (sR cos(m pi/2), sR sin(m pi/2), cR), m = 0..3; inside_k(p) = sR q_z - cR(|q_x|+|q_y|), q = F_k^T p. */
#ifndef N4GLOB_COMMON_H
#define N4GLOB_COMMON_H
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "rfiv.h"
static double R_; static iv sR, cR, cos2r; static double tworlo;
static void setR(double R) {
  R_ = R; sR = isin(P(R)); cR = icos(P(R));
  /* tan^2 r = tan^2 R / 2  (inradius r of the square of circumradius R); cos 2r = (1 - tan^2 r)/(1 + tan^2 r) */
  iv q = idiv(idiv(isqr(sR), isqr(cR)), P(2));
  cos2r = idiv(isub(P(1), q), iadd(P(1), q));
  tworlo = 2*iv64_dir_atan_down(iv64_dir_sqrt_down(q.lo));      /* lower bound of 2r (x2 exact) */
}
static inline iv inside(const iv q[3]) { return isub(imul(sR, q[2]), imul(cR, iadd(iabs(q[0]), iabs(q[1])))); }
static void frames(const iv *x, imat *F) {
  F[0] = iRz(x[1]);
  { imat A = iRy(x[0]), B = iRz(x[2]); F[1] = imm(&A, &B); }
  for (int q = 2; q < 4; q++) { int o = 3*(q - 1); imat A = iRz(x[o+1]), B = iRy(x[o]), C = iRz(x[o+2]); imat AB = imm(&A, &B); F[q] = imm(&AB, &C); }
}
static const int PR[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
/* root box: t1 in [2r_lo, acos(-1/3)], spins in [0, pi/2], t2,t3 in [2r_lo, pi], f2 in [0, pi], f3 in [0, 2 pi] */
static void root_box(iv *x) {
  double acos3 = iv64_dir_acos_up(-1.0/3 > 0 ? 0 : iv64_dir_div_down(-1.0, 3.0));   /* acos decreasing: acos(lower(-1/3)) >= acos(-1/3) */
  double hp = up(0.5*RF_PI_HI), pi = RF_PI_HI, tp = up(2*RF_PI_HI);
  x[0] = I(tworlo, acos3); x[1] = I(0, hp); x[2] = I(0, hp);
  x[3] = I(tworlo, pi); x[4] = I(0, pi); x[5] = I(0, hp);
  x[6] = I(tworlo, pi); x[7] = I(0, tp); x[8] = I(0, hp);
}
static int split_var(const iv *x) { int v = 0; double best = -1; for (int k = 0; k < 9; k++) { double w = x[k].hi - x[k].lo; if (w > best) { best = w; v = k; } } return v; }
static double split_mid(const iv *x, int v) { return 0.5*x[v].lo + 0.5*x[v].hi; }
static void chunk_box(int D0, int k, iv *x) {
  root_box(x);
  for (int l = D0 - 1; l >= 0; l--) { int v = split_var(x); double m = split_mid(x, v); if ((k >> l) & 1) x[v].lo = m; else x[v].hi = m; }
}
/* ---- pair table: cell (i,j) certifies overlap of A = Rz(a), B = Ry(w)Rz(b) for a in cell i, b in cell j (both widened by
   TPAD), w in [2r_lo, L_ij].  Cells have width D = G deg (binary64 product); angles are used mod pi/2 (square symmetry). */
#define TPAD 1e-9
static int TN; static double TG; static float *TL; static double TLmin, TLmax;
static double cellD(void) { return TG*(RF_PI_LO/180); }
static iv cell_iv(int i) { double D = cellD(); return I(iv64_dir_sub_down(iv64_dir_mul_down(i, D), TPAD), iv64_dir_add_up(iv64_dir_mul_up(i + 1, D), TPAD)); }
static void load_table(const char *fn) {
  FILE *f = fopen(fn, "rb"); if (!f) { perror(fn); exit(2); }
  double Rt; char magic[8];
  if (fread(magic, 1, 8, f) != 8 || memcmp(magic, "N4TABRF1", 8)) { fprintf(stderr, "%s: not a realfp table\n", fn); exit(3); }
  if (fread(&TN, 4, 1, f) != 1 || fread(&TG, 8, 1, f) != 1 || fread(&Rt, 8, 1, f) != 1) exit(3);
  if (Rt != R_) { fprintf(stderr, "table radius %.17g != R %.17g\n", Rt, R_); exit(3); }
  TL = malloc(sizeof(float)*TN*TN); if (fread(TL, 4, TN*TN, f) != (size_t)(TN*TN)) exit(3); fclose(f);
  TLmin = 1e9; TLmax = 0; for (int q = 0; q < TN*TN; q++) { TLmin = fmin(TLmin, TL[q]); TLmax = fmax(TLmax, TL[q]); }
  if (fabs(TN*TG - 90) > 1e-9) { fprintf(stderr, "table does not cover [0, pi/2]\n"); exit(3); }
}
/* cells meeting the angle interval t (mod pi/2): returns count (k0..k1, may exceed TN-1 and wrap) or -1 (all cells) */
static int cell_range(iv t, int *k0, int *k1) {
  iv Q = I(0.5*RF_PI_LO, 0.5*RF_PI_HI);
  if (!(t.hi - t.lo < 0.5*RF_PI_LO)) return -1;
  double f = floor(t.lo/(0.5*RF_PI_LO + 0.5*RF_PI_HI));
  iv lo = isub(P(t.lo), imul(P(f), Q)), hi = isub(P(t.hi), imul(P(f), Q));
  double D = cellD();
  /* cell i is certified on [iD - TPAD, (i+1)D + TPAD]; choose a = floor(lo/D), b = floor(hi/D) from outward enclosures */
  double a = floor(iv64_dir_div_down(lo.lo, D)), b = floor(iv64_dir_div_up(hi.hi, D));
  if (b - a > 4096) return -1;
  *k0 = (int)a; *k1 = (int)b; return (int)(b - a + 1);
}
static inline double tab_min(iv a, iv b) {
  int a0, a1, b0, b1; int na = cell_range(a, &a0, &a1), nb = cell_range(b, &b0, &b1);
  if (na < 0 || nb < 0 || (long)na*nb > 4096) return TLmin;
  double m = 1e9;
  for (int i = a0; i <= a1; i++) { int ii = ((i % TN) + TN) % TN;
    for (int j = b0; j <= b1; j++) { int jj = ((j % TN) + TN) % TN; m = fmin(m, TL[ii*TN + jj]); } }
  return m;
}
/* ---- candidate data (n4_cand.txt): exact interval frames in gauge-label order ---- */
static imat FST[4]; static double IMG[9];
static void load_cand_frames(const char *fn, const char *imgfn) {
  FILE *f = fopen(fn, "r"); if (!f) { perror(fn); exit(2); } char ln[8192]; int got = 0;
  while (fgets(ln, sizeof ln, f)) { if (strncmp(ln, "frame ", 6)) continue; char *s = ln + 6, *e; int q = strtol(s, &s, 10);
    while (*s == ' ') s++; if (strncmp(s, "cand", 4)) exit(2); s += 4; strtol(s, &s, 10);
    for (int k = 0; k < 9; k++) { double lo = bits2d(strtoull(s, &e, 16)); s = e; double hi = bits2d(strtoull(s, &e, 16)); s = e; FST[q].m[k/3][k%3] = I(lo, hi); }
    got++; }
  fclose(f); if (got != 4) { fprintf(stderr, "no frames in %s\n", fn); exit(2); }
  f = fopen(imgfn, "r"); if (!f) { perror(imgfn); exit(2); } for (int v = 0; v < 9; v++) if (fscanf(f, "%lf", &IMG[v]) != 1) exit(2); fclose(f);
  /* Re-place the exact candidate by a global rotation Q (exact real rotation Rz(a)Ry(b)Rz(c), enclosed in intervals) so that
     FST_q ~ F_q(x*): keeps the collar's interval products near the identity.  Any exact rotation of the candidate is a valid
     reference (the collar measures relative rotations), so a, b, c are just doubles read off the float alignment. */
  iv xs[9]; for (int v = 0; v < 9; v++) xs[v] = P(IMG[v]); imat Fs[4]; frames(xs, Fs);
  double Q[3][3]; for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) { double t = 0; for (int k = 0; k < 3; k++) t += 0.5*(Fs[0].m[a][k].lo + Fs[0].m[a][k].hi)*0.5*(FST[0].m[b][k].lo + FST[0].m[b][k].hi); Q[a][b] = t; }
  double bq = acos(fmax(-1, fmin(1, Q[2][2]))), aq = atan2(Q[1][2], Q[0][2]), cq = atan2(Q[2][1], -Q[2][0]);
  imat Ra = iRz(P(aq)), Rb = iRy(P(bq)), Rc = iRz(P(cq)), Rab = imm(&Ra, &Rb), QI = imm(&Rab, &Rc);
  for (int q = 0; q < 4; q++) FST[q] = imm(&QI, &FST[q]);
}
static imat iRzq(int k) { static const double c[4] = {1, 0, -1, 0}, sn[4] = {0, 1, 0, -1};
  imat M = {{{P(c[k]), P(-sn[k]), P(0)}, {P(sn[k]), P(c[k]), P(0)}, {P(0), P(0), P(1)}}}; return M; }
#endif
