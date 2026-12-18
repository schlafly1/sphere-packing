/* n4shell_check: independent verifier of an n4shell certificate (no LP; realfp interval arithmetic via rfiv.h).
   Rebuilds the boxes from the split rule (widest coordinate, lowest index on ties; midpoint 0.5 lo + 0.5 hi) starting at
   [-rho_out, rho_out]^9 and checks every leaf:
     O : min |w|_2 over the box > rho_out          C : max |w|_2 over the box <= rho_in, and rho_in <= rho_cert = 10663/500000
     W : sum_m w_m h_m < 0 on the box, every weighted contact wedge-valid on the box.
   Independent formulas (vs. the producer's power-series recursion): E = I + A W + B W^2 (Rodrigues, A = sin t/t, B = (1-cos t)/t^2
   by alternating series with remainder), derivative via the left Jacobian J_l = I + B W + C W^2, C = (t - sin t)/t^3:
     dh/dw_i = -J_l(w_i)^T ((E_i P) x (E_j n)),   dh/dw_j = -J_l(w_j)^T ((E_j n) x (E_i P)).
   usage: n4shell_check CAND CERT */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "rfiv.h"
#define NC 24
static iv P_[NC][3], N_[NC][3], O_[NC][3][3]; static int Ii[NC], Jj[NC];
static double RIN, ROUT; static FILE *CF; static long nodes, nO, nC, nW, bad;
static void rd(const char *fn) {
  FILE *f = fopen(fn, "r"); if (!f) { perror(fn); exit(2); } char ln[8192]; int g = 0;
  while (fgets(ln, sizeof ln, f)) { if (strncmp(ln, "contact ", 8)) continue; char *s = ln + 8, *e; int k = strtol(s, &s, 10);
    Ii[k] = strtol(s, &s, 10); Jj[k] = strtol(s, &s, 10);
    for (int q = 0; q < 15; q++) { double a = bits2d(strtoull(s, &e, 16)); s = e; double b = bits2d(strtoull(s, &e, 16)); s = e;
      iv x = I(a, b); if (q < 3) P_[k][q] = x; else if (q < 6) N_[k][q-3] = x; else O_[k][(q-6)/3][(q-6)%3] = x; }
    g++; }
  fclose(f); if (g != NC) { fprintf(stderr, "bad cand file\n"); exit(2); }
}
static void cross(const iv a[3], const iv b[3], iv c[3]) { c[0] = isub(imul(a[1], b[2]), imul(a[2], b[1])); c[1] = isub(imul(a[2], b[0]), imul(a[0], b[2])); c[2] = isub(imul(a[0], b[1]), imul(a[1], b[0])); }
static iv nrm(const iv a[3]) { return isqrt(iadd(iadd(isqr(a[0]), isqr(a[1])), isqr(a[2]))); }
/* alternating series sum_{k>=0} (-1)^k t2^k / (2k+off)!  for t2 = theta^2 <= 1, with remainder = next term */
static iv altser(iv t2, int off) {
  iv s = P(0), term; iv f = P(1); for (int q = 2; q <= off; q++) f = imul(f, P(q));
  iv pw = P(1);
  for (int k = 0; k <= 9; k++) {
    term = idiv(pw, f); s = (k % 2) ? isub(s, term) : iadd(s, term);
    pw = imul(pw, t2); f = imul(f, imul(P(2*k + off + 1), P(2*k + off + 2)));
  }
  iv nxt = idiv(pw, f); return iadd(s, I(-nxt.hi, nxt.hi));
}
static void rod(const double *w, imat *E, imat *Jl) {
  iv W[3][3] = {{P(0), P(-w[2]), P(w[1])}, {P(w[2]), P(0), P(-w[0])}, {P(-w[1]), P(w[0]), P(0)}};
  imat Wm; memcpy(Wm.m, W, sizeof W); imat W2 = imm(&Wm, &Wm);
  iv t2 = iadd(iadd(isqr(P(w[0])), isqr(P(w[1]))), isqr(P(w[2]))); if (t2.hi > 1) { fprintf(stderr, "theta>1\n"); exit(4); }
  iv A = altser(t2, 1), B = altser(t2, 2), C = altser(t2, 3);
  for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) {
    E->m[i][j] = iadd(iadd(P(i == j), imul(A, Wm.m[i][j])), imul(B, W2.m[i][j]));
    Jl->m[i][j] = iadd(iadd(P(i == j), imul(B, Wm.m[i][j])), imul(C, W2.m[i][j]));
  }
}
static int check_O(const double *lo, const double *hi) {
  iv s = P(0); for (int a = 0; a < 9; a++) { double d = lo[a] > 0 ? lo[a] : (hi[a] < 0 ? -hi[a] : 0); s = iadd(s, imul(P(d), P(d))); }
  return s.lo > imul(P(ROUT), P(ROUT)).hi;
}
static int check_C(const double *lo, const double *hi) {
  iv s = P(0); for (int a = 0; a < 9; a++) { double d = fmax(fabs(lo[a]), fabs(hi[a])); s = iadd(s, imul(P(d), P(d))); }
  return s.hi <= imul(P(RIN), P(RIN)).lo;
}
static int check_W(const double *lo, const double *hi, int nz, const int *mi, const double *wt) {
  double c[9]; for (int a = 0; a < 9; a++) c[a] = 0.5*lo[a] + 0.5*hi[a];
  imat E[4], Jl[4]; for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) E[0].m[i][j] = Jl[0].m[i][j] = P(i == j);
  for (int q = 1; q < 4; q++) rod(c + 3*(q - 1), &E[q], &Jl[q]);
  iv d[9], dn_[4]; dn_[0] = P(0);
  for (int a = 0; a < 9; a++) d[a] = isub(I(lo[a], hi[a]), P(c[a]));
  for (int q = 1; q < 4; q++) { iv v[3] = {d[3*q-3], d[3*q-2], d[3*q-1]}; dn_[q] = nrm(v); }
  iv val = P(0), gs[9]; for (int a = 0; a < 9; a++) gs[a] = P(0);
  for (int t = 0; t < nz; t++) {
    int m = mi[t]; if (m < 0 || m >= NC || !(wt[t] > 0) || isinf(wt[t])) return 0;
    int i = Ii[m], j = Jj[m]; iv Pw[3], nw[3]; imv(&E[i], P_[m], Pw); imv(&E[j], N_[m], nw);
    iv L = iadd(dn_[i], dn_[j]);
    /* wedge validity on the box */
    for (int o = 0; o < 3; o++) { iv ow[3]; imv(&E[j], O_[m][o], ow);
      iv v = isub(idot(ow, Pw), imul(imul(nrm(O_[m][o]), nrm(P_[m])), L)); if (!(v.lo > 0)) return 0; }
    iv hc = ineg(idot(nw, Pw)), rem = imul(imul(P(0.5), imul(nrm(N_[m]), nrm(P_[m]))), imul(L, L));
    val = iadd(val, imul(P(wt[t]), iadd(hc, rem)));
    iv x1[3], x2[3]; cross(Pw, nw, x1); cross(nw, Pw, x2);
    if (i > 0) { imat T = imT(&Jl[i]); iv g[3]; imv(&T, x1, g); for (int a = 0; a < 3; a++) gs[3*(i-1)+a] = isub(gs[3*(i-1)+a], imul(P(wt[t]), g[a])); }
    if (j > 0) { imat T = imT(&Jl[j]); iv g[3]; imv(&T, x2, g); for (int a = 0; a < 3; a++) gs[3*(j-1)+a] = isub(gs[3*(j-1)+a], imul(P(wt[t]), g[a])); }
  }
  for (int a = 0; a < 9; a++) val = iadd(val, imul(gs[a], d[a]));
  return val.hi < 0;
}
static int widest(const double *lo, const double *hi) { int v = 0; double b = -1; for (int a = 0; a < 9; a++) if (hi[a] - lo[a] > b) { b = hi[a] - lo[a]; v = a; } return v; }
static int walk(double *lo, double *hi, int depth) {
  char ln[4096]; if (!fgets(ln, sizeof ln, CF)) { fprintf(stderr, "truncated certificate\n"); exit(5); }
  nodes++;
  if (ln[0] == 'S') {
    if (depth > 200) return 0;
    int v = widest(lo, hi); double m = 0.5*lo[v] + 0.5*hi[v]; if (!(lo[v] < m && m < hi[v])) return 0;
    double h = hi[v]; hi[v] = m; int ok = walk(lo, hi, depth + 1); hi[v] = h;
    double l = lo[v]; lo[v] = m; ok &= walk(lo, hi, depth + 1); lo[v] = l; return ok;
  }
  if (ln[0] == 'O') { nO++; if (!check_O(lo, hi)) { bad++; return 0; } return 1; }
  if (ln[0] == 'C') { nC++; if (!check_C(lo, hi)) { bad++; return 0; } return 1; }
  if (ln[0] == 'W') { nW++; char *s = ln + 1, *e; int nz = strtol(s, &s, 10); if (nz < 1 || nz > NC) { bad++; return 0; }
    int mi[NC]; double wt[NC]; for (int t = 0; t < nz; t++) { mi[t] = strtol(s, &s, 10); wt[t] = bits2d(strtoull(s, &e, 16)); s = e; }
    if (!check_W(lo, hi, nz, mi, wt)) { bad++; return 0; } return 1; }
  bad++; return 0;   /* X (open) or garbage */
}
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: n4shell_check CAND CERT\n"); return 2; }
  rd(argv[1]); CF = fopen(argv[2], "r"); if (!CF) { perror(argv[2]); return 2; }
  char h1[32], h2[32]; int td; if (fscanf(CF, "N4SHELL 1 rho_in %31s rho_out %31s topd %d\n", h1, h2, &td) != 3) { fprintf(stderr, "bad header\n"); return 2; }
  RIN = bits2d(strtoull(h1, 0, 16)); ROUT = bits2d(strtoull(h2, 0, 16));
  /* rho_in <= rho_cert = 10663/500000 (center_rig.py) */
  int rin_ok = imul(P(RIN), P(500000)).hi <= 10663;
  double lo[9], hi[9]; for (int a = 0; a < 9; a++) { lo[a] = -ROUT; hi[a] = ROUT; }
  int ok = walk(lo, hi, 0);
  int c; while ((c = fgetc(CF)) != EOF) if (c != '\n' && c != ' ') { ok = 0; fprintf(stderr, "trailing data\n"); break; }
  printf("n4shell_check: rho_in %.17g (<= rho_cert: %s) rho_out %.17g  nodes %ld  O %ld  C %ld  W %ld  failed %ld  => %s\n",
         RIN, rin_ok ? "yes" : "NO", ROUT, nodes, nO, nC, nW, bad, (ok && rin_ok && !bad) ? "VERIFIED (shell covered, 0 open)" : "FAILED");
  return (ok && rin_ok && !bad) ? 0 : 1;
}
