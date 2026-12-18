/* n4global_check: independent verifier for n4glob chunk certificates and the realfp pair table.
   Re-derives every box from the split rule and re-checks each leaf's stated atom with its own implementation
   (shares only rfiv.h arithmetic, the file loaders, the gauge root box and the split rule from n4glob_common.h).
   usage:
     n4global_check table R TAB                         re-certify every table cell on [2r_lo, L_ij] (OpenMP)
     n4global_check chunks R TAB CAND IMG RHO CERTDIR D0 K0 K1   verify chunk certificates K0..K1-1 (OpenMP)
     n4global_check local R TAB CAND IMG RHO CERTFILE */
#include <omp.h>
#include "n4glob_common.h"
static double RHOC;
/* ---- independent geometry ---- */
static void rz(iv a, imat *M) { iv c = icos(a), s = isin(a); for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) M->m[i][j] = P(0);
  M->m[0][0] = c; M->m[0][1] = ineg(s); M->m[1][0] = s; M->m[1][1] = c; M->m[2][2] = P(1); }
static void ry(iv a, imat *M) { iv c = icos(a), s = isin(a); for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) M->m[i][j] = P(0);
  M->m[0][0] = c; M->m[0][2] = s; M->m[2][0] = ineg(s); M->m[2][2] = c; M->m[1][1] = P(1); }
static imat mm(imat A, imat B) { imat C; for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) { iv s = P(0); for (int k = 0; k < 3; k++) s = iadd(s, imul(A.m[i][k], B.m[k][j])); C.m[i][j] = s; } return C; }
static imat tr(imat A) { imat C; for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) C.m[i][j] = A.m[j][i]; return C; }
static void fr(const iv *x, imat *F) {
  imat a, b, c; rz(x[1], &F[0]); ry(x[0], &a); rz(x[2], &b); F[1] = mm(a, b);
  rz(x[4], &a); ry(x[3], &b); rz(x[5], &c); F[2] = mm(mm(a, b), c);
  rz(x[7], &a); ry(x[6], &b); rz(x[8], &c); F[3] = mm(mm(a, b), c);
}
static iv cdot(const imat *A, const imat *B) { return iadd(iadd(imul(A->m[0][2], B->m[0][2]), imul(A->m[1][2], B->m[1][2])), imul(A->m[2][2], B->m[2][2])); }
static iv insq(const iv q[3]) { return isub(imul(sR, q[2]), imul(cR, iadd(iabs(q[0]), iabs(q[1])))); }
static iv bpt(int k, int h, int c) {   /* boundary point coordinate c of canonical square: vertex k (h=0) or midpoint of edge k,k+1 (h=1) */
  static const double cs[4] = {1, 0, -1, 0}, sn[4] = {0, 1, 0, -1}; int k2 = (k + 1) & 3;
  if (c == 2) return cR; double u = h ? 0.5*((c == 0 ? cs : sn)[k] + (c == 0 ? cs : sn)[k2]) : (c == 0 ? cs : sn)[k]; return imul(sR, P(u));
}
/* tab lookup re-implemented: all cells whose certified interval meets t (mod pi/2) */
static int cells_of(iv t, int *k0, int *k1) {
  if (!(t.hi - t.lo < 1.5)) return 0;
  iv Q = I(0.5*RF_PI_LO, 0.5*RF_PI_HI); double n = floor(t.lo/1.5707963267948966);
  iv lo = isub(P(t.lo), imul(P(n), Q)), hi = isub(P(t.hi), imul(P(n), Q)); double D = TG*(RF_PI_LO/180);
  int a = (int)floor(iv64_dir_div_down(lo.lo, D)), b = (int)floor(iv64_dir_div_up(hi.hi, D));
  /* every angle in [lo, hi] lies in [iD, (i+1)D] for some a <= i <= b; cells are certified on [iD - TPAD, (i+1)D + TPAD] */
  if (b - a > 200) return 0; *k0 = a; *k1 = b; return 1;
}
static int chk(const iv *x, const char *ln) {
  imat F[4]; fr(x, F); int p, d, k, h, K[4];
  if (ln[0] == 'm' && sscanf(ln + 1, "%d", &p) == 1) { if (p < 1 || p > 5) return 0; return isub(cdot(&F[PR[p][0]], &F[PR[p][1]]), icos(x[0])).lo > 0; }
  if (ln[0] == 'c' && sscanf(ln + 1, "%d", &p) == 1) { if (p < 0 || p > 5) return 0; return cdot(&F[PR[p][0]], &F[PR[p][1]]).lo > cos2r.hi; }
  if (ln[0] == 'v' && sscanf(ln + 1, "%d %d %d %d", &p, &d, &k, &h) == 4) {
    if (p < 0 || p > 5 || d < 0 || d > 1 || k < 0 || k > 3 || h < 0 || h > 1) return 0;
    int i = PR[p][0], j = PR[p][1]; int src = d ? j : i, dst = d ? i : j;   /* point of square src, tested inside square dst */
    imat M = mm(tr(F[dst]), F[src]); iv v[3] = {bpt(k, h, 0), bpt(k, h, 1), bpt(k, h, 2)}, q[3];
    for (int a = 0; a < 3; a++) q[a] = iadd(iadd(imul(M.m[a][0], v[0]), imul(M.m[a][1], v[1])), imul(M.m[a][2], v[2]));
    return insq(q).lo > 0;
  }
  if (ln[0] == 't' && sscanf(ln + 1, "%d", &p) == 1) {
    if (p < 0 || p > 5) return 0; int i = PR[p][0], j = PR[p][1]; imat G = mm(tr(F[i]), F[j]);
    iv cz = G.m[2][2], dd = cdot(&F[i], &F[j]); cz.lo = fmax(cz.lo, dd.lo); cz.hi = fmin(cz.hi, dd.hi);
    iv w = iacos(cz); if (isnan(w.lo)) return 0;
    iv be, bp; if (!iatan2(G.m[1][2], G.m[0][2], &be) || !iatan2(G.m[2][1], G.m[2][0], &bp)) return 0;
    int a0, a1, b0, b1; if (!cells_of(ineg(be), &a0, &a1) || !cells_of(ineg(bp), &b0, &b1)) return 0;
    for (int ii = a0; ii <= a1; ii++) for (int jj = b0; jj <= b1; jj++) { int u = ((ii % TN) + TN) % TN, v = ((jj % TN) + TN) % TN; if (!(w.hi < TL[u*TN + v])) return 0; }
    return 1;
  }
  if (ln[0] == 'k' && sscanf(ln + 1, "%d %d %d %d", &K[0], &K[1], &K[2], &K[3]) == 4) {
    for (int q = 0; q < 4; q++) if (K[q] < 0 || K[q] > 3) return 0;
    imat Z0 = iRzq(K[0]); imat A = mm(mm(FST[0], Z0), tr(F[0])); iv s2 = P(0);
    for (int q = 1; q < 4; q++) {
      imat Rq = mm(mm(mm(A, F[q]), iRzq(K[q])), tr(FST[q]));
      iv c = imul(isub(iadd(iadd(Rq.m[0][0], Rq.m[1][1]), Rq.m[2][2]), P(1)), P(0.5)); if (!(c.lo > 0)) return 0;   /* cos theta > 0 */
      iv s = isqrt(iadd(iadd(isqr(imul(isub(Rq.m[2][1], Rq.m[1][2]), P(0.5))), isqr(imul(isub(Rq.m[0][2], Rq.m[2][0]), P(0.5)))), isqr(imul(isub(Rq.m[1][0], Rq.m[0][1]), P(0.5)))));
      iv th = iatan(idiv(s, c)); s2 = iadd(s2, isqr(I(0, th.hi)));      /* theta = atan(sin/cos) in [0, pi/2) */
    }
    return s2.hi <= isqr(P(RHOC)).lo;
  }
  return 0;
}
typedef struct { long nodes, leaves, open, bad; } cst;
static int walk(FILE *f, iv *x, int depth, cst *s) {
  char ln[256]; if (!fgets(ln, sizeof ln, f)) { s->bad++; return 0; } s->nodes++;
  if (ln[0] == 'S') { if (depth > 420) { s->bad++; return 0; } int v = split_var(x); double m = split_mid(x, v); if (!(x[v].lo < m && m < x[v].hi)) { s->bad++; return 0; }
    iv y[9]; memcpy(y, x, sizeof y); y[v].hi = m; int ok = walk(f, y, depth + 1, s); memcpy(y, x, sizeof y); y[v].lo = m; return walk(f, y, depth + 1, s) && ok; }
  if (ln[0] == 'X') { s->open++; return 0; }
  s->leaves++; if (!chk(x, ln)) { s->bad++; return 0; } return 1;
}
static int check_file(const char *fn, iv *x, cst *s, int D0, int k, int local) {
  FILE *f = fopen(fn, "r"); if (!f) { s->bad++; return 0; } char hdr[4096]; if (!fgets(hdr, sizeof hdr, f)) { fclose(f); s->bad++; return 0; }
  char rh[32]; double rho; int d0, kk; uint64_t ub; memcpy(&ub, &R_, 8); char want[20]; sprintf(want, "%016llx", (unsigned long long)ub);
  if (sscanf(hdr, "N4GLOB 1 R %31s rho %lf", rh, &rho) != 2 || strcmp(rh, want) || rho != RHOC) { fclose(f); s->bad++; return 0; }
  if (!local) { char *q = strstr(hdr, "D0"); if (!q || sscanf(q, "D0 %d chunk %d", &d0, &kk) != 2 || d0 != D0 || kk != k) { fclose(f); s->bad++; return 0; } }
  int ok = walk(f, x, 0, s); int c; while ((c = fgetc(f)) != EOF) if (c != '\n') { ok = 0; s->bad++; break; } fclose(f); return ok;
}
/* ---- table re-certification (independent witness) ---- */
static int wit(iv a, iv b, iv w) {
  imat A, B, t1, t2; rz(a, &A); ry(w, &t1); rz(b, &t2); B = mm(t1, t2);
  imat M[2] = {mm(tr(B), A), mm(tr(A), B)};     /* points of A in B-local ; points of B in A-local */
  for (int d = 0; d < 2; d++) for (int k = 0; k < 4; k++) for (int s8 = 0; s8 < 8; s8++) {
    static const double cs[4] = {1, 0, -1, 0}, sn[4] = {0, 1, 0, -1}; double s = s8/8.0; int k2 = (k + 1) & 3;
    iv v[3] = {imul(sR, P((1-s)*cs[k] + s*cs[k2])), imul(sR, P((1-s)*sn[k] + s*sn[k2])), cR}, q[3];
    for (int r = 0; r < 3; r++) q[r] = iadd(iadd(imul(M[d].m[r][0], v[0]), imul(M[d].m[r][1], v[1])), imul(M[d].m[r][2], v[2]));
    if (insq(q).lo > 0) return 1; }
  return 0;
}
static int recert(iv a, iv b, iv w, int depth) {
  if (wit(a, b, w)) return 1; if (depth > 72) return 0;
  double wa = a.hi - a.lo, wb = b.hi - b.lo, ww = w.hi - w.lo;
  if (ww >= wa && ww >= wb) { double m = 0.5*w.lo + 0.5*w.hi; return recert(a, b, I(w.lo, m), depth+1) && recert(a, b, I(m, w.hi), depth+1); }
  if (wa >= wb) { double m = 0.5*a.lo + 0.5*a.hi; return recert(I(a.lo, m), b, w, depth+1) && recert(I(m, a.hi), b, w, depth+1); }
  double m = 0.5*b.lo + 0.5*b.hi; return recert(a, I(b.lo, m), w, depth+1) && recert(a, I(m, b.hi), w, depth+1);
}
int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: see source\n"); return 2; }
  setR(strtod(argv[2], 0)); load_table(argv[3]); double t0 = omp_get_wtime();
  if (!strcmp(argv[1], "table")) {
    long bad = 0; double D = TG*(RF_PI_LO/180);
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:bad)
    for (int i = 0; i < TN; i++) for (int j = 0; j < TN; j++) {
      iv a = I(iv64_dir_sub_down(iv64_dir_mul_down(i, D), TPAD), iv64_dir_add_up(iv64_dir_mul_up(i + 1, D), TPAD));
      iv b = I(iv64_dir_sub_down(iv64_dir_mul_down(j, D), TPAD), iv64_dir_add_up(iv64_dir_mul_up(j + 1, D), TPAD));
      double L = TL[i*TN + j]; if (L > tworlo && !recert(a, b, I(tworlo, L), 0)) { bad++;
        #pragma omp critical
        { if (bad < 5) fprintf(stderr, "cell %d %d L %.9g failed\n", i, j, L); } } }
    printf("n4global_check table: R %.17g N %d cells %d failed %ld secs %.1f => %s\n", R_, TN, TN*TN, bad, omp_get_wtime() - t0, bad ? "FAILED" : "VERIFIED");
    return bad ? 1 : 0;
  }
  load_cand_frames(argv[4], argv[5]); RHOC = strtod(argv[6], 0);
  if (!strcmp(argv[1], "local")) { iv x[9]; FILE *f = fopen(argv[7], "r"); char hdr[4096]; if (!f || !fgets(hdr, sizeof hdr, f)) return 2; fclose(f);
    char *q = strstr(hdr, "local") + 5, *e; for (int v = 0; v < 9; v++) { x[v].lo = bits2d(strtoull(q, &e, 16)); q = e; x[v].hi = bits2d(strtoull(q, &e, 16)); q = e; }
    cst s = {0}; int ok = check_file(argv[7], x, &s, 0, 0, 1);
    printf("n4global_check local: nodes %ld leaves %ld open %ld failed %ld => %s\n", s.nodes, s.leaves, s.open, s.bad, ok && !s.bad && !s.open ? "VERIFIED" : "FAILED"); return !(ok && !s.bad && !s.open); }
  const char *dir = argv[7]; int D0 = atoi(argv[8]), K0 = atoi(argv[9]), K1 = atoi(argv[10]);
  long nodes = 0, leaves = 0, open = 0, bad = 0, fails = 0, done = 0;
  #pragma omp parallel for schedule(dynamic, 1) reduction(+:nodes,leaves,open,bad,fails)
  for (int k = K0; k < K1; k++) {
    iv x[9]; chunk_box(D0, k, x); char fn[4096]; snprintf(fn, sizeof fn, "%s/c%05d.cert", dir, k); cst s = {0};
    int ok = check_file(fn, x, &s, D0, k, 0); nodes += s.nodes; leaves += s.leaves; open += s.open; bad += s.bad; fails += !ok;
    #pragma omp critical
    { done++; if (!ok || done % 64 == 0) { printf("chunk %d %s nodes %ld open %ld bad %ld [%ld/%d, %.0f s]\n", k, ok ? "ok" : "FAIL", s.nodes, s.open, s.bad, done, K1 - K0, omp_get_wtime() - t0); fflush(stdout); } }
  }
  printf("n4global_check chunks %d..%d (D0 %d): nodes %ld leaves %ld open %ld failed-leaves %ld failed-chunks %ld secs %.1f => %s\n",
         K0, K1 - 1, D0, nodes, leaves, open, bad, fails, omp_get_wtime() - t0, (!fails && !open && !bad) ? "VERIFIED" : "FAILED");
  return (!fails && !open && !bad) ? 0 : 1;
}
