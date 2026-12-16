/* n6prod_fine: n6prod_near + refined (fine) pair table, used only where plain, tab and fam leaves all fail.
   Fine leaf code (proposal): 01110 + t-escape (all ones, wOf(NT) bits) + t (wOf(NT) bits). */
/* n6prod: untrusted N=6 producer (math). Searches root boxes under realfp's directed-rounding
   semantics and writes format-5 (draft 1) certificate trees.

   Arithmetic: realfp's own kernels (c/interval64.c iv64_dir_* and the CORE-MATH directed kernels of
   c/iv64_transc.c), with the interval operations copied from RealFPMathlib/c/grid_tape.c (add, sub,
   mul via accCorner, neg, inv, div = a * inv b, sin/cos with the fast 'avoids' test and an exact
   fallback, atan, acos = [acosLo hi, acosHi lo] as Interval64/Asin.lean). Tapes are read from the
   problem text, so the producer evaluates exactly what the text says.

   argMod2 is not implemented in realfp yet; ours follows draft section 3.4.1 (charts X.lo>0,
   X.hi<0, Y.lo>0, Y.hi<0, else full) and is then WIDENED by AMARG ulps on each side, so the
   producer's index range contains the checker's for any reasonable rounding of the charts. Set
   --amarg 0 only once rfg_x_leaf exists to cross-check.

   Encodings: --enc draft1 (exactly draft 1 section 3.1) or --enc prop1 (draft 1 plus the proposed
   cut node; fam leaf one bit longer):
     prop1:  0110 [j] var inc tree   mono (unused)
             01110 t                 tab leaf
             011110 f r              fam leaf
             011111 v s tree tree    cut: split variable v (wOf d bits) at point s (2 bits):
                                     00 q1 = midF(lo, midF(lo,hi)), 01 midF(lo,hi), 10 q3 = midF(midF(lo,hi), hi);
                                     children [lo,p] then [p,hi], depth l+1.
   usage: n6prod PROBLEM5.txt TABLE.f64 ROOTS.f64 K0 K1 OUT [--depth 20] [--enc draft1|prop1]
          [--cuts] [--maxdepth 400] [--amarg 4] [--nodecap N]
   ROOTS.f64: little-endian binary64, N x d x 2 (lo, hi).  OUT.trees: one line per root.  */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#include <quadmath.h>
#include "rfx_iv.h"
static int PROB_AUTO = 0;   /* [D4] problem has the line "auto 1" */   /* vendored from realfp wip-n6mvs 9befac7: rfx_argmod2, the bit-exact reference (draft 2, E4) */

double iv64_dir_add_down(double, double); double iv64_dir_add_up(double, double);
double iv64_dir_sub_down(double, double); double iv64_dir_sub_up(double, double);
double iv64_dir_mul_down(double, double); double iv64_dir_mul_up(double, double);
double iv64_dir_div_down(double, double); double iv64_dir_div_up(double, double);
double iv64_dir_sin_down(double); double iv64_dir_sin_up(double);
double iv64_dir_cos_down(double); double iv64_dir_cos_up(double);
double iv64_dir_atan_down(double); double iv64_dir_atan_up(double);
double iv64_dir_acos_down(double); double iv64_dir_acos_up(double);

typedef struct { double lo, hi; } iv;
static const iv IV_INVALID = {NAN, NAN};
static inline int anynan(iv a, iv b) { return isnan(a.lo) || isnan(a.hi) || isnan(b.lo) || isnan(b.hi); }
static inline iv iv_add(iv a, iv b) { if (anynan(a, b)) return IV_INVALID; iv r = {iv64_dir_add_down(a.lo, b.lo), iv64_dir_add_up(a.hi, b.hi)}; return r; }
static inline iv iv_sub(iv a, iv b) { if (anynan(a, b)) return IV_INVALID; iv r = {iv64_dir_sub_down(a.lo, b.hi), iv64_dir_sub_up(a.hi, b.lo)}; return r; }
static inline void acc_corner(double x, double y, double *lo, double *hi, int *got) {
  if ((x == 0 && isinf(y)) || (y == 0 && isinf(x))) return;
  double d = iv64_dir_mul_down(x, y), u = iv64_dir_mul_up(x, y);
  if (isnan(d) || isnan(u)) return;
  if (!*got) { *lo = d; *hi = u; *got = 1; return; }
  *lo = (d < *lo) ? d : *lo; *hi = (u > *hi) ? u : *hi;
}
static inline iv iv_mul(iv a, iv b) {
  if (anynan(a, b)) return IV_INVALID;
  double lo = 0, hi = 0; int got = 0;
  acc_corner(a.lo, b.lo, &lo, &hi, &got); acc_corner(a.lo, b.hi, &lo, &hi, &got);
  acc_corner(a.hi, b.lo, &lo, &hi, &got); acc_corner(a.hi, b.hi, &lo, &hi, &got);
  if (!got) { iv w = {-INFINITY, INFINITY}; return w; }
  iv r = {lo, hi}; return r;
}
static inline iv iv_neg(iv a) { iv r = {-a.hi, -a.lo}; return r; }
static inline int contains_zero(iv a) { return !(isnan(a.lo) || isnan(a.hi)) && a.lo <= 0 && 0 <= a.hi; }
static inline iv iv_inv(iv a) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  if (contains_zero(a)) { iv w = {-INFINITY, INFINITY}; return w; }
  iv r = {iv64_dir_div_down(1.0, a.hi), iv64_dir_div_up(1.0, a.lo)}; return r;
}
static inline double fmin_l(double x, double y) { return (x < y) ? x : y; }
static inline double fmax_l(double x, double y) { return (x > y) ? x : y; }
static inline iv iv_atan(iv a) { if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID; iv r = {iv64_dir_atan_down(a.lo), iv64_dir_atan_up(a.hi)}; return r; }
static double PI_LO, PI_HI, HPI_LO, HPI_HI;
/* Interval64.acos: [acosLo a.hi, acosHi a.lo]; acosLo x = x<-1 ? pi.lo : 1<x ? 0 : acosDown x */
static inline iv iv_acos(iv a) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  double x = a.hi, y = a.lo; iv r;
  r.lo = (x < -1) ? PI_LO : (1 < x) ? 0.0 : iv64_dir_acos_down(x);
  r.hi = (y < -1) ? PI_HI : (1 < y) ? 0.0 : iv64_dir_acos_up(y);
  return r;
}
/* exact 'avoids a b c' (Trig.lean): n = floor((2a/pi - c)/4); true iff b <= (4n+c+4) pi/2.
   Quad precision (113 bits): a double is never within 2^-90 of a nonzero multiple of pi/2 here. */
static const __float128 QPI = 3.14159265358979323846264338327950288Q;
#define RFG_TWO_OVER_PI 0x1.45f306dc9c883p-1
#define RFG_DELTA 0x1p-20
/* sign of x - K*pi/2 (K integer, |K| < 2^30): double-double with an error test, quad if unsure */
static const double P1 = 0x1.921fb54442d18p+0, P2 = 0x1.1a62633145c07p-54;   /* pi/2 = P1 + P2 + O(2^-108) */
static long n_quad = 0;
static int sgn_kpi2(double x, double K) {
  double h = K * P1, l = fma(K, P1, -h);              /* K*P1 = h + l exactly */
  double t = x - h;                                    /* exact when x is near h (Sterbenz), else large */
  double d = t - (l + K * P2);
  double err = fabs(K) * 0x1p-100 + fabs(t) * 0x1p-52 + 0x1p-1000;
  if (d > err) return 1; if (d < -err) return -1;
  n_quad++;
  __float128 q = (__float128)x - (__float128)K * 1.57079632679489661923132169163975144Q;
  return q > 0 ? 1 : (q < 0 ? -1 : 0);
}
static int avoids_dd(double a, double b, int c) {
  /* n = floor((2a/pi - c)/4) = the largest n with (4n+c) pi/2 <= a */
  double n = floor((a * RFG_TWO_OVER_PI - c) * 0.25);
  while (sgn_kpi2(a, 4 * n + c) < 0) n -= 1;
  while (sgn_kpi2(a, 4 * (n + 1) + c) >= 0) n += 1;
  return sgn_kpi2(b, 4 * n + c + 4) <= 0;
}
static int avoids_exact(double a, double b, int c) {
  __float128 u = ((__float128)a * 2 / QPI - c) / 4;
  __float128 n = floorq(u);
  __float128 lim = (4 * n + c + 4) * QPI / 2;
  return (__float128)b <= lim;
}
static inline int avoids_fast(double x, double y, int c, int *res) {
  volatile double u1 = (x * RFG_TWO_OVER_PI - (double)c) * 0.25;
  volatile double u2 = (y * RFG_TWO_OVER_PI - (double)c) * 0.25;
  double n = floor(u1), f = u1 - n;
  if (!(f >= RFG_DELTA && f <= 1.0 - RFG_DELTA)) return 0;
  if (u2 <= n + 1.0 - RFG_DELTA) { *res = 1; return 1; }
  if (u2 >= n + 1.0 + RFG_DELTA) { *res = 0; return 1; }
  return 0;
}
static long n_slow_trig = 0;
static iv iv_trig(int cosine, iv a) {
  if (isnan(a.lo) || isnan(a.hi)) return IV_INVALID;
  if (isinf(a.lo) || isinf(a.hi)) { iv r = {-1.0, 1.0}; return r; }
  int okl, oku, cl = cosine ? 2 : 3, cu = cosine ? 0 : 1;
  if (!(fabs(a.lo) <= 0x1p20 && fabs(a.hi) <= 0x1p20) || !avoids_fast(a.lo, a.hi, cl, &okl) || !avoids_fast(a.lo, a.hi, cu, &oku)) {
    okl = avoids_dd(a.lo, a.hi, cl); oku = avoids_dd(a.lo, a.hi, cu); n_slow_trig++;
  }
  iv r;
  if (cosine) { r.lo = okl ? fmin_l(iv64_dir_cos_down(a.lo), iv64_dir_cos_down(a.hi)) : -1.0;
                r.hi = oku ? fmax_l(iv64_dir_cos_up(a.lo), iv64_dir_cos_up(a.hi)) : 1.0; }
  else        { r.lo = okl ? fmin_l(iv64_dir_sin_down(a.lo), iv64_dir_sin_down(a.hi)) : -1.0;
                r.hi = oku ? fmax_l(iv64_dir_sin_up(a.lo), iv64_dir_sin_up(a.hi)) : 1.0; }
  return r;
}

/* ---------- problem ---------- */
#define MAXD 32
typedef struct { int nk, nc; double *k; uint32_t *code; int nout; int out[8]; uint32_t vmask; } tape_t;
typedef struct { tape_t tp; int upper; double c; } patom_t;
typedef struct { tape_t tp; int arg[2]; } tatom_t;
typedef struct { int c, K, r; patom_t *as; double *rows; } fam_t;
static int D, NA, NT, NF, NTAB = 1;
static int wkind[MAXD], wg[MAXD]; static double wval[MAXD];
static iv BOX0[MAXD];
static patom_t *PA; static tatom_t *TA; static fam_t *FA;
static int TN0, TN1; static double THLO0, THHI0, THLO1, THHI1, ZLO;
static double *TL, *TLR, *ROWMIN, *COLMIN, GMIN, *RS; static int RSL;
static iv REG[65536];
static double *FL; static int FN = 0, FSUB = 4, FINE = 0, FSPAN = 64; static double FHLO, FHHI; static long st_fine, n_fineeval;

static char *LP; /* line cursor */
static char *nextline(void) { if (!*LP) return NULL; char *s = LP; char *e = strchr(LP, '\n'); if (e) { *e = 0; LP = e + 1; } else LP += strlen(LP); return s; }
static double hexd_u(unsigned long long u) { double x; memcpy(&x, &u, 8); return x; }
static unsigned long long bitsof(double x) { unsigned long long u; memcpy(&u, &x, 8); return u; }
static double hexd(const char *h) { uint64_t u = strtoull(h, NULL, 16); double x; memcpy(&x, &u, 8); return x; }
static void die(const char *m) { fprintf(stderr, "n6prod: %s\n", m); exit(2); }
static void read_tape(tape_t *t) {
  char *l = nextline();
  if (sscanf(l, "consts %d", &t->nk) != 1) die("consts");
  t->k = malloc(sizeof(double) * 2 * (t->nk + 1));
  for (int i = 0; i < t->nk; i++) { char a[32], b[32]; l = nextline(); sscanf(l, "%31s %31s", a, b); t->k[2*i] = hexd(a); t->k[2*i+1] = hexd(b); }
  l = nextline(); if (sscanf(l, "tape %d", &t->nc) != 1) die("tape");
  t->code = malloc(sizeof(uint32_t) * 3 * t->nc); t->vmask = 0;
  for (int i = 0; i < t->nc; i++) { unsigned o, a, b; l = nextline(); sscanf(l, "%u %u %u", &o, &a, &b); t->code[3*i] = o; t->code[3*i+1] = a; t->code[3*i+2] = b; if (o == 0 && a < 32) t->vmask |= 1u << a; }
  l = nextline(); if (sscanf(l, "outs %d", &t->nout) != 1) die("outs");
  l = nextline(); char *p = l; for (int i = 0; i < t->nout; i++) t->out[i] = (int)strtol(p, &p, 10);
}
static void read_patom(patom_t *a) {
  char *l = nextline(); char g[8], c[32];
  if (sscanf(l, "goal %7s %31s", g, c) != 2) die("goal"); a->upper = !strcmp(g, "le"); a->c = hexd(c);
  l = nextline(); /* ord 0 */
  read_tape(&a->tp);
  l = nextline(); int e; sscanf(l, "econds %d", &e); l = nextline(); int k = 0; sscanf(l, "conds %d", &k);
  for (int i = 0; i < k; i++) nextline();
}
static void read_problem(const char *fn) {
  FILE *f = fopen(fn, "rb"); if (!f) die("problem file"); fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
  char *buf = malloc(n + 1); if (fread(buf, 1, n, f) != (size_t)n) die("read"); buf[n] = 0; fclose(f); LP = buf;
  char *l = nextline(); if (strcmp(l, "realfp-grid-problem 5")) die("not a version-5 problem");
  l = nextline(); if (strcmp(l, "draft 1")) die("draft");
  l = nextline(); sscanf(l, "d %d", &D);
  l = nextline(); if (!strcmp(l, "auto 1")) { PROB_AUTO = 1; l = nextline(); }   /* [D4] auto-leaf flag line */
  if (strcmp(l, "splitrule weighted")) die("this producer implements sr = 2 only");
  l = nextline(); int nw; sscanf(l, "weights %d", &nw);
  for (int i = 0; i < D; i++) { char a[32], b[32]; l = nextline();
    if (!strncmp(l, "c ", 2)) { sscanf(l, "c %31s", a); wkind[i] = 0; wval[i] = hexd(a); }
    else { sscanf(l, "sinmax %d %31s", &wg[i], b); wkind[i] = 1; wval[i] = hexd(b); } }
  for (int i = 0; i < D; i++) { char a[32], b[32]; l = nextline(); sscanf(l, "box %31s %31s", a, b); BOX0[i].lo = hexd(a); BOX0[i].hi = hexd(b); }
  l = nextline(); sscanf(l, "atoms %d", &NA); PA = calloc(NA, sizeof(patom_t));
  for (int i = 0; i < NA; i++) read_patom(&PA[i]);
  l = nextline(); int T; sscanf(l, "tables %d", &T); NTAB = T;
  for (int i = 0; i < T; i++) { char h[80], a[32], b[32], c[32], dd[32], z[32]; int num, den; l = nextline();
    sscanf(l, "table %79s %d %d %d %d %31s %31s %31s %31s %31s", h, &TN0, &TN1, &num, &den, a, b, c, dd, z);
    THLO0 = hexd(a); THHI0 = hexd(b); THLO1 = hexd(c); THHI1 = hexd(dd); ZLO = hexd(z); }
  l = nextline(); sscanf(l, "tabatoms %d", &NT); TA = calloc(NT, sizeof(tatom_t));
  for (int i = 0; i < NT; i++) { l = nextline(); read_tape(&TA[i].tp); l = nextline(); char a0[8], a1[8]; sscanf(l, "axes %7s %7s", a0, a1); TA[i].arg[0] = !strcmp(a0, "arg"); TA[i].arg[1] = !strcmp(a1, "arg"); }
  l = nextline(); sscanf(l, "fams %d", &NF); FA = calloc(NF, sizeof(fam_t));
  for (int i = 0; i < NF; i++) { l = nextline(); sscanf(l, "fam %d %d %d", &FA[i].c, &FA[i].K, &FA[i].r);
    FA[i].as = calloc(FA[i].r, sizeof(patom_t)); for (int j = 0; j < FA[i].r; j++) read_patom(&FA[i].as[j]);
    FA[i].rows = malloc(sizeof(double) * 2 * FA[i].c * FA[i].K);
    for (int k = 0; k < FA[i].K; k++) { l = nextline(); char *p = l; for (int u = 0; u < 2 * FA[i].c; u++) { while (*p == ' ') p++; char h[17]; memcpy(h, p, 16); h[16] = 0; FA[i].rows[(size_t)k * 2 * FA[i].c + u] = hexd(h); p += 16; } } }
  l = nextline(); if (!l || strcmp(l, "end")) die("end");
}

static iv ENV[MAXD];
static int eval_tape(const tape_t *t, int upto) {
  for (int k = 0; k <= upto; k++) {
    uint32_t op = t->code[3*k], a = t->code[3*k+1], b = t->code[3*k+2];
    switch (op) {
      case 0: { iv z = {0, 0}; REG[k] = (int)a < MAXD ? ENV[a] : z; break; }
      case 1: REG[k].lo = t->k[2*a]; REG[k].hi = t->k[2*a+1]; break;
      case 2: REG[k] = iv_add(REG[a], REG[b]); break;
      case 3: REG[k] = iv_sub(REG[a], REG[b]); break;
      case 4: REG[k] = iv_mul(REG[a], REG[b]); break;
      case 5: REG[k] = iv_neg(REG[a]); break;
      case 7: REG[k] = iv_mul(REG[a], iv_inv(REG[b])); break;
      case 9: switch (b) { case 2: REG[k] = iv_trig(0, REG[a]); break; case 3: REG[k] = iv_trig(1, REG[a]); break;
                           case 4: REG[k] = iv_atan(REG[a]); break; case 12: REG[k] = iv_acos(REG[a]); break; default: return 0; } break;
      case 11: REG[k] = iv_inv(REG[a]); break;
      default: return 0;
    }
  }
  return 1;
}
static int maxout(const tape_t *t) { int m = 0; for (int i = 0; i < t->nout; i++) if (t->out[i] > m) m = t->out[i]; return m; }
static inline int goal_ok(int upper, double c, iv F) {
  if (isnan(F.lo) || isnan(F.hi) || isnan(c)) return 0;
  return upper ? (F.hi <= c) : (c <= F.lo);
}
static long n_eval = 0;
static int plain_ok(const patom_t *a) { n_eval++; if (!eval_tape(&a->tp, a->tp.out[0])) return 0; return goal_ok(a->upper, a->c, REG[a->tp.out[0]]); }

/* argMod2: draft 2 section 3.4.1, bit-exact: realfp's reference rfx_argmod2 (Y * inv X, no widening) */
static int argmod2(iv Y, iv X, iv *A) {   /* 0 = full */
  rfx_iv y = {Y.lo, Y.hi}, x = {X.lo, X.hi}, a;
  if (!rfx_argmod2(y, x, &a)) return 0;
  A->lo = a.lo; A->hi = a.hi; return 1;
}
/* index range (draft 3.4.2); returns 0 = whole axis, else kmin, kmax (span < n) */
static int idx_range(iv U, int n, double hlo, double hhi, long *kmin, long *kmax) {
  double qlo = iv64_dir_div_down(U.lo, U.lo >= 0 ? hhi : hlo);
  double qhi = iv64_dir_div_up(U.hi, U.hi >= 0 ? hlo : hhi);
  if (isnan(qlo) || isnan(qhi) || isinf(qlo) || isinf(qhi) || fabs(qlo) > 0x1p50 || fabs(qhi) > 0x1p50) return 0;
  long a = (long)floor(qlo), b = (long)floor(qhi);
  if (b - a + 1 >= n) return 0;
  *kmin = a; *kmax = b; return 1;
}
static inline long modn(long k, long n) { long m = k % n; return m < 0 ? m + n : m; }
static long n_tabeval = 0;
static int tab_ok(int t) {
  const tatom_t *a = &TA[t]; n_tabeval++;
  if (!eval_tape(&a->tp, maxout(&a->tp))) return 0;
  iv W = REG[a->tp.out[0]];
  if (isnan(W.lo) || isnan(W.hi)) return 0;
  double w = W.hi;
  if (w <= ZLO) return 1;      /* draft 2 (E3): the caps disjunct w <= zlo passes every cell */
  int whole[2]; long k0[2] = {0, 0}, k1[2] = {0, 0};
  for (int e = 0; e < 2; e++) {
    iv S = REG[a->tp.out[1 + 3*e]], Y = REG[a->tp.out[2 + 3*e]], X = REG[a->tp.out[3 + 3*e]], U;
    int n = e ? TN1 : TN0; double hlo = e ? THLO1 : THLO0, hhi = e ? THHI1 : THHI0;
    if (a->arg[e]) { iv A; if (!argmod2(Y, X, &A)) { whole[e] = 1; continue; } U = iv_sub(S, A); }
    else U = S;
    if (isnan(U.lo) || isnan(U.hi)) { whole[e] = 1; continue; }
    whole[e] = !idx_range(U, n, hlo, hhi, &k0[e], &k1[e]);
  }
  if (whole[0] && whole[1]) return w <= GMIN;
  if (whole[0]) { for (long j = k0[1]; j <= k1[1]; j++) if (!(w <= COLMIN[modn(j, TN1)])) return 0; return 1; }
  if (whole[1]) { for (long i = k0[0]; i <= k1[0]; i++) if (!(w <= ROWMIN[modn(i, TN0)])) return 0; return 1; }
  long span1 = k1[1] - k0[1] + 1; int lv = 0; while ((2L << lv) <= span1) lv++;
  long ja = modn(k0[1], TN1), jb = modn(k1[1] - (1L << lv) + 1, TN1);
  for (long i = k0[0]; i <= k1[0]; i++) { size_t ii = (size_t)modn(i, TN0) * TN1;
    const double *S = RS + (size_t)lv * TN0 * TN1 + ii;
    if (!(w <= S[ja]) || !(w <= S[jb])) return 0; }
  return 1;
}
/* fine table test (proposal): same tape, argMod2 and index rule as tab_ok, but on the refined grid n = FN with
   hlo/hhi = the coarse ones / FSUB (exact), values FL = refined entry if the parent coarse cell is refined, else the coarse
   entry (both lifted to max(L, zlo)). Whole-axis ranges and spans > FSPAN are not tried (efficiency only). */
static int fine_ok(int t) {
  const tatom_t *a = &TA[t]; n_fineeval++;
  if (!eval_tape(&a->tp, maxout(&a->tp))) return 0;
  iv W = REG[a->tp.out[0]];
  if (isnan(W.lo) || isnan(W.hi)) return 0;
  double w = W.hi;
  if (w <= ZLO) return 1;
  long k0[2], k1[2];
  for (int e = 0; e < 2; e++) {
    iv S = REG[a->tp.out[1 + 3*e]], Y = REG[a->tp.out[2 + 3*e]], X = REG[a->tp.out[3 + 3*e]], U;
    if (a->arg[e]) { iv A; if (!argmod2(Y, X, &A)) return 0; U = iv_sub(S, A); }
    else U = S;
    if (isnan(U.lo) || isnan(U.hi)) return 0;
    if (!idx_range(U, FN, FHLO, FHHI, &k0[e], &k1[e])) return 0;
    if (k1[e] - k0[e] + 1 > FSPAN) return 0;
  }
  for (long i = k0[0]; i <= k1[0]; i++) { const double *row = FL + (size_t)modn(i, FN) * FN;
    for (long j = k0[1]; j <= k1[1]; j++) if (!(w <= row[modn(j, FN)])) return 0; }
  return 1;
}
/* min of L over tab atom t's index ranges on the current ENV (NAN if unusable); also returns the
   variable index if w is a bare variable (else -1). Used for the proposed table-contraction cut. */
static long ARG_I, ARG_J, GARGI, GARGJ, *ROWARG, *COLARG;
static void locate(double m, long i0, long i1, long j0, long j1) {
  for (long i = i0; i <= i1; i++) for (long j = j0; j <= j1; j++) if (TL[(size_t)modn(i, TN0) * TN1 + modn(j, TN1)] == m) { ARG_I = modn(i, TN0); ARG_J = modn(j, TN1); return; }
  ARG_I = ARG_J = -1;
}
static double tab_range_min(int t, int *wvar) {
  const tatom_t *a = &TA[t];
  int wr = a->tp.out[0]; *wvar = (a->tp.code[3*wr] == 0) ? (int)a->tp.code[3*wr+1] : -1;
  if (*wvar < 0) return NAN;
  if (!eval_tape(&a->tp, maxout(&a->tp))) return NAN;
  int whole[2]; long k0[2] = {0, 0}, k1[2] = {0, 0};
  for (int e = 0; e < 2; e++) {
    iv S = REG[a->tp.out[1 + 3*e]], Y = REG[a->tp.out[2 + 3*e]], X = REG[a->tp.out[3 + 3*e]], U;
    int n = e ? TN1 : TN0; double hlo = e ? THLO1 : THLO0, hhi = e ? THHI1 : THHI0;
    if (a->arg[e]) { iv A; if (!argmod2(Y, X, &A)) { whole[e] = 1; continue; } U = iv_sub(S, A); }
    else U = S;
    if (isnan(U.lo) || isnan(U.hi)) { whole[e] = 1; continue; }
    whole[e] = !idx_range(U, n, hlo, hhi, &k0[e], &k1[e]);
  }
  double m = INFINITY;
  if (whole[0]) { k0[0] = 0; k1[0] = TN0 - 1; }
  if (whole[1]) { k0[1] = 0; k1[1] = TN1 - 1; }
  if (whole[0] && whole[1]) { ARG_I = GARGI; ARG_J = GARGJ; return GMIN; }
  if (whole[0]) { long bj = -1; for (long j = k0[1]; j <= k1[1]; j++) { double c = COLMIN[modn(j, TN1)]; if (c < m) { m = c; bj = modn(j, TN1); } } ARG_I = bj < 0 ? -1 : COLARG[bj]; ARG_J = bj; return m; }
  if (whole[1]) { long bi = -1; for (long i = k0[0]; i <= k1[0]; i++) { double c = ROWMIN[modn(i, TN0)]; if (c < m) { m = c; bi = modn(i, TN0); } } ARG_I = bi; ARG_J = bi < 0 ? -1 : ROWARG[bi]; return m; }
  long span1 = k1[1] - k0[1] + 1; int lv = 0; while ((2L << lv) <= span1) lv++;
  long ja = modn(k0[1], TN1), jb = modn(k1[1] - (1L << lv) + 1, TN1);
  long bi = k0[0];
  for (long i = k0[0]; i <= k1[0]; i++) { const double *S = RS + (size_t)lv * TN0 * TN1 + (size_t)modn(i, TN0) * TN1; double c = fmin(S[ja], S[jb]); if (c < m) { m = c; bi = i; } }
  locate(m, bi, bi, k0[1], k1[1]);
  return m;
}
static int fam_row_ok(int f, int r) {
  fam_t *F = &FA[f]; const double *row = F->rows + (size_t)r * 2 * F->c;
  for (int u = 0; u < F->c; u++) { ENV[D + u].lo = row[2*u]; ENV[D + u].hi = row[2*u+1]; }
  for (int j = 0; j < F->r; j++) if (!plain_ok(&F->as[j])) return 0;
  return 1;
}
/* ---------- split rule sr = 2 (reference Python of draft 3.2) ---------- */
static double PIW;
static inline double pymin(double a, double b) { return (b < a) ? b : a; }
static inline double pymax(double a, double b) { return (b > a) ? b : a; }
static double m_sin(double lo, double hi) {
  volatile double pm1 = PIW - 1.0;
  if (hi >= 1.0 && lo <= pm1) return 1.0;
  volatile double a = PIW - lo, b = PIW - hi;
  return pymin(pymax(pymin(lo, a), pymin(hi, b)), 1.0);
}
static int split_var(const iv *box, int l) {
  int best = -1; double bs = 0;
  for (int t = 0; t < D; t++) {
    int i = (l % D + t) % D; double lo = box[i].lo, hi = box[i].hi;
    if (!(lo < hi)) continue;
    volatile double wt = wkind[i] == 0 ? wval[i] : wval[i] * m_sin(box[wg[i]].lo, box[wg[i]].hi);
    volatile double wd = hi - lo; volatile double s = wd * wt;
    if (best < 0 || bs < s) { best = i; bs = s; }
  }
  return best < 0 ? l % D : best;
}
static inline double midF(double lo, double hi) { volatile double a = lo * 0.5, b = hi * 0.5; return a + b; }

/* ---------- bits ---------- */
typedef struct { uint8_t *b; size_t n, cap; } bits_t;
static bits_t BT, LB; static bits_t *CUR = &BT;
static void put(int bit) { bits_t *B = CUR; if (B->n == B->cap) { B->cap = B->cap ? 2 * B->cap : 4096; B->b = realloc(B->b, B->cap); } B->b[B->n++] = (uint8_t)bit; }
static void putn(unsigned long v, int w) { for (int i = w - 1; i >= 0; i--) put((v >> i) & 1); }
static int wOf(long n) { if (n <= 1) return 0; int w = 0; while ((1L << w) < n) w++; return w; }
static int ENC_PROP = 1, CUTS = 1, PEELHALF = 1, CONTRACT = 1, AUTO = 0, TOPMODE = 0;   /* default: prop1 with cuts and contraction (approved by Roger, Dec 12) */ static long st_contract, st_peel[3];
static int LEAFDEPTH = 0;
static char *REC; static size_t RECN, RECCAP; static long st_jobs;
static void rec_add(const char *t) { size_t n = strlen(t); if (RECN + n + 1 > RECCAP) { RECCAP = 2 * (RECN + n + 1) + 4096; REC = realloc(REC, RECCAP); } memcpy(REC + RECN, t, n); RECN += n; REC[RECN] = 0; }
/* AUTO (proposal, off by default): the second-order leaf code 010 (always bad when no plain atom has ord >= 2, as in N=6)
   means "the first plain then tab atom, in problem order, that passes". lean's draft 3 has no auto leaf, so a checker
   rejects these trees until it assigns a code. */
static void emit_plain(int j) { if (AUTO) { put(0); put(1); put(0); return; } put(0); put(0); put(0); putn(j, wOf(NA)); }
static void emit_tab(int t) { if (AUTO) { put(0); put(1); put(0); return; } put(0); put(1); put(1); put(1); put(0); putn(t, wOf(NT)); }
static void emit_fine(int t) { int w = wOf(NT); put(0); put(1); put(1); put(1); put(0); putn((1UL << w) - 1, w); putn(t, w); }
static void emit_fam(int f, int r) { put(0); put(1); put(1); put(1); put(1); if (ENC_PROP) put(0); putn(f, wOf(NF)); putn(r, wOf(FA[f].K)); }
/* cut node (prop1 plus lean's amendments): s = 3 always carries the table index field (wOf(T) bits).
   In a pass-0 'top' it is the proposed E2 form 01 v s [t i j]. */
static void emit_cut(int v, int s, long ti, long i, long j) {
  if (TOPMODE) { put(0); put(1); } else { put(0); put(1); put(1); put(1); put(1); put(1); }
  putn(v, wOf(D)); putn(s, 2);
  if (s == 3) { putn(ti, wOf(NTAB)); putn(i, wOf(TN0)); putn(j, wOf(TN1)); }
}

/* ---------- search ---------- */
static long st_nodes, st_split, st_cut, st_plain, st_tab, st_fam, st_fail, st_maxd, NODECAP;
static int MAXDEPTH = 400;
static double WFAM = 0.035;   /* collar prefilter radius (rad), set from c_W */
static int leaf_kind, leaf_idx, leaf_row;
static int order_first[64];
static int *FORD; static double *FT1, *FST;
static int cmp_t1(const void *a, const void *b) { double x = FT1[*(const int *)a], y = FT1[*(const int *)b]; return (x > y) - (x < y); }
static void fam_index(void) {
  fam_t *F = &FA[0]; FORD = malloc(sizeof(int) * F->K); FT1 = malloc(sizeof(double) * F->K); FST = malloc(sizeof(double) * 5 * F->K);
  for (int r = 0; r < F->K; r++) { const double *row = F->rows + (size_t)r * 2 * F->c; FORD[r] = r; FT1[r] = row[0];
    for (int k = 0; k < 5; k++) FST[r * 5 + k] = sin(row[4*k]); }
  qsort(FORD, F->K, sizeof(int), cmp_t1);
}
static int try_leaf(const iv *box, uint32_t vmask_only) {
  memcpy(ENV, box, sizeof(iv) * D);
  for (int q = 0; q < NA; q++) { int j = order_first[q]; if (vmask_only && !(PA[j].tp.vmask & vmask_only)) continue;
    if (plain_ok(&PA[j])) { leaf_kind = 0; leaf_idx = j; return 1; } }
  for (int t = 0; t < NT; t++) { if (vmask_only && !(TA[t].tp.vmask & vmask_only)) continue;
    if (tab_ok(t)) { leaf_kind = 1; leaf_idx = t; return 1; } }
  if (vmask_only || NF == 0) {
    if (FINE) for (int t = 0; t < NT; t++) { if (vmask_only && !(TA[t].tp.vmask & vmask_only)) continue; if (fine_ok(t)) { leaf_kind = 3; leaf_idx = t; return 1; } }
    return 0; }
  /* family: prefilter rows whose centers are near the box center (any sound choice is fine) */
  for (int k = 0; k < 5; k++) { double wt = box[3*k].hi - box[3*k].lo, wp = box[3*k+1].hi - box[3*k+1].lo; if (wt > 2 * WFAM || wp * sin(fmin(box[3*k].hi, M_PI/2)) > 4 * WFAM) return 0; }
  fam_t *F = &FA[0];
  double tm[5], pm[5], rad[5];
  for (int k = 0; k < 5; k++) { tm[k] = 0.5 * (box[3*k].lo + box[3*k].hi); pm[k] = 0.5 * (box[3*k+1].lo + box[3*k+1].hi);
    rad[k] = WFAM + 0.5 * (box[3*k].hi - box[3*k].lo) + 0.5 * (box[3*k+1].hi - box[3*k+1].lo) + 1e-6; }
  /* rows sorted by tc_1: binary search the window |tc_1 - tm_1| <= rad_1 */
  int lo = 0, hi = F->K;
  while (lo < hi) { int m = (lo + hi) / 2; if (FT1[FORD[m]] < tm[0] - rad[0]) lo = m + 1; else hi = m; }
  for (int q = lo; q < F->K && FT1[FORD[q]] <= tm[0] + rad[0]; q++) {
    int r = FORD[q]; const double *row = F->rows + (size_t)r * 2 * F->c; int near = 1;
    for (int k = 0; k < 5 && near; k++) {
      double tc = row[4*k], pc = row[4*k+2];
      double dp = pm[k] - pc; while (dp > M_PI) dp -= 2 * M_PI; while (dp < -M_PI) dp += 2 * M_PI;
      if (fabs(tm[k] - tc) > rad[k] || FST[r * 5 + k] * fabs(dp) > rad[k] + 0.01) near = 0;
    }
    if (near && fam_row_ok(0, r)) { leaf_kind = 2; leaf_idx = 0; leaf_row = r; return 1; }
  }
  if (FINE) { memcpy(ENV, box, sizeof(iv) * D); for (int t = 0; t < NT; t++) if (fine_ok(t)) { leaf_kind = 3; leaf_idx = t; return 1; } }
  return 0;
}
static void emit_leaf(void) {
  if (TOPMODE) { put(0); if (CUTS) put(0); CUR = &LB; LB.n = 0; }       /* top: a record; its job tree goes to the chunk */
  if (leaf_kind == 0) { emit_plain(leaf_idx); st_plain++; } else if (leaf_kind == 1) { emit_tab(leaf_idx); st_tab++; } else if (leaf_kind == 3) { emit_fine(leaf_idx); st_fine++; } else { emit_fam(leaf_idx, leaf_row); st_fam++; }
  if (TOPMODE) {
    while (LB.n % 4) put(0);
    CUR = &BT; char *h = malloc(LB.n / 4 + 64); int q = sprintf(h, "job %d ", LEAFDEPTH);
    for (size_t i = 0; i < LB.n; i += 4) h[q++] = "0123456789abcdef"[LB.b[i]*8 + LB.b[i+1]*4 + LB.b[i+2]*2 + LB.b[i+3]];
    h[q++] = '\n'; h[q] = 0; rec_add(h); free(h); st_jobs++;
  }
}
static int OPENAT = 0; static FILE *OPENF, *OPEND; static long st_open;
static int process_s(iv *box, int l, int sl);
static int process(iv *box, int l) { return process_s(box, l, 0); }
static int process_s(iv *box, int l, int sl) {
  st_nodes++; if (l > st_maxd) st_maxd = l;
  if (NODECAP && st_nodes > NODECAP) return 0;
  if (try_leaf(box, 0)) { LEAFDEPTH = l; emit_leaf(); return 1; }
  if (OPENAT && sl >= OPENAT) { st_open++; put(0); if (CUTS) put(0); char ob[48]; snprintf(ob, sizeof ob, "open %d\n", l); rec_add(ob);
    double o[2*MAXD]; for (int i = 0; i < D; i++) { o[2*i] = box[i].lo; o[2*i+1] = box[i].hi; } fwrite(o, sizeof(double), 2*D, OPENF); int32_t dd = l; fwrite(&dd, 4, 1, OPEND); return 1; }
  if (l >= MAXDEPTH) { st_fail++; return 0; }
  if (CUTS && CONTRACT) {
    for (int t = 0; t < NT; t++) {
      memcpy(ENV, box, sizeof(iv) * D); int v;
      double p = tab_range_min(t, &v);
      if (v < 0 || isnan(p) || !(box[v].lo < p && p < box[v].hi)) continue;
      iv piece[MAXD]; memcpy(piece, box, sizeof(iv) * D); piece[v].hi = p;
      memcpy(ENV, piece, sizeof(iv) * D);
      if (ARG_I < 0 || !tab_ok(t)) continue;    /* the lower piece must close by tab atom t */
      if (TLR[(size_t)ARG_I * TN1 + ARG_J] != p) continue;       /* the cut point is the raw table entry L[i][j] */
      st_cut++; st_contract++; emit_cut(v, 3, 0, ARG_I, ARG_J);   /* point = L[i][j] of table 0 */
      leaf_kind = 1; leaf_idx = t; LEAFDEPTH = l + 1; emit_leaf(); st_nodes++;
      iv rest[MAXD]; memcpy(rest, box, sizeof(iv) * D); rest[v].lo = p; return process_s(rest, l + 1, sl);
    }
  }
  if (CUTS) {
    /* peel: for each variable, try to close the bottom (then top) half, then quarter, by one leaf
       using only atoms that depend on that variable; the first success becomes a cut node */
    for (int v = 0; v < D; v++) {
      double lo = box[v].lo, hi = box[v].hi; if (!(lo < hi)) continue;
      double m = midF(lo, hi), q1 = midF(lo, m), q3 = midF(m, hi);
      if (!(lo < q1 && q1 < m && m < q3 && q3 < hi)) continue;
      double pts[2][2] = {{m, q1}, {m, q3}}; int sels[2][2] = {{1, 0}, {1, 2}};
      for (int side = 0; side < 2; side++) {
        for (int z = (PEELHALF ? 0 : 1); z < 2; z++) {
          double p = pts[side][z];
          iv piece[MAXD]; memcpy(piece, box, sizeof(iv) * D);
          if (side == 0) piece[v].hi = p; else piece[v].lo = p;
          if (!try_leaf(piece, 1u << v)) continue;
          int k = leaf_kind, j = leaf_idx, rr = leaf_row;
          st_cut++; st_peel[v % 3]++; emit_cut(v, sels[side][z], 0, 0, 0); LEAFDEPTH = l + 1;
          iv rest[MAXD]; memcpy(rest, box, sizeof(iv) * D);
          if (side == 0) { leaf_kind = k; leaf_idx = j; leaf_row = rr; emit_leaf(); st_nodes++; rest[v].lo = p; return process_s(rest, l + 1, sl); }
          rest[v].hi = p; int ok = process_s(rest, l + 1, sl);
          LEAFDEPTH = l + 1; leaf_kind = k; leaf_idx = j; leaf_row = rr; emit_leaf(); st_nodes++; return ok;
        }
      }
    }
  }
  int v = split_var(box, l); double m = midF(box[v].lo, box[v].hi);
  st_split++; put(1);
  iv c[MAXD]; memcpy(c, box, sizeof(iv) * D); c[v].hi = m;
  int ok1 = process_s(c, l + 1, sl + 1);
  memcpy(c, box, sizeof(iv) * D); c[v].lo = m;
  int ok2 = process_s(c, l + 1, sl + 1);
  return ok1 && ok2;
}

static int USEBOX0 = 0; static const char *DEPTHS = NULL;
/* --selftest-idx FILE: lines "ulo uhi n hlo hhi" (bits); prints W or "kmin kmax" for draft 2 section 3.4.2 */
static int selftest_idx(const char *fn) {
  FILE *f = fopen(fn, "r"); char a[40], b[40], c[40], d[40]; int n;
  while (f && fscanf(f, "%39s %39s %d %39s %39s", a, b, &n, c, d) == 5) {
    iv U = {hexd(a), hexd(b)}; long k0, k1;
    if (!idx_range(U, n, hexd(c), hexd(d), &k0, &k1)) puts("W"); else printf("%ld %ld\n", k0, k1);
  }
  return 0;
}
/* --selftest-split FILE: lean's split_vectors.txt (l, expected variable, 15 boxes, 15 weights) */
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
  printf("split vectors %d mismatches %d\n", n, bad); return bad != 0;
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
  printf("argmod2 vectors %d mismatches %d\n", n, bad); return bad != 0;
}
static const char *FINEF;
int main(int argc, char **argv) {
  if (argc > 2 && !strncmp(argv[1], "--selftest", 10)) { if (!strcmp(argv[1], "--selftest-idx")) return selftest_idx(argv[2]); if (!strcmp(argv[1], "--selftest-split")) return selftest_split(argv[2]); return selftest_am(argv[2]); }
  if (argc < 7) { fprintf(stderr, "usage: n6prod PROBLEM5 TABLE.f64 ROOTS.f64 K0 K1 OUT [opts]\n"); return 2; }
  int depth0 = 20;
  for (int i = 7; i < argc; i++) {
    if (!strcmp(argv[i], "--depth")) depth0 = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--enc")) { ENC_PROP = !strcmp(argv[++i], "prop1"); if (!ENC_PROP) CUTS = CONTRACT = 0; }   /* draft1 = no cuts, draft 1/2 grammar exactly */
    else if (!strcmp(argv[i], "--no-cuts")) CUTS = CONTRACT = 0;
    else if (!strcmp(argv[i], "--no-contract")) CONTRACT = 0;
    else if (!strcmp(argv[i], "--cuts")) { CUTS = 1; ENC_PROP = 1; }
    else if (!strcmp(argv[i], "--no-peel-half")) PEELHALF = 0;
    else if (!strcmp(argv[i], "--contract")) CONTRACT = 1;
    else if (!strcmp(argv[i], "--top")) { OPENAT = atoi(argv[++i]); TOPMODE = 1; USEBOX0 = 1; }
    else if (!strcmp(argv[i], "--auto")) AUTO = 1;
    else if (!strcmp(argv[i], "--fine")) { FINE = 1; FN = atoi(argv[++i]); FINEF = argv[++i]; }   /* --fine N FILE.f64 (dense N x N, lifted) */
    else if (!strcmp(argv[i], "--fine-span")) FSPAN = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--subtop")) { OPENAT = atoi(argv[++i]); TOPMODE = 1; }   /* near stage: top tree below ONE root (argv k0), open leaves -> subroots; not in the bulk binary */
    else if (!strcmp(argv[i], "--depths")) DEPTHS = argv[++i];
    else if (!strcmp(argv[i], "--maxdepth")) MAXDEPTH = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--nodecap")) NODECAP = atol(argv[++i]);
    else die("unknown option");
  }
  if (CUTS && !ENC_PROP) die("--cuts needs --enc prop1");
  PI_LO = hexd("400921fb54442d18"); PI_HI = hexd("400921fb54442d19"); HPI_LO = PI_LO / 2; HPI_HI = PI_HI / 2; PIW = PI_LO;
  read_problem(argv[1]);
  if (AUTO && !PROB_AUTO) die("--auto needs a problem text with the D4 flag line \"auto 1\" (grid/n6/n6.auto.problem)");
  { int q = 0; for (int j = 0; j < NA; j++) if (!PA[j].upper) order_first[q++] = j; for (int j = 0; j < NA; j++) if (PA[j].upper) order_first[q++] = j; }
  if (NF) { double c = FA[0].as[0].c; WFAM = acos(c); fam_index(); }
  FILE *f = fopen(argv[2], "rb"); if (!f) die("table"); TL = malloc(sizeof(double) * TN0 * TN1);
  if (fread(TL, sizeof(double), (size_t)TN0 * TN1, f) != (size_t)TN0 * TN1) die("table size"); fclose(f);
  TLR = malloc(sizeof(double) * TN0 * TN1); memcpy(TLR, TL, sizeof(double) * (size_t)TN0 * TN1);
  for (size_t q = 0; q < (size_t)TN0 * TN1; q++) { if (!isfinite(TL[q])) die("table entry not finite"); if (TL[q] < ZLO) TL[q] = ZLO; }   /* TL = max(L, zlo) (draft 2, E3) */
  ROWMIN = malloc(sizeof(double) * TN0); COLMIN = malloc(sizeof(double) * TN1); GMIN = INFINITY;
  for (int j = 0; j < TN1; j++) COLMIN[j] = INFINITY;
  ROWARG = malloc(sizeof(long) * TN0); COLARG = malloc(sizeof(long) * TN1);
  for (int i = 0; i < TN0; i++) { ROWMIN[i] = INFINITY; for (int j = 0; j < TN1; j++) { double x = TL[(size_t)i*TN1+j]; if (x < ROWMIN[i]) { ROWMIN[i] = x; ROWARG[i] = j; } if (x < COLMIN[j]) { COLMIN[j] = x; COLARG[j] = i; } } if (ROWMIN[i] < GMIN) { GMIN = ROWMIN[i]; GARGI = i; GARGJ = ROWARG[i]; } }
  /* producer-side range minima: RS[k][i][j] = min L[i][j .. j+2^k-1] (cyclic in j); 11 levels for n = 1200 */
  RSL = 0; while ((2L << RSL) <= TN1) RSL++; RSL++;
  RS = malloc(sizeof(double) * (size_t)RSL * TN0 * TN1); memcpy(RS, TL, sizeof(double) * (size_t)TN0 * TN1);
  for (int k = 1; k < RSL; k++) { double *P = RS + (size_t)(k-1) * TN0 * TN1, *Q = RS + (size_t)k * TN0 * TN1; long h = 1L << (k-1);
    for (int i = 0; i < TN0; i++) for (int j = 0; j < TN1; j++) { double a = P[(size_t)i*TN1 + j], b = P[(size_t)i*TN1 + (j + h) % TN1]; Q[(size_t)i*TN1 + j] = a < b ? a : b; } }
  if (FINE) { if (FN % TN0 || FN % TN1 || TN0 != TN1) die("fine size"); FSUB = FN / TN0; FHLO = THLO0 / FSUB; FHHI = THHI0 / FSUB;
    if (FHLO * FSUB != THLO0 || FHHI * FSUB != THHI0 || THLO0 != THLO1 || THHI0 != THHI1) die("fine header not exact");
    if (NT >= (1 << wOf(NT))) die("no free tab escape value");
    FL = malloc(sizeof(double) * (size_t)FN * FN); FILE *g = fopen(FINEF, "rb"); if (!g || fread(FL, sizeof(double), (size_t)FN * FN, g) != (size_t)FN * FN) die("fine file"); fclose(g);
    for (size_t q = 0; q < (size_t)FN * FN; q++) { if (!isfinite(FL[q])) die("fine entry not finite"); if (FL[q] < ZLO) FL[q] = ZLO; } }
  f = fopen(argv[3], "rb"); if (!f) die("roots"); fseek(f, 0, SEEK_END); long nb = ftell(f); fseek(f, 0, SEEK_SET);
  long N = nb / (sizeof(double) * 2 * D); double *RT = malloc(nb); if (fread(RT, 1, nb, f) != (size_t)nb) die("roots read"); fclose(f);
  long k0 = atol(argv[4]), k1 = atol(argv[5]); if (k1 > N) k1 = N;
  int32_t *RDEP = NULL; if (DEPTHS) { RDEP = malloc(4 * N); FILE *g = fopen(DEPTHS, "rb"); if (!g || fread(RDEP, 4, N, g) != (size_t)N) die("depths file"); fclose(g); }
  if (USEBOX0) { memcpy(RT, BOX0, sizeof(double) * 2 * D); k0 = 0; k1 = 1; }
  if (OPENAT) { char ofn[1024]; snprintf(ofn, sizeof ofn, "%s.open.f64", argv[6]); OPENF = fopen(ofn, "wb"); snprintf(ofn, sizeof ofn, "%s.open.depth", argv[6]); OPEND = fopen(ofn, "wb"); }
  char fn[1024]; snprintf(fn, sizeof fn, "%s.trees", argv[6]); FILE *out = fopen(fn, "w");
  long T_nodes = 0, T_fail = 0, T_bits = 0; double T_secs = 0;
  for (long k = k0; k < k1; k++) {
    iv box[MAXD]; for (int i = 0; i < D; i++) { box[i].lo = RT[(k*D + i)*2]; box[i].hi = RT[(k*D + i)*2 + 1]; }
    int d0 = RDEP ? RDEP[k] : depth0; st_jobs = 0;
    st_open = 0; st_contract = 0; st_peel[0] = st_peel[1] = st_peel[2] = 0; st_nodes = st_split = st_cut = st_plain = st_tab = st_fam = st_fail = 0; st_fine = 0; st_maxd = d0; BT.n = 0; n_eval = n_tabeval = 0;
    struct timespec a, b; clock_gettime(CLOCK_MONOTONIC, &a);
    int ok = process(box, d0);
    clock_gettime(CLOCK_MONOTONIC, &b); double secs = (b.tv_sec - a.tv_sec) + 1e-9 * (b.tv_nsec - a.tv_nsec);
    while (BT.n % 4) put(0);
    if (TOPMODE) {   /* pass 0 (chunk v5 top): OUT.top = top bits, OUT.rec = job/open records in preorder (mkchunk.py assembles the chunk) */
      char tf[1024]; snprintf(tf, sizeof tf, "%s.top", argv[6]); FILE *g = fopen(tf, "w");
      for (size_t i = 0; i < BT.n; i += 4) fputc("0123456789abcdef"[BT.b[i]*8 + BT.b[i+1]*4 + BT.b[i+2]*2 + (i+3 < BT.n ? BT.b[i+3] : 0)], g); fclose(g);
      snprintf(tf, sizeof tf, "%s.rec", argv[6]); g = fopen(tf, "w"); fwrite(REC, 1, RECN, g); fclose(g);
      fclose(OPENF); fclose(OPEND);
      printf("{\"top\": true, \"jobs\": %ld, \"opens\": %ld, \"nodes\": %ld, \"split\": %ld, \"cut\": %ld, \"contract\": %ld, \"topbits\": %zu, \"secs\": %.2f}\n", st_jobs, st_open, st_nodes, st_split, st_cut, st_contract, BT.n, secs);
      return ok ? 0 : 1;
    }
    fprintf(out, "open %ld root %ld depth %d ok %d nodes %ld split %ld cut %ld contract %ld peel_t %ld peel_psi %ld peel_sigma %ld plain %ld tab %ld fam %ld fine %ld fail %ld maxd %ld bits %zu secs %.4f evals %ld tabevals %ld hex ",
            st_open, k, d0, ok, st_nodes, st_split, st_cut, st_contract, st_peel[0], st_peel[1], st_peel[2], st_plain, st_tab, st_fam, st_fine, st_fail, st_maxd, BT.n, secs, n_eval, n_tabeval);
    for (size_t i = 0; i < BT.n; i += 4) fputc("0123456789abcdef"[BT.b[i]*8 + BT.b[i+1]*4 + BT.b[i+2]*2 + BT.b[i+3]], out);
    fputc('\n', out); fflush(out);
    T_nodes += st_nodes; T_fail += !ok; T_bits += BT.n; T_secs += secs;
  }
  fclose(out);
  printf("{\"roots\": [%ld, %ld], \"nodes\": %ld, \"failed_roots\": %ld, \"bits\": %ld, \"secs\": %.2f, \"slow_trig\": %ld, \"quad\": %ld}\n", k0, k1, T_nodes, T_fail, T_bits, T_secs, n_slow_trig, n_quad);
  return 0;
}

