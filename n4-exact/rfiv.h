/* rfiv.h: interval arithmetic for the N=4 proof programs on top of realfp's directed-rounding kernels.
   + - * / sqrt : iv64_dir_*  (realfp c/interval64.c; portable RN + exact error-term backend)
   sin cos acos atan atan2 exp : iv64_dir_*_down / _up  (realfp c/iv64_transc.c: CORE-MATH correctly rounded under RD / RU)
   Interval semantics follow realfp's Interval64 (endpoint-wise directed rounding; mul by corner products).
   sin/cos: endpoint values plus the extremal points pi/2 + k pi (sin) / k pi (cos) located with an outward
   enclosure of pi; atan2 on a box not containing the origin uses the four corners (the extreme rays of the cone).
   Link with rf/librf.a; compile with -O2 -ffp-contract=off -frounding-math -fno-math-errno. */
#ifndef RFIV_H
#define RFIV_H
#include <math.h>
#include <stdint.h>
#include <string.h>
double iv64_dir_add_down(double, double); double iv64_dir_add_up(double, double);
double iv64_dir_sub_down(double, double); double iv64_dir_sub_up(double, double);
double iv64_dir_mul_down(double, double); double iv64_dir_mul_up(double, double);
double iv64_dir_div_down(double, double); double iv64_dir_div_up(double, double);
double iv64_dir_sqrt_down(double); double iv64_dir_sqrt_up(double);
double iv64_dir_sin_down(double); double iv64_dir_sin_up(double);
double iv64_dir_cos_down(double); double iv64_dir_cos_up(double);
double iv64_dir_acos_down(double); double iv64_dir_acos_up(double);
double iv64_dir_atan_down(double); double iv64_dir_atan_up(double);
double iv64_dir_atan2_down(double, double); double iv64_dir_atan2_up(double, double);
double iv64_dir_exp_down(double); double iv64_dir_exp_up(double);
double iv64_next_up(double); double iv64_next_down(double);
typedef struct { double lo, hi; } iv;
static inline double bits2d(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }
#define RF_PI_LO bits2d(0x400921fb54442d18ULL)
#define RF_PI_HI bits2d(0x400921fb54442d19ULL)
static inline iv I(double a, double b) { iv r = {a, b}; return r; }
static inline iv P(double a) { iv r = {a, a}; return r; }
static inline double up(double x) { return iv64_next_up(x); }
static inline double dn(double x) { return iv64_next_down(x); }
static inline iv iadd(iv a, iv b) { return I(iv64_dir_add_down(a.lo, b.lo), iv64_dir_add_up(a.hi, b.hi)); }
static inline iv isub(iv a, iv b) { return I(iv64_dir_sub_down(a.lo, b.hi), iv64_dir_sub_up(a.hi, b.lo)); }
static inline iv ineg(iv a) { return I(-a.hi, -a.lo); }
static inline iv imul(iv a, iv b) {
  double l = iv64_dir_mul_down(a.lo, b.lo), h = iv64_dir_mul_up(a.lo, b.lo), t;
  t = iv64_dir_mul_down(a.lo, b.hi); if (t < l) l = t; t = iv64_dir_mul_up(a.lo, b.hi); if (t > h) h = t;
  t = iv64_dir_mul_down(a.hi, b.lo); if (t < l) l = t; t = iv64_dir_mul_up(a.hi, b.lo); if (t > h) h = t;
  t = iv64_dir_mul_down(a.hi, b.hi); if (t < l) l = t; t = iv64_dir_mul_up(a.hi, b.hi); if (t > h) h = t;
  return I(l, h);
}
static inline iv isqr(iv a) {   /* a^2 (tighter than a*a when 0 in a) */
  double m = fmax(fabs(a.lo), fabs(a.hi)), n = (a.lo > 0) ? a.lo : (a.hi < 0 ? -a.hi : 0);
  return I(iv64_dir_mul_down(n, n), iv64_dir_mul_up(m, m));
}
static inline iv idiv(iv a, iv b) {   /* requires 0 not in b */
  if (b.lo <= 0 && b.hi >= 0) return I(-INFINITY, INFINITY);
  double c[4] = {iv64_dir_div_down(a.lo, b.lo), iv64_dir_div_down(a.lo, b.hi), iv64_dir_div_down(a.hi, b.lo), iv64_dir_div_down(a.hi, b.hi)};
  double d[4] = {iv64_dir_div_up(a.lo, b.lo), iv64_dir_div_up(a.lo, b.hi), iv64_dir_div_up(a.hi, b.lo), iv64_dir_div_up(a.hi, b.hi)};
  double l = c[0], h = d[0]; for (int k = 1; k < 4; k++) { if (c[k] < l) l = c[k]; if (d[k] > h) h = d[k]; }
  return I(l, h);
}
static inline iv isqrt(iv a) { return I(a.lo <= 0 ? 0 : iv64_dir_sqrt_down(a.lo), iv64_dir_sqrt_up(a.hi)); }
static inline iv iabs(iv a) { if (a.lo >= 0) return a; if (a.hi <= 0) return ineg(a); return I(0, fmax(-a.lo, a.hi)); }
static inline iv ihull(iv a, iv b) { return I(fmin(a.lo, b.lo), fmax(a.hi, b.hi)); }
static inline iv ipi(void) { return I(RF_PI_LO, RF_PI_HI); }
/* integers k with  base + k*pi  possibly in x, for t = (x - base)/pi enclosed outward */
static inline void krange(iv x, iv base, double *k0, double *k1) {
  iv t = idiv(isub(x, base), ipi()); *k0 = ceil(t.lo); *k1 = floor(t.hi);
}
static inline iv isin(iv x) {
  if (!(x.hi - x.lo < 6)) return I(-1, 1);
  double a = iv64_dir_sin_down(x.lo), b = iv64_dir_sin_down(x.hi), A = iv64_dir_sin_up(x.lo), B = iv64_dir_sin_up(x.hi);
  double lo = fmin(a, b), hi = fmax(A, B), k0, k1;
  krange(x, I(0.5*RF_PI_LO, 0.5*RF_PI_HI), &k0, &k1);      /* sin extrema at pi/2 + k pi: max for k even, min for k odd */
  for (double k = k0; k <= k1; k += 1) { if (fmod(fabs(k), 2.0) == 0) hi = 1; else lo = -1; }
  return I(fmax(lo, -1), fmin(hi, 1));
}
static inline iv icos(iv x) {
  if (!(x.hi - x.lo < 6)) return I(-1, 1);
  double a = iv64_dir_cos_down(x.lo), b = iv64_dir_cos_down(x.hi), A = iv64_dir_cos_up(x.lo), B = iv64_dir_cos_up(x.hi);
  double lo = fmin(a, b), hi = fmax(A, B), k0, k1;
  krange(x, P(0), &k0, &k1);                                 /* cos extrema at k pi */
  for (double k = k0; k <= k1; k += 1) { if (fmod(fabs(k), 2.0) == 0) hi = 1; else lo = -1; }
  return I(fmax(lo, -1), fmin(hi, 1));
}
/* acos of an enclosure of a number known to lie in [-1,1] */
static inline iv iacos(iv x) {
  double lo = fmax(x.lo, -1), hi = fmin(x.hi, 1);
  if (lo > hi) return I(NAN, NAN);
  return I(iv64_dir_acos_down(hi), iv64_dir_acos_up(lo));
}
static inline iv iatan(iv x) { return I(iv64_dir_atan_down(x.lo), iv64_dir_atan_up(x.hi)); }
static inline iv iexp(iv x) { return I(iv64_dir_exp_down(x.lo), iv64_dir_exp_up(x.hi)); }
/* angle range of the box (X,Y) (not containing 0): corners; across the negative x-axis angles of y<0 corners get +2pi */
static inline int iatan2(iv Y, iv X, iv *out) {
  if (X.lo <= 0 && X.hi >= 0 && Y.lo <= 0 && Y.hi >= 0) return 0;
  int cut = (X.hi < 0 && Y.lo < 0 && Y.hi >= 0);
  double xs[2] = {X.lo, X.hi}, ys[2] = {Y.lo, Y.hi}; double lo = INFINITY, hi = -INFINITY;
  for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) {
    double y = ys[j], x = xs[i]; if (y == 0) y = 0.0; if (x == 0) x = 0.0;   /* normalize signed zeros */
    iv t = I(iv64_dir_atan2_down(y, x), iv64_dir_atan2_up(y, x));
    if (cut && y < 0) t = iadd(t, I(2*RF_PI_LO, 2*RF_PI_HI));
    if (t.lo < lo) lo = t.lo; if (t.hi > hi) hi = t.hi;
  }
  out->lo = lo; out->hi = hi; return 1;
}
typedef struct { iv m[3][3]; } imat;
static inline imat imm(const imat *A, const imat *B) {
  imat C;
  for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) {
    iv s = imul(A->m[i][0], B->m[0][j]); s = iadd(s, imul(A->m[i][1], B->m[1][j])); C.m[i][j] = iadd(s, imul(A->m[i][2], B->m[2][j]));
  }
  return C;
}
static inline imat imT(const imat *A) { imat C; for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) C.m[i][j] = A->m[j][i]; return C; }
static inline void imv(const imat *A, const iv v[3], iv out[3]) {
  for (int i = 0; i < 3; i++) out[i] = iadd(iadd(imul(A->m[i][0], v[0]), imul(A->m[i][1], v[1])), imul(A->m[i][2], v[2]));
}
static inline iv idot(const iv a[3], const iv b[3]) { return iadd(iadd(imul(a[0], b[0]), imul(a[1], b[1])), imul(a[2], b[2])); }
static inline imat iRz(iv a) { iv c = icos(a), s = isin(a); imat M = {{{c, ineg(s), P(0)}, {s, c, P(0)}, {P(0), P(0), P(1)}}}; return M; }
static inline imat iRy(iv a) { iv c = icos(a), s = isin(a); imat M = {{{c, P(0), s}, {P(0), P(1), P(0)}, {ineg(s), P(0), c}}}; return M; }
/* hex "lo hi" big-endian bit patterns as written by cand_frames.py */
static inline double hex2d(const char *s) { uint64_t u = strtoull(s, 0, 16); return bits2d(u); }
#endif
