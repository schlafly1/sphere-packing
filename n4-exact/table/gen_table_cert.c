/*
 * Copyright (c) 2026 Roger Schlafly. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Deterministic generator for n4-exact/table/table_90x90.cert.
 * Uses the exact same S = 2^44 pure-integer scaled interval arithmetic and
 * 2nd-order Taylor witness (H = 9/8) as FourSqExact/TableCheck.lean.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>

typedef __int128 i128;
typedef struct { i128 lo, hi; } Iv;
typedef struct { Iv x, y, z; } Iv3;

static const i128 S_INT = ((i128)1 << 44); /* 17592186044416 */

/* Floor division (Euclidean, matching Lean Int.ediv for d > 0). */
static inline i128 fdiv(i128 x, i128 d) {
  i128 q = x / d, r = x % d;
  if (r < 0) q -= 1;
  return q;
}
static inline i128 cdiv(i128 x, i128 d) {
  return -fdiv(-x, d);
}
static inline i128 imin2(i128 a, i128 b) { return a < b ? a : b; }
static inline i128 imax2(i128 a, i128 b) { return a > b ? a : b; }

static inline Iv iadd(Iv a, Iv b) { return (Iv){a.lo + b.lo, a.hi + b.hi}; }
static inline Iv isub(Iv a, Iv b) { return (Iv){a.lo - b.hi, a.hi - b.lo}; }
static inline Iv ineg(Iv a) { return (Iv){-a.hi, -a.lo}; }
static inline Iv idivNat(Iv a, i128 d) { return (Iv){fdiv(a.lo, d), cdiv(a.hi, d)}; }
static inline i128 iabsHi(Iv a) { return imax2(-a.lo, a.hi); }

static inline Iv imul(Iv a, Iv b) {
  i128 p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
  i128 lo = imin2(imin2(p1, p2), imin2(p3, p4));
  i128 hi = imax2(imax2(p1, p2), imax2(p3, p4));
  return (Iv){fdiv(lo, S_INT), cdiv(hi, S_INT)};
}

static inline Iv isqr(Iv a) {
  if (a.lo >= 0) return (Iv){fdiv(a.lo * a.lo, S_INT), cdiv(a.hi * a.hi, S_INT)};
  if (a.hi <= 0) return (Iv){fdiv(a.hi * a.hi, S_INT), cdiv(a.lo * a.lo, S_INT)};
  i128 m = imax2(-a.lo, a.hi);
  return (Iv){0, cdiv(m * m, S_INT)};
}

static inline Iv idot(Iv3 a, Iv3 b) {
  return iadd(iadd(imul(a.x, b.x), imul(a.y, b.y)), imul(a.z, b.z));
}

/* Verified enclosure of pi/2 at scale S = 2^44:
   pi/2 * 2^44 = 27633741218861.054... */
static const Iv PI_HALF_IV = {27633741218861LL, 27633741218862LL};

static void scNonnegIv(Iv t, Iv *out_c, Iv *out_s) {
  Iv t2 = isqr(t);
  Iv t3 = imul(t2, t);
  Iv t4 = isqr(t2);
  Iv t5 = imul(t4, t);
  Iv t6 = imul(t4, t2);
  Iv t7 = imul(t6, t);
  Iv t8 = isqr(t4);
  Iv t9 = imul(t8, t);
  Iv t10 = imul(t8, t2);
  Iv t11 = imul(t10, t);
  Iv t12 = imul(t8, t4);
  Iv t13 = imul(t12, t);

  Iv one = {S_INT, S_INT};
  Iv p10 = isub(iadd(isub(iadd(isub(one, idivNat(t2, 2)), idivNat(t4, 24)),
                          idivNat(t6, 720)), idivNat(t8, 40320)), idivNat(t10, 3628800));
  i128 rem12 = idivNat(t12, 479001600LL).hi;
  *out_c = (Iv){p10.lo, p10.hi + rem12};

  Iv q11 = isub(iadd(isub(iadd(isub(t, idivNat(t3, 6)), idivNat(t5, 120)),
                          idivNat(t7, 5040)), idivNat(t9, 362880)), idivNat(t11, 39916800));
  i128 rem13 = idivNat(t13, 6227020800LL).hi;
  *out_s = (Iv){q11.lo, q11.hi + rem13};
}

static void scAbsIv(Iv t, Iv *out_c, Iv *out_s) {
  if (t.lo >= 0) {
    scNonnegIv(t, out_c, out_s);
  } else if (t.hi <= 0) {
    Iv c, s;
    scNonnegIv(ineg(t), &c, &s);
    *out_c = c;
    *out_s = ineg(s);
  } else {
    Iv u = {0, imax2(-t.lo, t.hi)};
    Iv c, s;
    scNonnegIv(u, &c, &s);
    *out_c = c;
    *out_s = (Iv){-s.hi, s.hi};
  }
}

static void scHalfIv(Iv t, Iv *out_c, Iv *out_s) {
  Iv h = {fdiv(t.lo, 2), cdiv(t.hi, 2)};
  Iv c, s;
  scAbsIv(h, &c, &s);
  Iv c2 = isqr(c);
  Iv sc = imul(s, c);
  *out_c = (Iv){2 * c2.lo - S_INT, 2 * c2.hi - S_INT};
  *out_s = (Iv){2 * sc.lo, 2 * sc.hi};
}

static void scIv(Iv t, Iv *out_c, Iv *out_s) {
  if (t.lo > S_INT) {
    Iv u = isub(t, PI_HALF_IV);
    Iv c, s;
    scHalfIv(u, &c, &s);
    *out_c = ineg(s);
    *out_s = c;
  } else if (t.hi < -S_INT) {
    Iv u = iadd(t, PI_HALF_IV);
    Iv c, s;
    scHalfIv(u, &c, &s);
    *out_c = s;
    *out_s = ineg(c);
  } else {
    scHalfIv(t, out_c, out_s);
  }
}

/* Rd = 4789308093465276 / 2^52 -> Rd * 2^44 = 4789308093465276 / 256 */
static Iv SIN_RD_IV, COS_RD_IV;
static i128 TWOR_LO_S; /* floor(2*rOf(Rd) * 2^44) verified below */

static void init_constants(void) {
  i128 rd_num = 4789308093465276LL;
  Iv rd_iv = {fdiv(rd_num, 256), cdiv(rd_num, 256)};
  scIv(rd_iv, &COS_RD_IV, &SIN_RD_IV);
  /* Exact 2*rOf(Rd) = 1.8091137883759383..., * 2^44 = 31826266304792.23...
     We use 31826266304790 (clearly < 2*rOf(Rd)*2^44, easy to prove via cos). */
  TWOR_LO_S = 31826266304790LL;
}

static const int QCOS[4] = {1, 0, -1, 0};
static const int QSIN[4] = {0, 1, 0, -1};

/* Exact Lean checkLeaf */
static int checkLeaf(i128 alo, i128 ahi, i128 blo, i128 bhi, i128 wlo, i128 whi,
                     int d, int k, int s8) {
  i128 a0 = fdiv(alo + ahi, 2), ra = ahi - a0;
  i128 b0 = fdiv(blo + bhi, 2), rb = bhi - b0;
  i128 w0 = fdiv(wlo + whi, 2), rw = whi - w0;
  i128 rsum = ra + rb + rw;
  i128 rem2 = cdiv(9 * rsum * rsum, 16 * S_INT);

  i128 p0 = d ? -a0 : -b0;
  i128 q0 = d ?  w0 : -w0;
  i128 r0 = d ?  b0 :  a0;
  i128 rp = d ?  ra :  rb;
  i128 rq = rw;
  i128 rr = d ?  rb :  ra;

  Iv cp, sp, cq, sq, cr, sr;
  scIv((Iv){p0, p0}, &cp, &sp);
  scIv((Iv){q0, q0}, &cq, &sq);
  scIv((Iv){r0, r0}, &cr, &sr);

  int k2 = (k + 1) & 3;
  i128 cx = (8 - s8) * QCOS[k] + s8 * QCOS[k2];
  i128 cy = (8 - s8) * QSIN[k] + s8 * QSIN[k2];
  Iv vx = idivNat((Iv){cx >= 0 ? cx * SIN_RD_IV.lo : cx * SIN_RD_IV.hi,
                       cx >= 0 ? cx * SIN_RD_IV.hi : cx * SIN_RD_IV.lo}, 8);
  Iv vy = idivNat((Iv){cy >= 0 ? cy * SIN_RD_IV.lo : cy * SIN_RD_IV.hi,
                       cy >= 0 ? cy * SIN_RD_IV.hi : cy * SIN_RD_IV.lo}, 8);
  Iv vz = COS_RD_IV;

  Iv3 v1  = {isub(imul(cr, vx), imul(sr, vy)), iadd(imul(sr, vx), imul(cr, vy)), vz};
  Iv3 dv1 = {isub(ineg(imul(sr, vx)), imul(cr, vy)), isub(imul(cr, vx), imul(sr, vy)), {0, 0}};
  Iv3 w1  = {iadd(imul(cq, v1.x), imul(sq, v1.z)), v1.y, isub(imul(cq, v1.z), imul(sq, v1.x))};
  Iv3 dw1 = {isub(imul(cq, v1.z), imul(sq, v1.x)), {0, 0}, isub(ineg(imul(cq, v1.x)), imul(sq, v1.z))};
  Iv3 z1  = {imul(cq, dv1.x), dv1.y, ineg(imul(sq, dv1.x))};

  for (int sg1 = 0; sg1 < 2; sg1++) for (int sg2 = 0; sg2 < 2; sg2++) {
    Iv ux = sg1 ? COS_RD_IV : ineg(COS_RD_IV);
    Iv uy = sg2 ? COS_RD_IV : ineg(COS_RD_IV);
    Iv uz = SIN_RD_IV;
    Iv3 u1  = {iadd(imul(cp, ux), imul(sp, uy)), isub(imul(cp, uy), imul(sp, ux)), uz};
    Iv3 du1 = {isub(imul(cp, uy), imul(sp, ux)), isub(ineg(imul(cp, ux)), imul(sp, uy)), {0, 0}};
    Iv val = idot(u1, w1);
    Iv gp = idot(du1, w1);
    Iv gq = idot(u1, dw1);
    Iv gr = idot(u1, z1);
    i128 lin = cdiv(iabsHi(gp) * rp + iabsHi(gq) * rq + iabsHi(gr) * rr, S_INT);
    if (!(val.lo > lin + rem2)) return 0;
  }
  return 1;
}

typedef struct { char *buf; size_t len, cap; } Str;
static void str_push(Str *s, char c) {
  if (s->len + 1 >= s->cap) {
    s->cap = s->cap ? s->cap * 2 : 64;
    s->buf = (char *)realloc(s->buf, s->cap);
  }
  s->buf[s->len++] = c;
  s->buf[s->len] = '\0';
}

/* Preorder search: '!' = splitA, '#' = splitB, '$' = splitW, 48+code = leaf */
static int build_tree(i128 alo, i128 ahi, i128 blo, i128 bhi, i128 wlo, i128 whi,
                      int depth, Str *out, long *nodes, long *leaves, int *max_d) {
  (*nodes)++;
  if (depth > *max_d) *max_d = depth;
  for (int d = 0; d < 2; d++) for (int k = 0; k < 4; k++) for (int s8 = 0; s8 < 8; s8++) {
    if (checkLeaf(alo, ahi, blo, bhi, wlo, whi, d, k, s8)) {
      (*leaves)++;
      int code = (d << 5) | (k << 3) | s8;
      str_push(out, (char)(48 + code));
      return 1;
    }
  }
  if (depth > 55) return 0;
  i128 wa = ahi - alo, wb = bhi - blo, ww = whi - wlo;
  if (ww >= wa && ww >= wb) {
    i128 m = fdiv(wlo + whi, 2);
    if (!(wlo < m && m < whi)) return 0;
    str_push(out, '$');
    return build_tree(alo, ahi, blo, bhi, wlo, m, depth + 1, out, nodes, leaves, max_d) &&
           build_tree(alo, ahi, blo, bhi, m, whi, depth + 1, out, nodes, leaves, max_d);
  } else if (wa >= wb) {
    i128 m = fdiv(alo + ahi, 2);
    if (!(alo < m && m < ahi)) return 0;
    str_push(out, '!');
    return build_tree(alo, m, blo, bhi, wlo, whi, depth + 1, out, nodes, leaves, max_d) &&
           build_tree(m, ahi, blo, bhi, wlo, whi, depth + 1, out, nodes, leaves, max_d);
  } else {
    i128 m = fdiv(blo + bhi, 2);
    if (!(blo < m && m < bhi)) return 0;
    str_push(out, '#');
    return build_tree(alo, ahi, blo, m, wlo, whi, depth + 1, out, nodes, leaves, max_d) &&
           build_tree(alo, ahi, m, bhi, wlo, whi, depth + 1, out, nodes, leaves, max_d);
  }
}

/* Cell bounds matching n4TabData:
   cellD = 5030569068109113 / 2^58, tpad = 1 / 10^9.
   At scale S = 2^44:
   i * cellD * 2^44 - tpad * 2^44 = (i * 5030569068109113 * 10^9 - 2^58) / (2^14 * 10^9) */
static const i128 CELLD_NUM = 5030569068109113LL;
static const i128 SHIFT14 = ((i128)1 << 14);
static const i128 TEN9 = 1000000000LL;
static const i128 DEN_CELL = ((i128)1 << 14) * 1000000000LL;
static const i128 TPAD_NUM = ((i128)1 << 58);

static i128 cellLoI(int i) {
  return fdiv((i128)i * CELLD_NUM * TEN9 - TPAD_NUM, DEN_CELL);
}
static i128 cellHiI(int i) {
  return cdiv((i128)(i + 1) * CELLD_NUM * TEN9 + TPAD_NUM, DEN_CELL);
}

int main(void) {
  init_constants();
  printf("SIN_RD_IV = [%lld, %lld]\n", (long long)SIN_RD_IV.lo, (long long)SIN_RD_IV.hi);
  printf("COS_RD_IV = [%lld, %lld]\n", (long long)COS_RD_IV.lo, (long long)COS_RD_IV.hi);

  FILE *f = fopen("n4-exact/tab_rf_d.tab", "rb");
  if (!f) { perror("tab_rf_d.tab"); return 2; }
  char magic[8]; int TN; double TG, Rt;
  if (fread(magic, 1, 8, f) != 8 || memcmp(magic, "N4TABRF1", 8)) return 3;
  if (fread(&TN, 4, 1, f) != 1 || fread(&TG, 8, 1, f) != 1 || fread(&Rt, 8, 1, f) != 1) return 3;
  float *TL = (float *)malloc(sizeof(float) * TN * TN);
  if (fread(TL, 4, TN * TN, f) != (size_t)(TN * TN)) return 3;
  fclose(f);

  int32_t *TL_int = (int32_t *)malloc(sizeof(int32_t) * TN * TN);
  Str *trees = (Str *)calloc(TN * TN, sizeof(Str));
  long bad = 0, trivial = 0, total_nodes = 0, total_leaves = 0;
  int max_depth = 0;

  #pragma omp parallel for schedule(dynamic, 1) reduction(+:bad,trivial,total_nodes,total_leaves) reduction(max:max_depth)
  for (int idx = 0; idx < TN * TN; idx++) {
    int i = idx / TN, j = idx % TN;
    double v = (double)TL[idx] * (double)(1 << 23);
    int32_t vi = (int32_t)llround(v);
    if ((double)vi != v) { bad++; continue; }
    TL_int[idx] = vi;
    i128 whi = (i128)vi << 21; /* vi * 2^-23 * 2^44 = vi * 2^21 */
    if (whi < TWOR_LO_S) {
      trivial++;
      str_push(&trees[idx], '%');
      continue;
    }
    i128 alo = cellLoI(i), ahi = cellHiI(i);
    i128 blo = cellLoI(j), bhi = cellHiI(j);
    long n = 0, l = 0; int md = 0;
    if (!build_tree(alo, ahi, blo, bhi, TWOR_LO_S, whi, 0, &trees[idx], &n, &l, &md)) {
      bad++;
      #pragma omp critical
      fprintf(stderr, "FAILED cell (%d, %d) vi=%d\n", i, j, vi);
    }
    total_nodes += n; total_leaves += l;
    if (md > max_depth) max_depth = md;
  }

  printf("bad=%ld trivial=%ld nodes=%ld leaves=%ld max_depth=%d\n",
         bad, trivial, total_nodes, total_leaves, max_depth);
  if (bad) return 1;

  FILE *out = fopen("n4-exact/table/table_90x90.cert", "wb");
  if (!out) { perror("table_90x90.cert"); return 2; }
  for (int idx = 0; idx < TN * TN; idx++) {
    fprintf(out, "%d %s\n", TL_int[idx], trees[idx].buf);
    free(trees[idx].buf);
  }
  fclose(out);
  free(trees); free(TL_int); free(TL);
  return 0;
}
