
import os
import re,sys
p=(os.environ['N6PROTO'] + '/producer/src/n6prod.c')
s=open(p).read()
def rep(old,new,cnt=1):
    global s
    assert s.count(old)==cnt, (old[:60], s.count(old))
    s=s.replace(old,new)
rep('#include <quadmath.h>\n','#include <quadmath.h>\n#include "rfx_iv.h"   /* vendored from realfp wip-n6mvs 9befac7: rfx_argmod2, the bit-exact reference (draft 2, E4) */\n')
# argmod2 block
a=s.index('/* argMod2 (draft 3.4.1) plus the producer')
b=s.index('/* index range (draft 3.4.2)')
s=s[:a]+'''/* argMod2: draft 2 section 3.4.1, bit-exact: realfp's reference rfx_argmod2 (Y * inv X, no widening) */
static int argmod2(iv Y, iv X, iv *A) {   /* 0 = full */
  rfx_iv y = {Y.lo, Y.hi}, x = {X.lo, X.hi}, a;
  if (!rfx_argmod2(y, x, &a)) return 0;
  A->lo = a.lo; A->hi = a.hi; return 1;
}
'''+s[b:]
rep('  double w = W.hi;\n','  double w = W.hi;\n  if (w <= ZLO) return 1;      /* draft 2 (E3): the caps disjunct w <= zlo passes every cell */\n')
rep('static double *TL, *ROWMIN','static double *TL, *TLR, *ROWMIN')
rep('static int D, NA, NT, NF;','static int D, NA, NT, NF, NTAB = 1;')
rep('l = nextline(); int T; sscanf(l, "tables %d", &T);','l = nextline(); int T; sscanf(l, "tables %d", &T); NTAB = T;')
# bits section
a=s.index('typedef struct { uint8_t *b; size_t n, cap; } bits_t;')
b=s.index('/* ---------- search ---------- */')
s=s[:a]+'''typedef struct { uint8_t *b; size_t n, cap; } bits_t;
static bits_t BT, LB; static bits_t *CUR = &BT;
static void put(int bit) { bits_t *B = CUR; if (B->n == B->cap) { B->cap = B->cap ? 2 * B->cap : 4096; B->b = realloc(B->b, B->cap); } B->b[B->n++] = (uint8_t)bit; }
static void putn(unsigned long v, int w) { for (int i = w - 1; i >= 0; i--) put((v >> i) & 1); }
static int wOf(long n) { if (n <= 1) return 0; int w = 0; while ((1L << w) < n) w++; return w; }
static int ENC_PROP = 0, CUTS = 0, PEELHALF = 1, CONTRACT = 0, AUTO = 0, TOPMODE = 0; static long st_contract, st_peel[3];
static int LEAFDEPTH = 0;
static char *REC; static size_t RECN, RECCAP; static long st_jobs;
static void rec_add(const char *t) { size_t n = strlen(t); if (RECN + n + 1 > RECCAP) { RECCAP = 2 * (RECN + n + 1) + 4096; REC = realloc(REC, RECCAP); } memcpy(REC + RECN, t, n); RECN += n; REC[RECN] = 0; }
/* AUTO (proposal): the centred-leaf code 001 (unused when every plain atom has ord 0) means "the first plain
   then tab atom, in problem order, that passes". */
static void emit_plain(int j) { if (AUTO) { put(0); put(0); put(1); return; } put(0); put(0); put(0); putn(j, wOf(NA)); }
static void emit_tab(int t) { if (AUTO) { put(0); put(0); put(1); return; } put(0); put(1); put(1); put(1); put(0); putn(t, wOf(NT)); }
static void emit_fam(int f, int r) { put(0); put(1); put(1); put(1); put(1); if (ENC_PROP) put(0); putn(f, wOf(NF)); putn(r, wOf(FA[f].K)); }
/* cut node (prop1 plus lean's amendments): s = 3 always carries the table index field (wOf(T) bits).
   In a pass-0 'top' it is the proposed E2 form 01 v s [t i j]. */
static void emit_cut(int v, int s, long ti, long i, long j) {
  if (TOPMODE) { put(0); put(1); } else { put(0); put(1); put(1); put(1); put(1); put(1); }
  putn(v, wOf(D)); putn(s, 2);
  if (s == 3) { putn(ti, wOf(NTAB)); putn(i, wOf(TN0)); putn(j, wOf(TN1)); }
}

'''+s[b:]
# emit_leaf
a=s.index('static void emit_leaf(void)')
b=s.index('static int OPENAT = 0;')
s=s[:a]+'''static void emit_leaf(void) {
  if (TOPMODE) { put(0); if (CUTS) put(0); CUR = &LB; LB.n = 0; }       /* top: a record; its job tree goes to the chunk */
  if (leaf_kind == 0) { emit_plain(leaf_idx); st_plain++; } else if (leaf_kind == 1) { emit_tab(leaf_idx); st_tab++; } else { emit_fam(leaf_idx, leaf_row); st_fam++; }
  if (TOPMODE) {
    while (LB.n % 4) put(0);
    CUR = &BT; char *h = malloc(LB.n / 4 + 64); int q = sprintf(h, "job %d ", LEAFDEPTH);
    for (size_t i = 0; i < LB.n; i += 4) h[q++] = "0123456789abcdef"[LB.b[i]*8 + LB.b[i+1]*4 + LB.b[i+2]*2 + LB.b[i+3]];
    h[q++] = '\\n'; h[q] = 0; rec_add(h); free(h); st_jobs++;
  }
}
'''+s[b:]
rep('static int OPENAT = 0; static FILE *OPENF; static long st_open;','static int OPENAT = 0; static FILE *OPENF, *OPEND; static long st_open;')
rep('static int process_s(iv *box, int l, int sl) {\n  st_nodes++; if (l > st_maxd) st_maxd = l;\n  if (NODECAP && st_nodes > NODECAP) return 0;\n  if (try_leaf(box, 0)) { emit_leaf(); return 1; }',
    'static int process_s(iv *box, int l, int sl) {\n  st_nodes++; if (l > st_maxd) st_maxd = l;\n  if (NODECAP && st_nodes > NODECAP) return 0;\n  if (try_leaf(box, 0)) { LEAFDEPTH = l; emit_leaf(); return 1; }')
rep('''  if (OPENAT && sl >= OPENAT) { st_open++; put(0); put(1); put(1); put(1); put(1); put(1); put(1); /* prototype 'open' marker (chunk level) */
    double o[2*MAXD]; for (int i = 0; i < D; i++) { o[2*i] = box[i].lo; o[2*i+1] = box[i].hi; } fwrite(o, sizeof(double), 2*D, OPENF); return 1; }''',
'''  if (OPENAT && sl >= OPENAT) { st_open++; put(0); if (CUTS) put(0); char ob[48]; snprintf(ob, sizeof ob, "open %d\\n", l); rec_add(ob);
    double o[2*MAXD]; for (int i = 0; i < D; i++) { o[2*i] = box[i].lo; o[2*i+1] = box[i].hi; } fwrite(o, sizeof(double), 2*D, OPENF); int32_t dd = l; fwrite(&dd, 4, 1, OPEND); return 1; }''')
rep('''      st_cut++; st_contract++; emit_cut(v, 3); putn(ARG_I, wOf(TN0)); putn(ARG_J, wOf(TN1));   /* point = L[i][j] */
      emit_tab(t); st_tab++; st_nodes++;''','''      if (TLR[(size_t)ARG_I * TN1 + ARG_J] != p) continue;       /* the cut point is the raw table entry L[i][j] */
      st_cut++; st_contract++; emit_cut(v, 3, 0, ARG_I, ARG_J);   /* point = L[i][j] of table 0 */
      leaf_kind = 1; leaf_idx = t; LEAFDEPTH = l + 1; emit_leaf(); st_nodes++;''')
rep('st_cut++; st_peel[v % 3]++; emit_cut(v, sels[side][z]);','st_cut++; st_peel[v % 3]++; emit_cut(v, sels[side][z], 0, 0, 0); LEAFDEPTH = l + 1;')
rep('int ok = process_s(rest, l + 1, sl);\n          leaf_kind = k;','int ok = process_s(rest, l + 1, sl);\n          LEAFDEPTH = l + 1; leaf_kind = k;')
# option parsing
rep('''    else if (!strcmp(argv[i], "--open-at")) OPENAT = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--box0")) USEBOX0 = 1;
''','''    else if (!strcmp(argv[i], "--top")) { OPENAT = atoi(argv[++i]); TOPMODE = 1; USEBOX0 = 1; }
    else if (!strcmp(argv[i], "--auto")) AUTO = 1;
    else if (!strcmp(argv[i], "--depths")) DEPTHS = argv[++i];
''')
rep('    else if (!strcmp(argv[i], "--amarg")) AMARG = atoi(argv[++i]);\n','')
rep('int main(int argc, char **argv) {','static int USEBOX0 = 0; static const char *DEPTHS = NULL;\nint main(int argc, char **argv) {')
open(p,'w').write(s)
print('ok')
