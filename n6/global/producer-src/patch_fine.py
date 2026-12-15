import os
import re
s = open((os.environ['N6PROTO'] + '/producer/src/n6prod_near.c')).read()
def rep(a, b, cnt=1):
    global s
    assert s.count(a) == cnt, (a, s.count(a)); s = s.replace(a, b)
s = '/* n6prod_fine: n6prod_near + refined (fine) pair table, used only where plain, tab and fam leaves all fail.\n   Fine leaf code (proposal): 01110 + t-escape (all ones, wOf(NT) bits) + t (wOf(NT) bits). */\n' + s
rep('static iv REG[65536];', 'static iv REG[65536];\nstatic double *FL; static int FN = 0, FSUB = 4, FINE = 0, FSPAN = 64; static double FHLO, FHHI; static long st_fine, n_fineeval;')
# fine_ok after tab_ok: insert before tab_range_min comment
rep('/* min of L over tab atom t\'s index ranges', r'''/* fine table test (proposal): same tape, argMod2 and index rule as tab_ok, but on the refined grid n = FN with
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
/* min of L over tab atom t's index ranges''')
rep('''  if (vmask_only || NF == 0) return 0;
  /* family''', '''  if (vmask_only || NF == 0) {
    if (FINE) for (int t = 0; t < NT; t++) { if (vmask_only && !(TA[t].tp.vmask & vmask_only)) continue; if (fine_ok(t)) { leaf_kind = 3; leaf_idx = t; return 1; } }
    return 0; }
  /* family''')
rep('''    if (near && fam_row_ok(0, r)) { leaf_kind = 2; leaf_idx = 0; leaf_row = r; return 1; }
  }
  return 0;''', '''    if (near && fam_row_ok(0, r)) { leaf_kind = 2; leaf_idx = 0; leaf_row = r; return 1; }
  }
  if (FINE) { memcpy(ENV, box, sizeof(iv) * D); for (int t = 0; t < NT; t++) if (fine_ok(t)) { leaf_kind = 3; leaf_idx = t; return 1; } }
  return 0;''')
rep('static void emit_fam(int f, int r) {', 'static void emit_fine(int t) { int w = wOf(NT); put(0); put(1); put(1); put(1); put(0); putn((1UL << w) - 1, w); putn(t, w); }\nstatic void emit_fam(int f, int r) {')
rep('''else if (leaf_kind == 1) { emit_tab(leaf_idx); st_tab++; } else {''', '''else if (leaf_kind == 1) { emit_tab(leaf_idx); st_tab++; } else if (leaf_kind == 3) { emit_fine(leaf_idx); st_fine++; } else {''')
rep('''    else if (!strcmp(argv[i], "--auto")) AUTO = 1;''', '''    else if (!strcmp(argv[i], "--auto")) AUTO = 1;
    else if (!strcmp(argv[i], "--fine")) { FINE = 1; FN = atoi(argv[++i]); FINEF = argv[++i]; }   /* --fine N FILE.f64 (dense N x N, lifted) */
    else if (!strcmp(argv[i], "--fine-span")) FSPAN = atoi(argv[++i]);''')
rep('int main(int argc, char **argv) {', 'static const char *FINEF;\nint main(int argc, char **argv) {')
# load fine after the coarse table is read (after RS build line)
rep('''  f = fopen(argv[3], "rb"); if (!f) die("roots");''', '''  if (FINE) { if (FN % TN0 || FN % TN1 || TN0 != TN1) die("fine size"); FSUB = FN / TN0; FHLO = THLO0 / FSUB; FHHI = THHI0 / FSUB;
    if (FHLO * FSUB != THLO0 || FHHI * FSUB != THHI0 || THLO0 != THLO1 || THHI0 != THHI1) die("fine header not exact");
    if (NT >= (1 << wOf(NT))) die("no free tab escape value");
    FL = malloc(sizeof(double) * (size_t)FN * FN); FILE *g = fopen(FINEF, "rb"); if (!g || fread(FL, sizeof(double), (size_t)FN * FN, g) != (size_t)FN * FN) die("fine file"); fclose(g);
    for (size_t q = 0; q < (size_t)FN * FN; q++) { if (!isfinite(FL[q])) die("fine entry not finite"); if (FL[q] < ZLO) FL[q] = ZLO; } }
  f = fopen(argv[3], "rb"); if (!f) die("roots");''')
rep('st_nodes = st_split = st_cut = st_plain = st_tab = st_fam = st_fail = 0;', 'st_nodes = st_split = st_cut = st_plain = st_tab = st_fam = st_fail = 0; st_fine = 0;')
rep('''plain %ld tab %ld fam %ld fail %ld''', '''plain %ld tab %ld fam %ld fine %ld fail %ld''')
rep('''st_plain, st_tab, st_fam, st_fail, st_maxd, BT.n''', '''st_plain, st_tab, st_fam, st_fine, st_fail, st_maxd, BT.n''')
open((os.environ['N6PROTO'] + '/producer/src/n6prod_fine.c'), 'w').write(s); print('ok')
