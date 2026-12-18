/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact

/-! Axiom audit (not a default target): `lake build FourSqExactAxioms`.  Section 1 (every theorem up to `GlobalCheck.checkBoxChunk_sound`): expected `[propext, Classical.choice, Quot.sound]` (standard axioms only, no `sorryAx`, no `native_decide`).
Section 2 (`ShellCert`, `TableCert`, `exactFacts_of_global_certificates`, `exactFacts_of_global_tree`): isolated `native_decide` certificate replay (`shell_cert_ok` for the 77,745-node local shell tree, `table_cert_ok` for the 8,100-cell / 288,022-node 90×90 pair table). -/

#print axioms FourSqExact.circumradius_sOf_tOf
#print axioms FourSqExact.vert_unit
#print axioms FourSqExact.packing_mono
#print axioms FourSqExact.packing_at_of_le_circumradius
#print axioms FourSqExact.tammes4
#print axioms FourSqExact.gauge_relabel
#print axioms FourSqExact.tammes_t_sq
#print axioms FourSqExact.candVerts_unit
#print axioms FourSqExact.candVerts_adj
#print axioms FourSqExact.candVerts_diag
#print axioms FourSqExact.Rd_lt_Rstar
#print axioms FourSqExact.isPacking4_of_frameCongruent
#print axioms FourSqExact.congruentToVerts_of_frameCongruent
#print axioms FourSqExact.congruenceFacts
#print axioms FourSqExact.candidate_tight
#print axioms FourSqExact.candidate_packing
#print axioms FourSqExact.candidate_exists
#print axioms FourSqExact.n4_exists
#print axioms FourSqExact.fit_square
#print axioms FourSqExact.euler_gauge
#print axioms FourSqExact.eulerGaugeF_Rd
#print axioms FourSqExact.eulerGauge
#print axioms FourSqExact.unique_at_Rstar
#print axioms FourSqExact.no_packing_above
#print axioms FourSqExact.circumradius_le_Rstar
#print axioms FourSqExact.n4_main
#print axioms FourSqExact.searchMat_mulVec
#print axioms FourSqExact.orth_candG
#print axioms FourSqExact.cosAng_conj
#print axioms FourSqExact.sinAng_conj
#print axioms FourSqExact.collar_handoff
#print axioms FourSqExact.inCollar_handoff
#print axioms FourSqExact.frameSquare_normal
#print axioms FourSqExact.mem_interior_of_inside
#print axioms FourSqExact.bpt_closed
#print axioms FourSqExact.overlap_of_boundary
#print axioms FourSqExact.cos2r_eq
#print axioms FourSqExact.GAtom.sound
#print axioms FourSqExact.GTree.cover
#print axioms FourSqExact.cover_of_tree
#print axioms FourSqExact.weighted_leaf_sound
#print axioms FourSqExact.LTree.sound
#print axioms FourSqExact.shell_cover
#print axioms FourSqExact.center_unique
#print axioms FourSqExact.pos_of_quadratic
#print axioms FourSqExact.local_of_certificates
#print axioms FourSqExact.st_unique
#print axioms FourSqExact.exactFacts_of_certificates
#print axioms FourSqExact.four_squares_exact
#print axioms FourSqExact.rodMat_so3
#print axioms FourSqExact.rodrigues_log
#print axioms FourSqExact.rodrigues_log_norm
#print axioms FourSqExact.n4_wedge_sound
#print axioms FourSqExact.n4LocalReduction
#print axioms FourSqExact.local_of_shell_and_center
#print axioms FourSqExact.tableWitness_overlap
#print axioms FourSqExact.tableSound_of_witness
#print axioms FourSqExact.tableSound_of_cell_trees
#print axioms FourSqExact.zyz_decomp
#print axioms FourSqExact.tabHolds_of_zyz
#print axioms FourSqExact.exactFacts_of_concrete_certificates
#print axioms FourSqExact.abs_rot_dot_sub_le
#print axioms FourSqExact.abs_contact_sub_tay2_le
#print axioms FourSqExact.abs_contact_sub_tay3_le
#print axioms FourSqExact.quadForm_ge_of_ldlt
#print axioms FourSqExact.cubic_abs_le_of_slices
#print axioms FourSqExact.CenterData.M_F_eq_tbl
#print axioms FourSqExact.CenterData.C_F_eq_tbl
#print axioms FourSqExact.CenterData.M_ldlt_ok
#print axioms FourSqExact.CenterData.C_ldlt_ok
#print axioms FourSqExact.CenterData.wedge_margin_ok
#print axioms FourSqExact.CenterData.mult_pos_ok
#print axioms FourSqExact.CenterData.B4_sum_ok
#print axioms FourSqExact.hessian_bound
#print axioms FourSqExact.cubic_bound
#print axioms FourSqExact.rem4_bound
#print axioms FourSqExact.center_ball_unique

-- Step 3 soundness theorems (standard axioms only: [propext, Classical.choice, Quot.sound])
#print axioms FourSqExact.rodA_bounds
#print axioms FourSqExact.rodB_bounds
#print axioms FourSqExact.rodC_bounds
#print axioms FourSqExact.vnorm_rodMat_sub_le
#print axioms FourSqExact.vnorm_rodMat_d2_le
#print axioms FourSqExact.contact_wedge_of_center
#print axioms FourSqExact.contact_taylor_bound
#print axioms FourSqExact.ShellCheck.checkO_sound
#print axioms FourSqExact.ShellCheck.checkCExact_sound
#print axioms FourSqExact.ShellCheck.checkW_sound
#print axioms FourSqExact.ShellCheck.checkShellStr_valid

-- Step 4a soundness theorems (standard axioms only: [propext, Classical.choice, Quot.sound])
#print axioms FourSqExact.TableCheck.piHalfIv_mem
#print axioms FourSqExact.TableCheck.scIv_mem
#print axioms FourSqExact.TableCheck.cosRdIv_mem
#print axioms FourSqExact.TableCheck.sinRdIv_mem
#print axioms FourSqExact.TableCheck.tworLoS_le
#print axioms FourSqExact.TableCheck.gBranch_taylor2
#print axioms FourSqExact.TableCheck.checkLeaf_sound
#print axioms FourSqExact.TableCheck.checkTableCert_sound

-- Step 4b soundness theorems (standard axioms only: [propext, Classical.choice, Quot.sound])
#print axioms FourSqExact.GlobalCheck.rootBox64_covers_domainAt_Rd
#print axioms FourSqExact.GlobalCheck.valid_of_chunks
#print axioms FourSqExact.GlobalCheck.valid_of_subchunks
#print axioms FourSqExact.GlobalCheck.valid_of_split
#print axioms FourSqExact.GlobalCheck.scPt_mem
#print axioms FourSqExact.GlobalCheck.cosIvG_mem
#print axioms FourSqExact.GlobalCheck.sinIvG_mem
#print axioms FourSqExact.GlobalCheck.atan2Iv_sound
#print axioms FourSqExact.GlobalCheck.cellRangeIv_sound
#print axioms FourSqExact.GlobalCheck.checkMinpair_sound
#print axioms FourSqExact.GlobalCheck.checkCap_sound
#print axioms FourSqExact.GlobalCheck.checkVert_sound
#print axioms FourSqExact.GlobalCheck.checkTab_sound
#print axioms FourSqExact.GlobalCheck.checkCollar_sound
#print axioms FourSqExact.GlobalCheck.checkChunk_sound
#print axioms FourSqExact.GlobalCheck.checkChunkRange_sound
#print axioms FourSqExact.GlobalCheck.checkBoxChunk_sound

-- Section 2: isolated native_decide certificate replay (ShellCert.lean & TableCert.lean)
#print axioms FourSqExact.shell_cert_ok
#print axioms FourSqExact.n4_shell_valid
#print axioms FourSqExact.n4_local_shell_cover
#print axioms FourSqExact.n4_local_unconditional
#print axioms FourSqExact.exactFacts_of_global_certificates
#print axioms FourSqExact.table_cert_ok
#print axioms FourSqExact.n4_table_sound
#print axioms FourSqExact.exactFacts_of_global_tree
