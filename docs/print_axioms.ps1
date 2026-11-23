# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Print the kernel axioms of the main theorems (see VERIFY.md and docs/LEAN.md), then check that every
# theorem listed uses only the three standard axioms propext, Classical.choice, Quot.sound.
# PowerShell equivalent of print_axioms.sh. Requires the lean/ toolchain on PATH and a built project.
$ErrorActionPreference = 'Stop'
$Root = Split-Path -Parent $PSScriptRoot
Set-Location (Join-Path $Root 'lean')
function Invoke-LeanStdin([string]$src) {
  $psi = New-Object System.Diagnostics.ProcessStartInfo
  $psi.FileName = 'lake'
  $psi.Arguments = 'env lean --stdin'
  $psi.WorkingDirectory = (Get-Location).Path
  $psi.RedirectStandardInput = $true
  $psi.RedirectStandardOutput = $true
  $psi.RedirectStandardError = $true
  $psi.UseShellExecute = $false
  $psi.CreateNoWindow = $true
  $p = [System.Diagnostics.Process]::Start($psi)
  $utf8 = New-Object System.Text.UTF8Encoding $false
  $writer = New-Object System.IO.StreamWriter($p.StandardInput.BaseStream, $utf8)
  $writer.Write($src.Replace("`r`n", "`n"))
  $writer.Close()
  $out = $p.StandardOutput.ReadToEnd()
  $err = $p.StandardError.ReadToEnd()
  $p.WaitForExit()
  return $out + $err
}
$src1 = @'
import SphereTriangles.Theorem
import SphereTriangles.N5Optimal
import SphereTriangles.SeparationBound
import SphereTriangles.N3Classify
import SphereTriangles.N3Distinct
import SphereTriangles.N3Rigidity
import SphereTriangles.N4Unique
import SphereTriangles.N8Octahedron
import SphereTriangles.N8Attain
import SphereTriangles.N8Twist
import SphereTriangles.N8Cover
import SphereTriangles.N8Classification
import SphereTriangles.N8ClassProof
import SphereTriangles.N8ClassMain
import SphereTriangles.SquaresN3
import SphereTriangles.SquaresN3Spin
import SphereTriangles.TrianglesN2
import SphereTriangles.SquaresN2
import SphereTriangles.SquaresN6
import SphereTriangles.SquaresN6Unique
import SphereTriangles.SquaresN5
import SphereTriangles.N19
import SphereTriangles.N19Local
import SphereTriangles.GlobalCertificate
import SphereTriangles.N3Saddles
import NGonN3
import PentagonN3
import RP2.N1
import RP2.N2Bound
import RP2.N2Class
import RP2.N3
import RP2.N3Class
import RP2.N4
import RP2.N10
import RP2.Pairwise

#print axioms SphereTriangles.n5_existence_at_optimal_angle
#print axioms SphereTriangles.n5_sharp_upper_bound
#print axioms SphereTriangles.n5_uniqueness_at_optimal_angle
#print axioms SphereTriangles.n5_equilateral_spherical_triangles_sharp_bound
#print axioms SphereTriangles.N5Shrink.exists_shrink
#print axioms SphereTriangles.N5Opt.no_packing_below
#print axioms SphereTriangles.N5Opt.congruent_of_rigid
#print axioms SphereTriangles.N5Opt.globalToLocalReduction_of_rigid
#print axioms SphereTriangles.N5Opt.sharp_bound_of_rigid
#print axioms SphereTriangles.N5Opt.nonempty_iff_of_rigid
#print axioms SphereTriangles.local_uniqueness_from_positivstellensatz
#print axioms SphereTriangles.n3_packing_cos_edge_ge
#print axioms SphereTriangles.n4_packing_cos_edge_ge
#print axioms SphereTriangles.n3_n4_sharp_bound
#print axioms SphereTriangles.n3_classification
#print axioms SphereTriangles.classI_not_map_classII
#print axioms SphereTriangles.n3_rigidity
#print axioms SphereTriangles.saddle2_not_local_min
#print axioms SphereTriangles.saddle2_yaw_not_feasible
#print axioms SphereTriangles.saddle2_not_local_min_family
#print axioms SphereTriangles.saddle2_not_local_max
#print axioms SphereTriangles.saddle2_not_local_max_neg_three_sevenths
#print axioms SphereTriangles.saddle2_not_local_max_family
#print axioms SphereTriangles.saddle2_not_local_max_nearby
#print axioms SphereTriangles.saddle2_farkas_identity
#print axioms SphereTriangles.saddle2_farkas_no_first_order_increase
#print axioms SphereTriangles.saddle2_linContact_hasDerivAt
#print axioms SphereTriangles.saddle1_root_exists
#print axioms SphereTriangles.saddle1_root_unique
#print axioms SphereTriangles.saddle1_root_existsUnique
#print axioms SphereTriangles.saddle1_yaw_not_feasible
#print axioms SphereTriangles.saddle1_not_local_min
#print axioms SphereTriangles.saddle1_not_local_min_family
#print axioms SphereTriangles.saddle1_not_local_max
#print axioms SphereTriangles.saddle1_not_local_max_neg_twelve_twentyfifths
#print axioms SphereTriangles.saddle1_not_local_max_family
#print axioms SphereTriangles.saddle1_not_local_max_nearby
#print axioms SphereTriangles.saddle1_farkas_identity
#print axioms SphereTriangles.saddle1_farkas_no_first_order_increase
#print axioms SphereTriangles.saddle1_linContact_hasDerivAt
#print axioms SphereTriangles.n4_uniqueness
#print axioms SphereTriangles.N8.n8_packing_cos_edge_nonneg
#print axioms SphereTriangles.N8.n8_sharp_bound
#print axioms SphereTriangles.N8.n8_not_unique
#print axioms SphereTriangles.N8.n8_cover
#print axioms SphereTriangles.N8.octant_det_eq_one
#print axioms SphereTriangles.N8.edgeNormal_eq_vertex
#print axioms SphereTriangles.N8.closedCone_cover
#print axioms SphereTriangles.N8.vertex_not_mem_openCone
#print axioms SphereTriangles.N8.pullTri_disjoint
#print axioms SphereTriangles.N8.pull_octant_vertex
#print axioms SphereTriangles.N8.n8_classification
#print axioms SphereTriangles.N8.n8_corner_to_corner_octahedron
#print axioms SphereTriangles.SquaresN3.n3_squares_bound
#print axioms SphereTriangles.SquaresN3.n3_squares_equality_centres
#print axioms SphereTriangles.SquaresN3.n3_squares_attained
#print axioms SphereTriangles.SquaresN3.n3_squares_forced_axis
#print axioms SphereTriangles.equilateral_edge_cos_ge_neg_half
#print axioms SphereTriangles.n2_nondegenerate_edge_cos_gt
#print axioms SphereTriangles.n2_hemispheres_disjoint_iff
#print axioms SphereTriangles.n2_triangles_hemispheres
#print axioms SphereTriangles.n2_angle_cos_iff_edge
#print axioms SphereTriangles.n2_circum_sq_at_angle_pi
#print axioms SphereTriangles.SquaresN2.n2_squares_antipodal
#print axioms SphereTriangles.SquaresN2.n2_squares_attained
#print axioms SphereTriangles.SquaresN2.n2_hemisphere_interior
#print axioms SphereTriangles.SquaresN2.n2_cos_sq_zero_iff
#print axioms SphereTriangles.SquaresN2.n2_squares_hemispheres
#print axioms SphereTriangles.N19.n19_exists
#print axioms SphereTriangles.N19Local.ico19_family
#print axioms SphereTriangles.N19Local.ico19_not_locally_optimal
#print axioms SphereTriangles.SquaresN5.no_five_pairwise_neg
#print axioms SphereTriangles.SquaresN5.n5_squares_bound
#print axioms SphereTriangles.SquaresN5.n5_squares_attained
#print axioms SphereTriangles.SquaresN5.n5_squares_sharp
#print axioms SphereTriangles.SquaresN6.n6_squares_bound
#print axioms SphereTriangles.SquaresN6.n6_squares_attained
#print axioms SphereTriangles.SquaresN6.n6_squares_cube
#print axioms SphereTriangles.SquaresN6.n6_squares_unique
#print axioms NGonN3.ngon_bound
#print axioms NGonN3.ngon_attained
#print axioms NGonN3.ngon_even_unique
#print axioms NGonN3.ngon_odd_two_classes
#print axioms NGonN3.ngon_Rstar_five
#print axioms NGonN3.n3_ngon_packing_theorem
#print axioms NGonN3.tan_Rstar
#print axioms NGonN3.tauStar_even
#print axioms NGonN3.tauStar_odd
#print axioms NGonN3.fTan_sub_half
#print axioms NGonN3.edge_normal_inner
#print axioms NGonN3.edge_normal_inner_min
#print axioms NGonN3.n3_circumradius_le
#print axioms NGonN3.n3_tan_circumradius_le
#print axioms NGonN3.n3_equality_separators
#print axioms NGonN3.n3_packing_exists
#print axioms NGonN3.n3_Rstar_isGreatest
#print axioms NGonN3.modelPoly_subset_lune
#print axioms NGonN3.modelPoly_edges_on_meridians
#print axioms NGonN3.Uv_dot_ne
#print axioms NGonN3.Uv_dot_Bax
#print axioms NGonN3.optimal_is_model
#print axioms NGonN3.n3_classes
#print axioms NGonN3.n3_even_unique
#print axioms NGonN3.n3_even_centers
#print axioms NGonN3.n3_odd_A_not_congr_B
#print axioms NGonN3.n3_odd_B_not_congr_A
#print axioms NGonN3.n3_odd_center_dots
#print axioms NGonN3.n3_odd_optimal_center_dots
#print axioms NGonN3.inradius_Rstar_even
#print axioms NGonN3.inradius_Rstar_odd_lt
#print axioms NGonN3.Rstar_three
#print axioms NGonN3.Rstar_three_arccos
#print axioms NGonN3.Rstar_four
#print axioms NGonN3.Rstar_four_arccos
#print axioms NGonN3.Rstar_five
#print axioms NGonN3.Rstar_six
#print axioms NGonN3.inradius_Rstar_six
#print axioms NGonN3.n3_three_classes
#print axioms NGonN3.n3_four_unique
#print axioms NGonN3.n3_five_classes
#print axioms NGonN3.n3_six_unique
#print axioms NGonN3.dual_cone_inequality
#print axioms NGonN3.cone_equality
#print axioms NGonN3.ngon_rigid
#print axioms NGonN3.Frame.toMatrix_mem_specialOrthogonalGroup
#print axioms NGonN3.two_ngon_hemisphere
#print axioms NGonN3.two_ngon_antipodal
#print axioms NGonN3.two_ngon_attained
#print axioms NGonN3.four_ngon_bound
#print axioms NGonN3.four_ngon_attained
#print axioms NGonN3.four_ngon_optimal_centers
#print axioms NGonN3.four_ngon_unique
#print axioms NGonN3.five_ngon_bound
#print axioms NGonN3.five_ngon_attained
#print axioms NGonN3.six_ngon_bound
#print axioms NGonN3.six_ngon_attained
#print axioms NGonN3.six_ngon_optimal_centers
#print axioms NGonN3.six_ngon_unique
#print axioms NGonN3.center_dot_bound
#print axioms NGonN3.RegularNGon.mem_openInterior_of_cap
#print axioms NGonN3.tangent_normal
#print axioms NGonN3.vertex_eq_of_center_normal
#print axioms NGonN3.congruent_of_tangent
#print axioms PentagonN3.n3_regular_pentagon_existence
#print axioms PentagonN3.n3_regular_pentagon_circumradius_le
#print axioms PentagonN3.n3_regular_pentagon_tan_circumradius_le
#print axioms PentagonN3.n3_regular_pentagon_sharp
#print axioms PentagonN3.n3_equality_separators
#print axioms PentagonN3.dual_cone_inequality_fTan
#print axioms PentagonN3.fTan_sub_half
#print axioms PentagonN3.Frame.toMatrix_mem_specialOrthogonalGroup
#print axioms PentagonN3.cone_equality
#print axioms PentagonN3.pentagon_rigid
#print axioms PentagonN3.n3_equality_models
#print axioms PentagonN3.model_FFF_isImage_icosahedral
#print axioms PentagonN3.n3_equality_classification
#print axioms PentagonN3.mixedPacking_not_congruent_icosahedral
#print axioms PentagonN3.icosahedral_not_congruent_mixedPacking
#print axioms PentagonN3.n3_equality_not_unique
#print axioms PentagonN3.n3_equality_unique_of_center_dots
#print axioms PentagonN3.frameY0_halfTurn
#print axioms PentagonN3.c3South_isImage_c3North
#print axioms PentagonN3.c3South_congruent_icosahedral
#print axioms PentagonN3.c3North_C3
#print axioms PentagonN3.c3North_profile
#print axioms PentagonN3.c3South_profile
#print axioms PentagonN3.c3_descriptions_same
#print axioms SphereTriangles.RP2.rp2_n1
#print axioms SphereTriangles.RP2.rp2_n1_degenerate
#print axioms SphereTriangles.RP2.rp2_n2_cos_nonneg
#print axioms SphereTriangles.RP2.rp2_n2_sharp_bound
#print axioms SphereTriangles.RP2.rp2_n2_classification
#print axioms SphereTriangles.RP2.rp2_cos_nonneg_of_two_le
#print axioms SphereTriangles.RP2.rp2_n3_sharp_bound
#print axioms SphereTriangles.RP2.rp2_n3_pairwise
#print axioms SphereTriangles.RP2.rp2_n3_classification
#print axioms SphereTriangles.RP2.rp2_n3_types_exclusive
#print axioms SphereTriangles.RP2.rp2_n3_types_exist
#print axioms SphereTriangles.RP2.rp2_n4_sharp_bound
#print axioms SphereTriangles.RP2.rp2_n4_octahedron
#print axioms SphereTriangles.RP2.rp2_n10_bound
#print axioms SphereTriangles.RP2.rp2_n10_sharp_bound
#print axioms SphereTriangles.RP2.rp2_pairwise_classification
'@
$src2 = @'
import N5Far.Main
import N5F64.Proof.Main
import N5Native.Sound2
import N5Native.TopTree

#print axioms N5Far.farSearchClaimRoot_of_chk
#print axioms N5Far.chk_sound
#print axioms N5Pilot.AC.claimDom_of_root
#print axioms N5Pilot.AC.root_facts
#print axioms N5F64.farSearchClaimRoot_of_chk
#print axioms N5F64.killOKd_eq
#print axioms N5F64.runStepsK_ok
#print axioms N5Native.gc_sound
#print axioms N5Native.genAndChk_sound
#print axioms N5Native.genAndChk_acc
#print axioms N5Native.gcD_sound
#print axioms N5Native.shard_acc
#print axioms N5Native.farSearchClaimRoot_of_gc
#print axioms N5Native.farSearchClaimRoot_of_halves
#print axioms N5Native.gc2_sound
#print axioms N5Native.genAndChk2_acc
'@
$out = Invoke-LeanStdin $src1
# The N = 5 checker sources are stored as .lean1 files (N = 5 uses native_decide, so it is outside the Palomar
# comparison, and these files are not Lean modules). Run scripts/restore_n5.ps1 and
# `lake build N5Comp N5Far N5F64 N5NativeSound` to include the 16 checker theorems (199 in all, else 183).
if (Test-Path 'N5Far/Main.lean') { $out += Invoke-LeanStdin $src2 }
else { Write-Output 'N = 5 checker theorems skipped: their sources are stored as .lean1 (run scripts/restore_n5.ps1 first).' }
Write-Output $out
$lines = ($out -replace "\r?\n +", ' ') -split "`n"
$n = ($lines | Where-Object { $_ -match 'depends on axioms|does not depend on any axioms' }).Count
$bad = $lines | Where-Object { $_ -match 'depends on axioms' -and $_ -notmatch 'depends on axioms: \[propext, Classical\.choice, Quot\.sound\]\s*$' }
$errs = $lines | Where-Object { $_ -match '(?i)error' }
if ($bad -or $errs) { Write-Output 'AXIOM CHECK FAILED:'; $bad; $errs; exit 1 }
Write-Output "AXIOM CHECK OK: $n theorems, each uses at most propext, Classical.choice, Quot.sound"
