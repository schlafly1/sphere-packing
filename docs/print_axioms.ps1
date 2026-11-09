# Print the kernel axioms of the theorems named in docs/LEAN.md.
# PowerShell equivalent of print_axioms.sh.
# Run from anywhere. Requires the lean/ toolchain on PATH and a built or buildable project.
$ErrorActionPreference = 'Stop'
$Root = Split-Path -Parent $PSScriptRoot
Set-Location (Join-Path $Root 'lean')
$src = @'
import SphereTriangles.Theorem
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
import SphereTriangles.GlobalCertificate

#print axioms SphereTriangles.n5_existence_at_optimal_angle
#print axioms SphereTriangles.n5_sharp_upper_bound
#print axioms SphereTriangles.n5_uniqueness_at_optimal_angle
#print axioms SphereTriangles.n5_equilateral_spherical_triangles_sharp_bound
#print axioms SphereTriangles.local_uniqueness_from_positivstellensatz
#print axioms SphereTriangles.n3_packing_cos_edge_ge
#print axioms SphereTriangles.n4_packing_cos_edge_ge
#print axioms SphereTriangles.n3_n4_sharp_bound
#print axioms SphereTriangles.n3_classification
#print axioms SphereTriangles.classI_not_map_classII
#print axioms SphereTriangles.n3_rigidity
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
#print axioms SphereTriangles.SquaresN6.n6_squares_bound
#print axioms SphereTriangles.SquaresN6.n6_squares_attained
#print axioms SphereTriangles.SquaresN6.n6_squares_cube
#print axioms SphereTriangles.SquaresN6.n6_squares_unique
#print axioms SphereTriangles.example_ac3_certificate_verified
#print axioms SphereTriangles.example_ac3_infeasible
'@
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
if ($out) { Write-Output $out }
if ($err) { Write-Error $err }
exit $p.ExitCode
