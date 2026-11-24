# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# PowerShell version of restore_n5.sh. The N = 5 proof uses native_decide, so it is outside the Palomar
# comparison; its non-module Lean sources are stored as .lean1 files. This renames them back to .lean
# (or, with -Undo, to .lean1 again).
#
#   pwsh -File scripts/restore_n5.ps1          (or .\scripts\restore_n5.ps1 in a PowerShell session)
#   pwsh -File scripts/restore_n5.ps1 -Undo
#
# Tested with PowerShell 7.5.4 on Linux (round trip, idempotence, conflict check); not yet run on Windows.
param([switch]$Undo)
$ErrorActionPreference = 'Stop'
$root = Split-Path -Parent $PSScriptRoot
$dirs = 'lean/N5Pilot', 'lean/N5Far', 'lean/N5F64', 'lean/N5Native', 'n5native/dist', 'programs/rp2_n3'
if ($Undo) { $from = '.lean'; $to = '.lean1' } else { $from = '.lean1'; $to = '.lean' }
# Collect every file first and check all targets, so that a conflict leaves the tree untouched.
$files = foreach ($d in $dirs) {
  Get-ChildItem -LiteralPath (Join-Path $root $d) -Recurse -File |
    Where-Object { $_.Extension -eq $from }
}
$files = @($files)
foreach ($f in $files) {
  $target = [System.IO.Path]::ChangeExtension($f.FullName, $to)
  if (Test-Path -LiteralPath $target) { throw "refusing to overwrite $target (nothing renamed)" }
}
foreach ($f in $files) {
  Move-Item -LiteralPath $f.FullName -Destination ([System.IO.Path]::ChangeExtension($f.FullName, $to))
}
Write-Output "renamed $($files.Count) files from $from to $to"
