# Copyright (c) 2026 Roger Schlafly. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# PowerShell version of restore_n5.sh. The N = 5 proof uses native_decide, so it is outside the Palomar
# comparison; its non-module Lean sources are stored as .lean1 files. This renames them back to .lean
# (or, with -Undo, to .lean1 again).
#
#   .\scripts\restore_n5.ps1
#   .\scripts\restore_n5.ps1 -Undo
param([switch]$Undo)
$ErrorActionPreference = 'Stop'
$root = Split-Path -Parent $PSScriptRoot
$dirs = 'lean/N5Pilot', 'lean/N5Far', 'lean/N5F64', 'lean/N5Native', 'n5native/dist', 'programs/rp2_n3'
if ($Undo) { $from = '.lean'; $to = '.lean1' } else { $from = '.lean1'; $to = '.lean' }
$n = 0
foreach ($d in $dirs) {
  Get-ChildItem -Path (Join-Path $root $d) -Recurse -File -Filter "*$from" |
    Where-Object { $_.Extension -eq $from } |
    ForEach-Object {
      $target = [System.IO.Path]::ChangeExtension($_.FullName, $to)
      if (Test-Path $target) { throw "refusing to overwrite $target" }
      Move-Item -LiteralPath $_.FullName -Destination $target
      $n++
    }
}
Write-Output "renamed $n files from $from to $to"
