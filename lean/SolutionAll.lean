/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SphereTriangles.TrianglesN2
public meta import SphereTriangles.TrianglesN2
public import SphereTriangles.SeparationBound
public meta import SphereTriangles.SeparationBound
public import SphereTriangles.N3Classify
public meta import SphereTriangles.N3Classify
public import SphereTriangles.N3Distinct
public meta import SphereTriangles.N3Distinct
public import SphereTriangles.N4Unique
public meta import SphereTriangles.N4Unique
public import SphereTriangles.Theorem
public meta import SphereTriangles.Theorem
public import SphereTriangles.LocalCertificate
public meta import SphereTriangles.LocalCertificate
public import SphereTriangles.N8Attain
public meta import SphereTriangles.N8Attain
public import SphereTriangles.N8ClassMain
public meta import SphereTriangles.N8ClassMain
public import SphereTriangles.SquaresN2
public meta import SphereTriangles.SquaresN2
public import SphereTriangles.SquaresN3
public meta import SphereTriangles.SquaresN3
public import SphereTriangles.SquaresN3Spin
public meta import SphereTriangles.SquaresN3Spin
public import SphereTriangles.SquaresN5
public meta import SphereTriangles.SquaresN5
public import SphereTriangles.SquaresN6
public meta import SphereTriangles.SquaresN6
public import SphereTriangles.SquaresN6Unique
public meta import SphereTriangles.SquaresN6Unique
public import RP2.N1
public meta import RP2.N1
public import RP2.N2Bound
public meta import RP2.N2Bound
public import RP2.N2Class
public meta import RP2.N2Class
public import RP2.N3
public meta import RP2.N3
public import RP2.N3Class
public meta import RP2.N3Class
public import RP2.N4
public meta import RP2.N4
public import RP2.N10
public meta import RP2.N10
public import SphereTriangles.N19
public meta import SphereTriangles.N19
public import SphereTriangles.N19Local
public meta import SphereTriangles.N19Local
public import N19Opt.Beats
public meta import N19Opt.Beats
public import NGonN3.Statements
public meta import NGonN3.Statements
public import NGonN3.Many.Statements
public meta import NGonN3.Many.Statements
public import NGonN3.Many.Mixed
public meta import NGonN3.Many.Mixed

/-!
Proofs of the statements in `ChallengeAll` (the Palomar entry `comparator_all.json`). Each compared
declaration is the theorem of the same name already proved in `SphereTriangles`, `RP2`, `N19Opt`
or `NGonN3`; this module re-exports those declarations.
-/

@[expose] public section
