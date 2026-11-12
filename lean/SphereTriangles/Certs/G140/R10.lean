module

public import SphereTriangles.Certs.G140.R10C0
public meta import SphereTriangles.Certs.G140.R10C0
public import SphereTriangles.Certs.G140.R10C1
public meta import SphereTriangles.Certs.G140.R10C1
public import SphereTriangles.Certs.G140.R10C2
public meta import SphereTriangles.Certs.G140.R10C2
public import SphereTriangles.Certs.G140.R10C3
public meta import SphereTriangles.Certs.G140.R10C3
public import SphereTriangles.Certs.G140.R10C4
public meta import SphereTriangles.Certs.G140.R10C4
public import SphereTriangles.Certs.G140.R10C5
public meta import SphereTriangles.Certs.G140.R10C5
public import SphereTriangles.Certs.G140.R10C6
public meta import SphereTriangles.Certs.G140.R10C6
public import SphereTriangles.Certs.G140.R10C7
public meta import SphereTriangles.Certs.G140.R10C7
public import SphereTriangles.Certs.G140.R10C8
public meta import SphereTriangles.Certs.G140.R10C8
public import SphereTriangles.Certs.G140.R10C9
public meta import SphereTriangles.Certs.G140.R10C9
public import SphereTriangles.Certs.G140.R10C10
public meta import SphereTriangles.Certs.G140.R10C10

@[expose] public section

open SphereTriangles.AtomGlue SphereTriangles.IV AtomCore
namespace SphereTriangles.Certs.G140.R10
open SphereTriangles.Certs.G140

def cells : List (ℚ × List (ℚ × CT)) := R10C0.ch ++ R10C1.ch ++ R10C2.ch ++ R10C3.ch ++ R10C4.ch ++ R10C5.ch ++ R10C6.ch ++ R10C7.ch ++ R10C8.ch ++ R10C9.ch ++ R10C10.ch
def f : ℚ → ℚ → CT := cellsF cells
def d0 : ℚ := (8721645763/8589934592 : ℚ)
theorem keys_ok : keysOK bs ss cells = true := by native_decide
theorem row_ok : rowOK hd w bs ss d0 f = true := rowOK_of_cells _ _ _ _ _ _ keys_ok (by
  simp only [cells, d0, cellsOK_append, R10C0.ok, R10C1.ok, R10C2.ok, R10C3.ok, R10C4.ok, R10C5.ok, R10C6.ok, R10C7.ok, R10C8.ok, R10C9.ok, R10C10.ok, Bool.and_self])
end SphereTriangles.Certs.G140.R10