module

public import SphereTriangles.Certs.TT3R.R0
public meta import SphereTriangles.Certs.TT3R.R0
public import SphereTriangles.Certs.TT3R.R1
public meta import SphereTriangles.Certs.TT3R.R1
public import SphereTriangles.Certs.TT3R.R2
public meta import SphereTriangles.Certs.TT3R.R2

@[expose] public section

open SphereTriangles.AtomGlue SphereTriangles.IV
namespace SphereTriangles.Certs.TT3R
def rows : List (ℚ × (ℚ → ℚ → CT)) := [(R0.d0, R0.f), (R1.d0, R1.f), (R2.d0, R2.f)]
def q : ℚ := (6428657694120869/9007199254740992 : ℚ)
theorem head_ok : headOK 19 q hd w (rows.map Prod.fst) bs ss = true := by native_decide
def T : Table := Table.ofRows 19 q hd w bs ss rows
theorem T_ok : T.ok = true := Table.ofRows_ok _ _ _ _ _ _ rows head_ok (by
  intro r hr; simp only [rows, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [R0.row_ok, R1.row_ok, R2.row_ok])
end SphereTriangles.Certs.TT3R