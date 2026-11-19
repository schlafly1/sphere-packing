module

public import SphereTriangles.FarGenCert
public meta import SphereTriangles.FarGenCert


@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.Far SphereTriangles.AtomGlue

def sg_psi : Fin 2 → Fin 1 → ℚ := fun x0 x1 =>
  if x0.val = 0 ∧ x1.val = 0 then (3/10 : ℚ) else
  (2 : ℚ)

def sg_t : Fin 2 → Fin 1 → ℚ := fun x0 x1 =>
  if x0.val = 0 ∧ x1.val = 0 then (11/10 : ℚ) else
  (9/10 : ℚ)

def sg_phi : Fin 2 → Fin 1 → ℚ := fun x0 x1 =>
  if x0.val = 0 ∧ x1.val = 0 then (-2/5 : ℚ) else
  (7/10 : ℚ)

def sg_epsi : Fin 2 → Fin 1 → ℚ := fun x0 x1 =>
  if x0.val = 0 ∧ x1.val = 0 then (1000001/1000000000 : ℚ) else
  (1000001/1000000000 : ℚ)

def sg_et : Fin 2 → Fin 1 → ℚ := fun x0 x1 =>
  if x0.val = 0 ∧ x1.val = 0 then (1000001/1000000000 : ℚ) else
  (1000001/1000000000 : ℚ)

def sg_ephi : Fin 2 → Fin 1 → ℚ := fun x0 x1 =>
  if x0.val = 0 ∧ x1.val = 0 then (1000001/1000000000 : ℚ) else
  (1000001/1000000000 : ℚ)

def sg_A : Fin 2 → Fin 2 → Fin 1 → Fin 1 → ℚ := fun x0 x1 x2 x3 =>
  if x0.val = 0 ∧ x1.val = 1 ∧ x2.val = 0 ∧ x3.val = 0 then (985609/375000 : ℚ) else
  (-8161777/3000000 : ℚ)

def sg_D : Fin 2 → Fin 2 → Fin 1 → Fin 1 → ℚ := fun x0 x1 x2 x3 =>
  if x0.val = 0 ∧ x1.val = 1 ∧ x2.val = 0 ∧ x3.val = 0 then (4132751/3000000 : ℚ) else
  (4132751/3000000 : ℚ)

def sg_B : Fin 2 → Fin 2 → Fin 1 → Fin 1 → ℚ := fun x0 x1 x2 x3 =>
  if x0.val = 0 ∧ x1.val = 1 ∧ x2.val = 0 ∧ x3.val = 0 then (-421/1000 : ℚ) else
  (256651/500000 : ℚ)

def sg_eta : Fin 2 → Fin 2 → Fin 1 → Fin 1 → ℚ := fun x0 x1 x2 x3 =>
  if x0.val = 0 ∧ x1.val = 1 ∧ x2.val = 0 ∧ x3.val = 0 then (17499/50000000000 : ℚ) else
  (292461/1000000000000 : ℚ)

def sg_w : Fin 2 → Fin 2 → Fin 1 → Fin 1 → ℚ := fun x0 x1 x2 x3 =>
  if x0.val = 0 ∧ x1.val = 1 ∧ x2.val = 0 ∧ x3.val = 0 then (300017799/50000000000 : ℚ) else
  (6000298461/1000000000000 : ℚ)

def sg_eb : Fin 2 → Fin 2 → Fin 1 → Fin 1 → ℚ := fun x0 x1 x2 x3 =>
  if x0.val = 0 ∧ x1.val = 1 ∧ x2.val = 0 ∧ x3.val = 0 then (28277/1000000 : ℚ) else
  (7069/250000 : ℚ)

def sg_ed : Fin 2 → Fin 2 → Fin 1 → Fin 1 → ℚ := fun x0 x1 x2 x3 =>
  if x0.val = 0 ∧ x1.val = 1 ∧ x2.val = 0 ∧ x3.val = 0 then (300017799/50000000000 : ℚ) else
  (6000298461/1000000000000 : ℚ)

def sg_es : Fin 2 → Fin 2 → Fin 1 → Fin 1 → ℚ := fun x0 x1 x2 x3 =>
  if x0.val = 0 ∧ x1.val = 1 ∧ x2.val = 0 ∧ x3.val = 0 then (28277/1000000 : ℚ) else
  (7069/250000 : ℚ)

def sg_mA : Fin 2 → Fin 2 → Fin 1 → Fin 1 → ℤ := fun x0 x1 x2 x3 =>
  if x0.val = 0 ∧ x1.val = 1 ∧ x2.val = 0 ∧ x3.val = 0 then (1 : ℤ) else
  (-2 : ℤ)

def sg_mB : Fin 2 → Fin 2 → Fin 1 → Fin 1 → ℤ := fun x0 x1 x2 x3 =>
  if x0.val = 0 ∧ x1.val = 1 ∧ x2.val = 0 ∧ x3.val = 0 then (1 : ℤ) else
  (0 : ℤ)

def sg_cb : Fin 2 → Fin 2 → Fin 1 → Fin 1 → List QBox := fun x0 x1 x2 x3 =>
  if x0.val = 0 ∧ x1.val = 1 ∧ x2.val = 0 ∧ x3.val = 0 then [⟨(-332071/125000 : ℚ), (-2600013/1000000 : ℚ), (1371583/1000000 : ℚ), (276717/200000 : ℚ), (-449277/1000000 : ℚ), (-392723/1000000 : ℚ)⟩, ⟨(-332071/125000 : ℚ), (-2600013/1000000 : ℚ), (1371583/1000000 : ℚ), (276717/200000 : ℚ), (1645117/1000000 : ℚ), (1701673/1000000 : ℚ)⟩, ⟨(-332071/125000 : ℚ), (-2600013/1000000 : ℚ), (1371583/1000000 : ℚ), (276717/200000 : ℚ), (467439/125000 : ℚ), (949017/250000 : ℚ)⟩, ⟨(-562173/1000000 : ℚ), (-252809/500000 : ℚ), (1371583/1000000 : ℚ), (276717/200000 : ℚ), (-449277/1000000 : ℚ), (-392723/1000000 : ℚ)⟩, ⟨(-562173/1000000 : ℚ), (-252809/500000 : ℚ), (1371583/1000000 : ℚ), (276717/200000 : ℚ), (1645117/1000000 : ℚ), (1701673/1000000 : ℚ)⟩, ⟨(-562173/1000000 : ℚ), (-252809/500000 : ℚ), (1371583/1000000 : ℚ), (276717/200000 : ℚ), (467439/125000 : ℚ), (949017/250000 : ℚ)⟩, ⟨(1532221/1000000 : ℚ), (1588777/1000000 : ℚ), (1371583/1000000 : ℚ), (276717/200000 : ℚ), (-449277/1000000 : ℚ), (-392723/1000000 : ℚ)⟩, ⟨(1532221/1000000 : ℚ), (1588777/1000000 : ℚ), (1371583/1000000 : ℚ), (276717/200000 : ℚ), (1645117/1000000 : ℚ), (1701673/1000000 : ℚ)⟩, ⟨(1532221/1000000 : ℚ), (1588777/1000000 : ℚ), (1371583/1000000 : ℚ), (276717/200000 : ℚ), (467439/125000 : ℚ), (949017/250000 : ℚ)⟩] else
  [⟨(-359087/100000 : ℚ), (-706863/200000 : ℚ), (1371583/1000000 : ℚ), (43237/31250 : ℚ), (-160937/100000 : ℚ), (-97051/62500 : ℚ)⟩, ⟨(-359087/100000 : ℚ), (-706863/200000 : ℚ), (1371583/1000000 : ℚ), (43237/31250 : ℚ), (242513/500000 : ℚ), (270789/500000 : ℚ)⟩, ⟨(-359087/100000 : ℚ), (-706863/200000 : ℚ), (1371583/1000000 : ℚ), (43237/31250 : ℚ), (128971/50000 : ℚ), (1317987/500000 : ℚ)⟩, ⟨(-59859/40000 : ℚ), (-1439921/1000000 : ℚ), (1371583/1000000 : ℚ), (43237/31250 : ℚ), (-160937/100000 : ℚ), (-97051/62500 : ℚ)⟩, ⟨(-59859/40000 : ℚ), (-1439921/1000000 : ℚ), (1371583/1000000 : ℚ), (43237/31250 : ℚ), (242513/500000 : ℚ), (270789/500000 : ℚ)⟩, ⟨(-59859/40000 : ℚ), (-1439921/1000000 : ℚ), (1371583/1000000 : ℚ), (43237/31250 : ℚ), (128971/50000 : ℚ), (1317987/500000 : ℚ)⟩, ⟨(597921/1000000 : ℚ), (327237/500000 : ℚ), (1371583/1000000 : ℚ), (43237/31250 : ℚ), (-160937/100000 : ℚ), (-97051/62500 : ℚ)⟩, ⟨(597921/1000000 : ℚ), (327237/500000 : ℚ), (1371583/1000000 : ℚ), (43237/31250 : ℚ), (242513/500000 : ℚ), (270789/500000 : ℚ)⟩, ⟨(597921/1000000 : ℚ), (327237/500000 : ℚ), (1371583/1000000 : ℚ), (43237/31250 : ℚ), (128971/50000 : ℚ), (1317987/500000 : ℚ)⟩]

theorem sg_genOK : genOK sg_psi sg_t sg_phi sg_epsi sg_et sg_ephi sg_A sg_D sg_B sg_eta sg_w sg_eb sg_ed sg_es sg_mA sg_mB sg_cb = true := by
  native_decide

/-- End to end for this table: only `hbox` (bin semantics) and `hu` (unary cover) remain. -/
theorem sg_boxCoverMod {Cfg : Type} (T : Table) (S : Poses Cfg 2)
    (hdr : ∀ c i j, i ≠ j →
      1.3 * Real.arcsin (Real.sqrt (3 / 7)) ≤
        Real.arccos (dot ((S.P c i).app (ev 2)) ((S.P c j).app (ev 2))) ∧
      Real.arccos (dot ((S.P c i).app (ev 2)) ((S.P c j).app (ev 2))) ≤ 2 * Real.pi / 3)
    (ub : Fin 2 → Fin 1 → List QBox) (bin : Cfg → Fin 2 → Fin 1)
    (hu : ∀ c i, ∃ β d σ, T.Resid β d σ ∧ ∃ B ∈ ub i (bin c i), B.mem β d σ)
    (hbox : ∀ c i, ∃ ψ' t' φ' : ℝ, S.P c i = zyz ψ' t' φ' ∧
      |ψ' - sg_psi i (bin c i)| ≤ sg_epsi i (bin c i) ∧ |t' - sg_t i (bin c i)| ≤ sg_et i (bin c i) ∧
      |φ' - sg_phi i (bin c i)| ≤ sg_ephi i (bin c i)) :
    BoxCoverMod T (S.toFrame hdr) ub sg_cb bin :=
  boxCoverMod_gen T S hdr ub sg_cb bin hu sg_psi sg_t sg_phi sg_epsi sg_et sg_ephi hbox
    sg_A sg_D sg_B sg_eta sg_w sg_eb sg_ed sg_es sg_mA sg_mB sg_genOK

end SphereTriangles.Far.G1
