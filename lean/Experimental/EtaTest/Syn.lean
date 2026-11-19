module

public import SphereTriangles.FarEtaWire
public meta import SphereTriangles.FarEtaWire


@[expose] public section

namespace SphereTriangles.Far.G1

def syn_psi : Fin 2 → Fin 1 → ℚ := fun x0 x1 =>
  if x0.val = 0 ∧ x1.val = 0 then (3/10 : ℚ) else
  (2 : ℚ)

def syn_t : Fin 2 → Fin 1 → ℚ := fun x0 x1 =>
  if x0.val = 0 ∧ x1.val = 0 then (11/10 : ℚ) else
  (9/10 : ℚ)

def syn_phi : Fin 2 → Fin 1 → ℚ := fun x0 x1 =>
  if x0.val = 0 ∧ x1.val = 0 then (-2/5 : ℚ) else
  (7/10 : ℚ)

def syn_A : Fin 2 → Fin 2 → Fin 1 → Fin 1 → ℚ := fun x0 x1 x2 x3 =>
  if x0.val = 0 ∧ x1.val = 1 ∧ x2.val = 0 ∧ x3.val = 0 then (985609/375000 : ℚ) else
  (-8161777/3000000 : ℚ)

def syn_D : Fin 2 → Fin 2 → Fin 1 → Fin 1 → ℚ := fun x0 x1 x2 x3 =>
  if x0.val = 0 ∧ x1.val = 1 ∧ x2.val = 0 ∧ x3.val = 0 then (4132751/3000000 : ℚ) else
  (4132751/3000000 : ℚ)

def syn_B : Fin 2 → Fin 2 → Fin 1 → Fin 1 → ℚ := fun x0 x1 x2 x3 =>
  if x0.val = 0 ∧ x1.val = 1 ∧ x2.val = 0 ∧ x3.val = 0 then (-421/1000 : ℚ) else
  (256651/500000 : ℚ)

def syn_eta : Fin 2 → Fin 2 → Fin 1 → Fin 1 → ℚ := fun x0 x1 x2 x3 =>
  if x0.val = 0 ∧ x1.val = 1 ∧ x2.val = 0 ∧ x3.val = 0 then (17499/50000000000 : ℚ) else
  (292461/1000000000000 : ℚ)

theorem syn_etaAll : etaAll syn_psi syn_t syn_phi syn_A syn_D syn_B syn_eta = true := by
  native_decide

example : Close ((zyzInv (syn_psi 0 0) (syn_t 0 0) (syn_phi 0 0)).comp
    (zyz (syn_psi 1 0) (syn_t 1 0) (syn_phi 1 0)))
    (zyz (syn_A 0 1 0 0) (syn_D 0 1 0 0) (syn_B 0 1 0 0)) (syn_eta 0 1 0 0) :=
  etaAll_close syn_etaAll 0 1 0 0 (by decide)

end SphereTriangles.Far.G1
