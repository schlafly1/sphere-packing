/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Geom.Data
import N5Pilot.Common.G
/-!
# The twelve contact functions in Cayley coordinates, and their polynomial numerators
-/
namespace N5Pilot.Geom
open N5Pilot

section generic
variable {α : Type} (o : Ops α)
def gvert (n p : ℕ) : V3 α := gvecK o ((V8tab.getD n []).getD p [])
def gzeta (Z : ℕ → α) (n : ℕ) : V3 α := ⟨Z (offTab.getD n 0 + 2), Z (offTab.getD n 0 + 1), Z (offTab.getD n 0)⟩
def grv (Z : ℕ → α) (n : ℕ) : V3 α := gmatV o (A2tab.getD n []) (gzeta Z n)
/-- generic (scaled) contact numerator: vertices ×8, axes ×2, homogenizing weight w -/
def Hk (w : α) (Z : ℕ → α) (k : ℕ) : α :=
  match incTab.getD k (0, 0, 0, 0, 0) with
  | (i, p, j, a, σ) =>
    gdot o (gcnum o w (grv o Z j) (gsmul o (o.K σ 0) (gcross o (gvert o j a) (gvert o j ((a + 1) % 3)))))
      (gcnum o w (grv o Z i) (gvert o i p))
end generic

/-- zero-pruning smart constructors (keep the expanded polynomials small) -/
def isZ : Ex → Bool
  | .cst a b => a == 0 && b == 0
  | _ => false
def eadd (e f : Ex) : Ex := if isZ e then f else if isZ f then e else .add e f
def emul (e f : Ex) : Ex := if isZ e || isZ f then .cst 0 0 else .mul e f
def eneg (e : Ex) : Ex := if isZ e then e else .neg e
def opsS : Ops Ex := ⟨eadd, emul, eneg, Ex.cst⟩

/-- the syntax tree of the scaled numerator in the scaled variables y (z_i = RHO_i y_i, w = 2·10000) -/
def ExK (k : ℕ) : Ex := Hk opsS (.cst 20000 0) (fun i => emul (.cst (rhoNum.getD i 10000) 0) (.var i)) k

/-! ### Evaluation commutes with the generic constructions -/
noncomputable section
lemma isZ_ev {e : Ex} (h : isZ e = true) (y : ℕ → ℝ) : e.ev y = 0 := by
  cases e with
  | cst a b =>
    simp only [isZ, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [Ex.ev, val]
  | _ => simp [isZ] at h
lemma ev_eadd (e f : Ex) (y : ℕ → ℝ) : (eadd e f).ev y = e.ev y + f.ev y := by
  unfold eadd; split_ifs with h1 h2
  · rw [isZ_ev h1]; ring
  · rw [isZ_ev h2]; ring
  · rfl
lemma ev_emul (e f : Ex) (y : ℕ → ℝ) : (emul e f).ev y = e.ev y * f.ev y := by
  unfold emul; split_ifs with h
  · rcases Bool.or_eq_true_iff.mp h with h | h <;> simp [isZ_ev h, Ex.ev, val]
  · rfl
lemma ev_eneg (e : Ex) (y : ℕ → ℝ) : (eneg e).ev y = - e.ev y := by
  unfold eneg; split_ifs with h
  · rw [isZ_ev h]; ring
  · rfl

def evV (y : ℕ → ℝ) (u : V3 Ex) : V3 ℝ := ⟨u.x.ev y, u.y.ev y, u.z.ev y⟩
lemma evV_mk (y : ℕ → ℝ) (a b c : Ex) : evV y ⟨a, b, c⟩ = ⟨a.ev y, b.ev y, c.ev y⟩ := rfl

lemma evS_add (y : ℕ → ℝ) (a b : Ex) : (opsS.add a b).ev y = opsR.add (a.ev y) (b.ev y) := ev_eadd a b y
lemma evS_mul (y : ℕ → ℝ) (a b : Ex) : (opsS.mul a b).ev y = opsR.mul (a.ev y) (b.ev y) := ev_emul a b y
lemma evS_neg (y : ℕ → ℝ) (a : Ex) : (opsS.neg a).ev y = opsR.neg (a.ev y) := ev_eneg a y
lemma evS_sub (y : ℕ → ℝ) (a b : Ex) : (opsS.sub a b).ev y = opsR.sub (a.ev y) (b.ev y) := by
  unfold Ops.sub; rw [evS_add, evS_neg]
lemma evS_K (y : ℕ → ℝ) (a b : ℤ) : (opsS.K a b).ev y = opsR.K a b := rfl

lemma gadd_ev (y : ℕ → ℝ) (u v : V3 Ex) : evV y (gadd opsS u v) = gadd opsR (evV y u) (evV y v) := by
  simp only [gadd, evV_mk, evS_add]; rfl
lemma gsmul_ev (y : ℕ → ℝ) (c : Ex) (v : V3 Ex) : evV y (gsmul opsS c v) = gsmul opsR (c.ev y) (evV y v) := by
  simp only [gsmul, evV_mk, evS_mul]; rfl
lemma gdot_ev (y : ℕ → ℝ) (u v : V3 Ex) : (gdot opsS u v).ev y = gdot opsR (evV y u) (evV y v) := by
  simp only [gdot, evS_add, evS_mul]; rfl
lemma gcross_ev (y : ℕ → ℝ) (u v : V3 Ex) : evV y (gcross opsS u v) = gcross opsR (evV y u) (evV y v) := by
  simp only [gcross, evV_mk, evS_sub, evS_mul]; rfl
lemma gvecK_ev (y : ℕ → ℝ) (l : List (ℤ × ℤ)) : evV y (gvecK opsS l) = gvecK opsR l := by
  simp only [gvecK, evV_mk, evS_K]
lemma gcnum_ev (y : ℕ → ℝ) (w : Ex) (r v : V3 Ex) :
    evV y (gcnum opsS w r v) = gcnum opsR (w.ev y) (evV y r) (evV y v) := by
  unfold gcnum
  simp only [gadd_ev, gsmul_ev, gcross_ev, evS_sub, evS_mul, evS_K, gdot_ev]
lemma gmatV_ev (y : ℕ → ℝ) (M : List (List (ℤ × ℤ))) (v : V3 Ex) :
    evV y (gmatV opsS M v) = gmatV opsR M (evV y v) := by
  unfold gmatV; rw [evV_mk, gdot_ev, gdot_ev, gdot_ev, gvecK_ev, gvecK_ev, gvecK_ev]
lemma grv_ev (y : ℕ → ℝ) (Z : ℕ → Ex) (n : ℕ) : evV y (grv opsS Z n) = grv opsR (fun i => (Z i).ev y) n := by
  unfold grv; rw [gmatV_ev]; rfl
lemma gvert_ev (y : ℕ → ℝ) (n p : ℕ) : evV y (gvert opsS n p) = gvert opsR n p := by
  unfold gvert; rw [gvecK_ev]
lemma Hk_ev (y : ℕ → ℝ) (w : Ex) (Z : ℕ → Ex) (k : ℕ) :
    (Hk opsS w Z k).ev y = Hk opsR (w.ev y) (fun i => (Z i).ev y) k := by
  unfold Hk
  rcases incTab.getD k (0, 0, 0, 0, 0) with ⟨i, p, j, a, σ⟩
  simp only []
  rw [gdot_ev, gcnum_ev, gcnum_ev, gsmul_ev, gcross_ev, grv_ev, grv_ev, gvert_ev, gvert_ev, gvert_ev, evS_K]
lemma ExK_ev (y : ℕ → ℝ) (k : ℕ) :
    (ExK k).ev y = Hk opsR (val 20000 0) (fun i => val (rhoNum.getD i 10000) 0 * y i) k := by
  unfold ExK; rw [Hk_ev]; simp only [ev_emul, Ex.ev]
end

/-! numeral-indexed `getD` reductions for `simp` -/
lemma getD_1 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 1 d = xs.getD 0 d := rfl
lemma getD_2 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 2 d = xs.getD 1 d := rfl
lemma getD_3 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 3 d = xs.getD 2 d := rfl
lemma getD_4 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 4 d = xs.getD 3 d := rfl
lemma getD_5 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 5 d = xs.getD 4 d := rfl
lemma getD_6 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 6 d = xs.getD 5 d := rfl
lemma getD_7 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 7 d = xs.getD 6 d := rfl
lemma getD_8 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 8 d = xs.getD 7 d := rfl
lemma getD_9 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 9 d = xs.getD 8 d := rfl
lemma getD_10 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 10 d = xs.getD 9 d := rfl
lemma getD_11 {β : Type} (x : β) (xs : List β) (d : β) : (x :: xs).getD 11 d = xs.getD 10 d := rfl

noncomputable section
/-- box half-widths in Cayley coordinates (RHO i = 1 for i ≥ 12, unused) -/
def RHO (i : ℕ) : ℝ := (rhoNum.getD i 10000 : ℝ) / 10000
/-- Cayley vector of triangle n (N = 0 is fixed: r = 0); z = (z_0..z_11) as in n5_local_ext/cayley.py -/
def rvec (n : ℕ) (z : ℕ → ℝ) : V3 ℝ := axis n ⟨z (offTab.getD n 0 + 2), z (offTab.getD n 0 + 1), z (offTab.getD n 0)⟩
def inc (k : ℕ) : ℕ × ℕ × ℕ × ℕ × ℤ := incTab.getD k (0, 0, 0, 0, 0)
/-- outward (unnormalized) normal of the contact edge in reference position -/
def nrm (k : ℕ) : V3 ℝ := match inc k with
  | (_, _, j, a, σ) => smul σ (cross (vtx j a) (vtx j ((a + 1) % 3)))
/-- contact function k: (R_j n) · (R_i v) with Cayley rotations R = rotC; ≥ 0 iff the vertex is not inside the
edge's half-space (the vertex-on-edge incidence function of n5_local, unnormalized cross normal) -/
def contact (k : ℕ) (z : ℕ → ℝ) : ℝ := match inc k with
  | (i, p, j, _, _) => dot (rotC (rvec j z) (nrm k)) (rotC (rvec i z) (vtx i p))
/-- its Cayley numerator (Cnum_j n) · (Cnum_i v) -/
def contactNum (k : ℕ) (z : ℕ → ℝ) : ℝ := match inc k with
  | (i, p, j, _, _) => dot (cayleyNum (rvec j z) (nrm k)) (cayleyNum (rvec i z) (vtx i p))
/-- the positive denominators (1 + |r_i|²)(1 + |r_j|²) -/
def den (k : ℕ) (z : ℕ → ℝ) : ℝ := match inc k with
  | (i, _, j, _, _) => (1 + dot (rvec i z) (rvec i z)) * (1 + dot (rvec j z) (rvec j z))

lemma den_ge_one (k : ℕ) (z : ℕ → ℝ) : 1 ≤ den k z := by
  unfold den
  rcases inc k with ⟨i, p, j, a, σ⟩
  have := dot_self_nonneg (rvec i z); have := dot_self_nonneg (rvec j z)
  nlinarith

lemma contact_eq (k : ℕ) (z : ℕ → ℝ) : contact k z = contactNum k z / den k z := by
  unfold contact contactNum den
  rcases inc k with ⟨i, p, j, a, σ⟩
  have h1 : 0 < 1 + dot (rvec i z) (rvec i z) := by linarith [dot_self_nonneg (rvec i z)]
  have h2 : 0 < 1 + dot (rvec j z) (rvec j z) := by linarith [dot_self_nonneg (rvec j z)]
  simp only [rotC, dot_smul_smul]
  field_simp

lemma contact_nonneg_iff (k : ℕ) (z : ℕ → ℝ) : 0 ≤ contact k z ↔ 0 ≤ contactNum k z := by
  rw [contact_eq]
  have := den_ge_one k z
  constructor
  · intro h; have := mul_nonneg h (by linarith : (0:ℝ) ≤ den k z); rwa [div_mul_cancel₀ _ (by linarith)] at this
  · intro h; exact div_nonneg h (by linarith)
end

end N5Pilot.Geom
