/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.AC.Bridge2
import N5Pilot.SP.N5Collar
/-! Far -> Euler bridge, part 3: the E and S pose lemmas.

An equilateral triangle (edge cosine -1/8, positively oriented) whose vertex sum is (3/2)·cen(t, φ) is, after a
cyclic relabeling of its vertices,
* (E) `Rz Ψ (Rz (φ-Ψ) (Ry (t-π/2) (Rx c (vtx 2 p))))` with spin |c| ≤ 60° (spin reduction mod 120°), for any Ψ;
* (S) `Rz a (Ry b (Rx c (vtx 1 p)))` with |a| ≤ 90° and |b|, |c| ≤ |t - π|, provided |t - π| ≤ 6°. -/
namespace N5Pilot.AC
open N5Pilot N5Pilot.Geom
noncomputable section

/-- triangle hypotheses in model vectors -/
structure Tri3 (u : Fin 3 → V3 ℝ) : Prop where
  unit : ∀ p, Geom.dot (u p) (u p) = 1
  e01 : Geom.dot (u 0) (u 1) = -1 / 8
  e12 : Geom.dot (u 1) (u 2) = -1 / 8
  e20 : Geom.dot (u 2) (u 0) = -1 / 8
  det : 0 < Geom.dot (Geom.cross (u 0) (u 1)) (u 2)

def vsum (u : Fin 3 → V3 ℝ) : V3 ℝ := Geom.vadd (Geom.vadd (u 0) (u 1)) (u 2)
def mez : V3 ℝ := ⟨0, 0, -1⟩
def farC (t φ : ℝ) : V3 ℝ := ⟨Real.sin t * Real.cos φ, Real.sin t * Real.sin φ, Real.cos t⟩

lemma Tri3.map {u : Fin 3 → V3 ℝ} (h : Tri3 u) (G : RotV) : Tri3 (fun p => G.app (u p)) :=
  ⟨fun p => by simp only [G.dot', h.unit], by simp only [G.dot', h.e01], by simp only [G.dot', h.e12],
   by simp only [G.dot', h.e20], by simp only [G.cross', G.dot']; exact h.det⟩

lemma vsum_map (u : Fin 3 → V3 ℝ) (G : RotV) : vsum (fun p => G.app (u p)) = G.app (vsum u) := by
  simp only [vsum, G.add]

lemma farC_E (t φ : ℝ) : farC t φ = Rz φ (Ry (t - Real.pi / 2) ex) := by
  simp only [farC, Rz, Ry, ex, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, V3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring
lemma farC_S (t φ : ℝ) : farC t φ = Rz φ (Ry (t - Real.pi) mez) := by
  simp only [farC, Rz, Ry, mez, Real.cos_sub_pi, Real.sin_sub_pi, V3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring
lemma farC_periodic (t φ : ℝ) : farC t (φ + 2 * Real.pi) = farC t φ := by
  simp only [farC, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma planarE' {w : Fin 3 → V3 ℝ} (h : Tri3 w) (hs : vsum w = smul (3 / 2) ex) :
    ∃ θ, (-Real.pi ≤ θ ∧ θ ≤ Real.pi) ∧ ∀ p : Fin 3, w p = Rx θ (vtx 2 p) := by
  have hx := congrArg V3.x hs; have hy := congrArg V3.y hs; have hz := congrArg V3.z hs
  simp only [vsum, Geom.vadd, smul, ex] at hx hy hz
  obtain ⟨θ, hθ, h0, h1, h2⟩ := planarE (w 0) (w 1) (w 2) (h.unit 0) (h.unit 1) (h.unit 2) h.e01 h.e12 h.e20 h.det
    (by linarith) (by linarith) (by linarith)
  refine ⟨θ, hθ, fun p => ?_⟩
  fin_cases p
  · exact h0
  · exact h1
  · exact h2

lemma planarS' {w : Fin 3 → V3 ℝ} (h : Tri3 w) (hs : vsum w = smul (3 / 2) mez) :
    ∃ θ, ∀ p : Fin 3, w p = Rz θ (vtx 1 p) := by
  have hx := congrArg V3.x hs; have hy := congrArg V3.y hs; have hz := congrArg V3.z hs
  simp only [vsum, Geom.vadd, smul, mez] at hx hy hz
  obtain ⟨θ, h0, h1, h2⟩ := planarS (w 0) (w 1) (w 2) (h.unit 0) (h.unit 1) (h.unit 2) h.e01 h.e12 h.e20 h.det
    (by linarith) (by linarith) (by linarith)
  refine ⟨θ, fun p => ?_⟩
  fin_cases p
  · exact h0
  · exact h1
  · exact h2

lemma Rx_cyc (q : Fin 3) : Rx (2 * Real.pi / 3) (vtx 2 q) = vtx 2 ((q + 1 : Fin 3) : ℕ) := by
  obtain ⟨a, b, c⟩ := Rx120_vtx2
  fin_cases q
  · exact a
  · exact b
  · exact c
lemma Rz_cyc (q : Fin 3) : Rz (2 * Real.pi / 3) (vtx 1 q) = vtx 1 ((q + 2 : Fin 3) : ℕ) := by
  obtain ⟨a, b, c⟩ := Rz120_vtx1
  fin_cases q
  · exact a
  · exact b
  · exact c

/-- **spin reduction mod 120°** for the E reference triangle -/
lemma reduceE (θ : ℝ) (hθ : -Real.pi ≤ θ ∧ θ ≤ Real.pi) : ∃ k : Fin 3, ∃ c, |c| ≤ Real.pi / 3 ∧
    ∀ p : Fin 3, Rx θ (vtx 2 ((p + k : Fin 3) : ℕ)) = Rx c (vtx 2 p) := by
  have hp := Real.pi_pos
  rcases le_or_gt θ (Real.pi / 3) with h1 | h1
  · rcases le_or_gt (-(Real.pi / 3)) θ with h2 | h2
    · exact ⟨0, θ, abs_le.mpr ⟨h2, h1⟩, fun p => by simp⟩
    · refine ⟨1, θ + 2 * Real.pi / 3, abs_le.mpr ⟨by linarith, by linarith⟩, fun p => ?_⟩
      rw [← Rx_cyc p, ← Rx_add_ang]
  · refine ⟨2, θ - 2 * Real.pi / 3, abs_le.mpr ⟨by linarith, by linarith⟩, fun p => ?_⟩
    have e : Rx (2 * Real.pi / 3) (vtx 2 ((p + 2 : Fin 3) : ℕ)) = vtx 2 p := by
      rw [Rx_cyc]; have : p + 2 + 1 = p := by fin_cases p <;> rfl
      rw [this]
    rw [← e, ← Rx_add_ang]; congr 1; ring

/-- **E pose lemma.** -/
theorem poseE {u : Fin 3 → V3 ℝ} (hu : Tri3 u) (Ψ φ t : ℝ) (hs : vsum u = smul (3 / 2) (farC t φ)) :
    ∃ k : Fin 3, ∃ c, |c| ≤ Real.pi / 3 ∧
      ∀ p : Fin 3, u (p + k) = Rz Ψ (Rz (φ - Ψ) (Ry (t - Real.pi / 2) (Rx c (vtx 2 p)))) := by
  set a := φ - Ψ; set b := t - Real.pi / 2
  let G : RotV := (RotV.ry (-b)).comp ((RotV.rz (-a)).comp (RotV.rz (-Ψ)))
  have hG : ∀ v, G.app v = Ry (-b) (Rz (-a) (Rz (-Ψ) v)) := fun v => rfl
  have hinv : ∀ v, Rz Ψ (Rz a (Ry b (G.app v))) = v := by
    intro v; rw [hG, Ry_inv', Rz_inv', Rz_inv']
  have hw := hu.map G
  have hsw : vsum (fun p => G.app (u p)) = smul (3 / 2) ex := by
    rw [vsum_map, hs, G.smul', farC_E, show φ = Ψ + a by ring, Rz_add_ang, hG, Rz_inv, Rz_inv, Ry_inv]
  obtain ⟨θ, hθ, hwp⟩ := planarE' hw hsw
  obtain ⟨k, c, hc, hk⟩ := reduceE θ hθ
  refine ⟨k, c, hc, fun p => ?_⟩
  rw [← hinv (u (p + k)), hwp (p + k), hk]

lemma cos_sum3 (θ : ℝ) (A B : ℝ) :
    (A * Real.cos θ - B * Real.sin θ) + (A * Real.cos (θ - 2 * Real.pi / 3) - B * Real.sin (θ - 2 * Real.pi / 3)) +
      (A * Real.cos (θ + 2 * Real.pi / 3) - B * Real.sin (θ + 2 * Real.pi / 3)) = 0 := by
  simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, cos_2pi3, sin_2pi3]; ring

/-- **S pose lemma.** -/
theorem poseS {u : Fin 3 → V3 ℝ} (hu : Tri3 u) (φ t : ℝ) (hs : vsum u = smul (3 / 2) (farC t φ))
    (hβ : |t - Real.pi| ≤ degA 6) :
    ∃ k : Fin 3, ∃ a b c, |a| ≤ Real.pi / 2 ∧ |b| ≤ degA 6 ∧ |c| ≤ degA 6 ∧
      ∀ p : Fin 3, u (p + k) = Rz a (Ry b (Rx c (vtx 1 p))) := by
  have hp := Real.pi_pos
  set β := t - Real.pi
  let G : RotV := (RotV.ry (-β)).comp (RotV.rz (-φ))
  have hG : ∀ v, G.app v = Ry (-β) (Rz (-φ) v) := fun v => rfl
  have hinv : ∀ v, Rz φ (Ry β (G.app v)) = v := by intro v; rw [hG, Ry_inv', Rz_inv']
  have hw := hu.map G
  have hsw : vsum (fun p => G.app (u p)) = smul (3 / 2) mez := by
    rw [vsum_map, hs, G.smul', farC_S, hG, Rz_inv, Ry_inv]
  obtain ⟨θ, hwp⟩ := planarS' hw hsw
  have hu' : ∀ p : Fin 3, u p = Rz φ (Ry β (Rz θ (vtx 1 p))) := by
    intro p; rw [← hinv (u p), hwp p]
  -- the three relabelings
  have r1 : ∀ p : Fin 3, u (p + 1) = Rz φ (Ry β (Rz (θ - 2 * Real.pi / 3) (vtx 1 p))) := by
    intro p
    have e : Rz (2 * Real.pi / 3) (vtx 1 ((p + 1 : Fin 3) : ℕ)) = vtx 1 p := by
      rw [Rz_cyc]; have : p + 1 + 2 = p := by fin_cases p <;> rfl
      rw [this]
    rw [hu', ← e, ← Rz_add_ang]; congr 3; ring
  have r2 : ∀ p : Fin 3, u (p + 2) = Rz φ (Ry β (Rz (θ + 2 * Real.pi / 3) (vtx 1 p))) := by
    intro p; rw [hu', ← Rz_cyc p, ← Rz_add_ang]
  have r0 : ∀ p : Fin 3, u (p + 0) = Rz φ (Ry β (Rz θ (vtx 1 p))) := by intro p; rw [add_zero, hu']
  let f : ℝ → ℝ := fun th => Real.cos φ * Real.cos β * Real.cos th - Real.sin φ * Real.sin th
  have hβ6 : |β| ≤ degA 6 := hβ
  have h6 : degA 6 < Real.pi / 2 := by unfold degA; linarith
  have cβ : 0 < Real.cos β := by
    rw [← Real.cos_abs]; apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [abs_nonneg β]
  -- the conclusion from one relabeling with nonnegative f
  have fin : ∀ (k : Fin 3) (th : ℝ), 0 ≤ f th →
      (∀ p : Fin 3, u (p + k) = Rz φ (Ry β (Rz th (vtx 1 p)))) →
      ∃ k : Fin 3, ∃ a b c, |a| ≤ Real.pi / 2 ∧ |b| ≤ degA 6 ∧ |c| ≤ degA 6 ∧
        ∀ p : Fin 3, u (p + k) = Rz a (Ry b (Rx c (vtx 1 p))) := by
    intro k th hf hk
    let M : RotV := (RotV.rz φ).comp ((RotV.ry β).comp (RotV.rz th))
    have hM : ∀ v, M.app v = Rz φ (Ry β (Rz th v)) := fun v => rfl
    obtain ⟨a, b, c, ha, hb, hc, hcab, hcb, hrep⟩ := zyx M
    have fx : (M.app ex).x = f th := by simp only [hM, Rz, Ry, ex, f]; ring
    have hz : Real.cos b * Real.cos c = Real.cos β := by
      have e := hrep mez
      rw [hM] at e
      have := congrArg V3.z e
      simp only [Rz, Ry, Rx, mez] at this
      linarith
    have cb : 0 < Real.cos b := by
      rcases lt_or_eq_of_le hcb with h | h
      · exact h
      · rw [← h] at hz; linarith
    have cc : 0 < Real.cos c := by
      by_contra hh; push_neg at hh; nlinarith
    have ca : 0 ≤ Real.cos a := by
      by_contra hh; push_neg at hh
      have : Real.cos a * Real.cos b < 0 := mul_neg_of_neg_of_pos hh cb
      linarith
    have hA := abs_le_half_pi_of_cos ha ca
    have hB : |b| ≤ Real.pi / 2 := abs_le.mpr ⟨hb.1, hb.2⟩
    have hC := abs_le_half_pi_of_cos hc cc.le
    obtain ⟨hb6, hc6⟩ := SphereTriangles.collar_spin_bound hB hC (abs_nonneg β) (by linarith)
      (by rw [Real.cos_abs]; exact hz)
    refine ⟨k, a, b, c, hA, hb6.trans hβ6, hc6.trans hβ6, fun p => ?_⟩
    rw [hk p, ← hM, hrep]
  have hsum := cos_sum3 θ (Real.cos φ * Real.cos β) (Real.sin φ)
  rcases le_or_gt 0 (f θ) with h0 | h0
  · exact fin 0 θ h0 r0
  rcases le_or_gt 0 (f (θ - 2 * Real.pi / 3)) with h1 | h1
  · exact fin 1 _ h1 r1
  · have h2 : 0 ≤ f (θ + 2 * Real.pi / 3) := by simp only [f] at h0 h1 ⊢; linarith
    exact fin 2 _ h2 r2

#print axioms poseE
#print axioms poseS
end
end N5Pilot.AC
