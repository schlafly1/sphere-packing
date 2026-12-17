/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourSqExact.Congr
import FourSqExact.Gauge

/-! # Four squares, exact optimality: the Euler-angle gauge

Every packing of four congruent regular spherical squares at circumradius `R ∈ (0, π/2)` is frame-congruent
to an admissible gauge configuration `gaugeSquare x` with `x` in the gauge domain `domainAt R`
(`euler_gauge`, the former field `gauge` of `ExactFacts`).  Ingredients:

* vector algebra in ℝ³: expansion in an orthonormal frame (`expand3`, via the Gram determinant);
* the Euler frames `F0, F1, F2` of `rotZ φ ∘ rotY θ` and the gauge frames (`gauge_frame`);
* the quarter-turn reduction of `ψ` into `[0, π/2]` (`fit_square`: one of the eight symmetries of the square
  frame, allowed by `SameSquare`, puts the angle there);
* polar angles with `φ ∈ [0, π]` when the `y`-coordinate is nonnegative (`polar`);
* the isometry `L` sending `c₀ ↦ e_z`, `c₁ ↦ (sin θ₁, 0, cos θ₁)`, with a mirror `y ↦ −y` to make `φ₂ ∈ [0, π]`.

Standard axioms only. -/

namespace FourSqExact

open Real SphereTriangles SquaresN3 FourSquares

/-! ### Vector algebra -/

lemma dot_lin3 (a b c : ℝ) (u v w x : Vec3) :
    dot (fun j => a * u j + b * v j + c * w j) x = a * dot u x + b * dot v x + c * dot w x := by
  unfold dot; ring

lemma dot_cross_left (u v : Vec3) : dot (cross u v) u = 0 := by simp [dot, cross]; ring
lemma dot_cross_right (u v : Vec3) : dot (cross u v) v = 0 := by simp [dot, cross]; ring
lemma gram_cross (u v : Vec3) : dot (cross u v) (cross u v) = dot u u * dot v v - dot u v ^ 2 := by
  simp [dot, cross]; ring
lemma bac_cab (a b c : Vec3) : cross a (cross b c) = fun j => dot a c * b j - dot a b * c j := by
  funext j; fin_cases j <;> simp [dot, cross] <;> ring
lemma gram_det (r f0 f1 : Vec3) :
    dot r r * (dot f0 f0 * dot f1 f1 - dot f0 f1 ^ 2) - dot r f0 ^ 2 * dot f1 f1
      + 2 * dot r f0 * dot r f1 * dot f0 f1 - dot r f1 ^ 2 * dot f0 f0 = dot r (cross f0 f1) ^ 2 := by
  simp [dot, cross]; ring

/-- Expansion of a vector in the orthonormal frame `f₀, f₁, f₀ × f₁`. -/
lemma expand3 {f0 f1 : Vec3} (h00 : dot f0 f0 = 1) (h11 : dot f1 f1 = 1) (h01 : dot f0 f1 = 0) (u : Vec3) :
    u = fun j => dot u f0 * f0 j + dot u f1 * f1 j + dot u (cross f0 f1) * cross f0 f1 j := by
  have h22 : dot (cross f0 f1) (cross f0 f1) = 1 := by rw [gram_cross, h00, h11, h01]; ring
  have h02 : dot f0 (cross f0 f1) = 0 := by rw [dot_comm', dot_cross_left]
  have h12 : dot f1 (cross f0 f1) = 0 := by rw [dot_comm', dot_cross_right]
  set f2 := cross f0 f1 with hf2
  set r : Vec3 := fun j => u j - (dot u f0 * f0 j + dot u f1 * f1 j + dot u f2 * f2 j) with hr
  have hr' : ∀ g, dot r g = dot u g - (dot u f0 * dot f0 g + dot u f1 * dot f1 g + dot u f2 * dot f2 g) := by
    intro g; simp only [hr]; unfold dot; ring
  have r0 : dot r f0 = 0 := by rw [hr', h00, dot_comm' f1 f0, h01, dot_comm' f2 f0, h02]; ring
  have r1 : dot r f1 = 0 := by rw [hr', h11, h01, dot_comm' f2 f1, h12]; ring
  have r2 : dot r f2 = 0 := by rw [hr', h22, h02, h12]; ring
  have g := gram_det r f0 f1
  rw [r0, r1, ← hf2, r2, h00, h11, h01] at g
  have hrr : dot r r = 0 := by nlinarith [g]
  have h0 := sum_sq_eq_zero hrr
  funext j
  have := congrFun h0 j
  simp only [hr, Pi.zero_apply] at this
  linarith

/-! ### Two-dimensional lemmas -/

lemma perp_unit2 {a b a' b' : ℝ} (h : a ^ 2 + b ^ 2 = 1) (h' : a' ^ 2 + b' ^ 2 = 1)
    (h0 : a * a' + b * b' = 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ a' = -ε * b ∧ b' = ε * a := by
  have hε : (a * b' - a' * b) ^ 2 = 1 := by
    have : (a * b' - a' * b) ^ 2 = (a ^ 2 + b ^ 2) * (a' ^ 2 + b' ^ 2) - (a * a' + b * b') ^ 2 := by ring
    rw [this, h, h', h0]; ring
  refine ⟨a * b' - a' * b, ?_, ?_, ?_⟩
  · have : (a * b' - a' * b - 1) * (a * b' - a' * b + 1) = 0 := by linear_combination hε
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  · linear_combination (-a') * h + a * h0
  · linear_combination (-b') * h + b * h0

lemma choose_pq {a b a' b' ε : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hε : ε = 1 ∨ ε = -1)
    (ha' : a' = -ε * b) (hb' : b' = ε * a) :
    ∃ p q ε₁ ε₂ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ 0 ≤ q ∧ p ^ 2 + q ^ 2 = 1 ∧
      2 * p ^ 2 ≤ 1 ∧
      ((p = ε₁ * a ∧ q = ε₁ * b ∧ -q = ε₂ * a' ∧ p = ε₂ * b') ∨
       (p = ε₁ * a' ∧ q = ε₁ * b' ∧ -q = ε₂ * a ∧ p = ε₂ * b)) := by
  subst ha' hb'
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε' : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> norm_num
  rcases le_total (a ^ 2) (b ^ 2) with h | h
  · rcases le_total 0 b with hb | hb
    · exact ⟨a, b, 1, ε, Or.inl rfl, hε, hb, hab, by linarith,
        Or.inl ⟨by ring, by ring, by linear_combination b * hεε, by linear_combination (-a) * hεε⟩⟩
    · exact ⟨-a, -b, -1, -ε, Or.inr rfl, hε', by linarith, by linear_combination hab, by nlinarith,
        Or.inl ⟨by ring, by ring, by linear_combination (-b) * hεε, by linear_combination a * hεε⟩⟩
  · rcases le_total 0 a with ha | ha
    · exact ⟨-b, a, ε, -1, hε, Or.inr rfl, ha, by linear_combination hab, by nlinarith,
        Or.inr ⟨by linear_combination b * hεε, by linear_combination (-a) * hεε, by ring, by ring⟩⟩
    · exact ⟨b, -a, -ε, 1, hε', Or.inl rfl, by linarith, by linear_combination hab, by nlinarith,
        Or.inr ⟨by linear_combination (-b) * hεε, by linear_combination a * hεε, by ring, by ring⟩⟩

lemma angle_of_pq {p q : ℝ} (hq : 0 ≤ q) (hpq : p ^ 2 + q ^ 2 = 1) (hp : 2 * p ^ 2 ≤ 1) :
    ∃ ψ, 0 ≤ ψ ∧ ψ ≤ π / 2 ∧ cos (ψ + π / 4) = p ∧ sin (ψ + π / 4) = q := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h2p : 0 < √2 := sqrt_pos.2 (by norm_num)
  have hp1 : p ≤ √2 / 2 := by nlinarith
  have hp2 : -(√2 / 2) ≤ p := by nlinarith
  have hm1 : -1 ≤ p := by nlinarith
  have hm2 : p ≤ 1 := by nlinarith
  have hpi := pi_pos
  have hq4 : arccos (√2 / 2) = π / 4 := by
    rw [← cos_pi_div_four, arccos_cos (by linarith) (by linarith)]
  refine ⟨arccos p - π / 4, ?_, ?_, ?_, ?_⟩
  · have := arccos_le_arccos hp1
    linarith
  · have := arccos_le_arccos hp2
    rw [arccos_neg, hq4] at this
    linarith
  · rw [sub_add_cancel, cos_arccos hm1 hm2]
  · rw [sub_add_cancel, sin_arccos, show 1 - p ^ 2 = q ^ 2 by linarith]
    exact sqrt_sq hq

/-! ### Euler frames -/

/-- The frame `rotZ φ ∘ rotY θ` applied to `e_x, e_y, e_z`. -/
noncomputable def F0 (φ θ : ℝ) : Vec3 := ![cos θ * cos φ, cos θ * sin φ, -sin θ]
noncomputable def F1 (φ : ℝ) : Vec3 := ![-sin φ, cos φ, 0]
noncomputable def F2 (φ θ : ℝ) : Vec3 := ![sin θ * cos φ, sin θ * sin φ, cos θ]

/-- The gauge square frame with in-plane angle `ψ` (after the `π/4` turn). -/
noncomputable def E1 (φ θ ψ : ℝ) : Vec3 := fun j => cos (ψ + π / 4) * F0 φ θ j + sin (ψ + π / 4) * F1 φ j
noncomputable def E2 (φ θ ψ : ℝ) : Vec3 := fun j => -sin (ψ + π / 4) * F0 φ θ j + cos (ψ + π / 4) * F1 φ j

lemma F_00 (φ θ : ℝ) : dot (F0 φ θ) (F0 φ θ) = 1 := by
  simp [dot, F0]; linear_combination (cos θ ^ 2) * sin_sq_add_cos_sq φ + sin_sq_add_cos_sq θ
lemma F_11 (φ : ℝ) : dot (F1 φ) (F1 φ) = 1 := by
  simp [dot, F1]; linear_combination sin_sq_add_cos_sq φ
lemma F_01 (φ θ : ℝ) : dot (F0 φ θ) (F1 φ) = 0 := by simp [dot, F0, F1]; ring
lemma F_cross (φ θ : ℝ) : cross (F0 φ θ) (F1 φ) = F2 φ θ := by
  funext j; fin_cases j <;> simp [cross, F0, F1, F2]
  linear_combination (cos θ) * sin_sq_add_cos_sq φ

/-- Angles of the gauge squares: `(φ, θ, ψ)` of square `k`. -/
def phiOf (x : Fin 9 → ℝ) : Fin 4 → ℝ := ![0, 0, x 4, x 7]
def thOf (x : Fin 9 → ℝ) : Fin 4 → ℝ := ![0, x 0, x 3, x 6]
def psOf (x : Fin 9 → ℝ) : Fin 4 → ℝ := ![x 1, x 2, x 5, x 8]

lemma gauge_frame (x : Fin 9 → ℝ) (k : Fin 4) :
    (gaugeSquare x k).c = F2 (phiOf x k) (thOf x k) ∧
    (gaugeSquare x k).e₁ = E1 (phiOf x k) (thOf x k) (psOf x k) ∧
    (gaugeSquare x k).e₂ = E2 (phiOf x k) (thOf x k) (psOf x k) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> fin_cases k <;> fin_cases j <;>
    simp [gaugeSquare, squareFrame, searchFrame, Rot.comp, rotZ, rotY, ex, ey, ez, F0, F1, F2, E1, E2,
      phiOf, thOf, psOf, cos_add, sin_add] <;> ring

/-- **Quarter-turn reduction.**  A unit frame `(u, w)` orthogonal to `F2 φ θ` agrees, up to one of the eight
    symmetries of the square, with a gauge frame whose in-plane angle is in `[0, π/2]`. -/
lemma fit_square (φ θ : ℝ) {u w : Vec3} (hu : dot u u = 1) (hw : dot w w = 1) (huw : dot u w = 0)
    (hu2 : dot u (F2 φ θ) = 0) (hw2 : dot w (F2 φ θ) = 0) :
    ∃ ψ, 0 ≤ ψ ∧ ψ ≤ π / 2 ∧ ∃ ε₁ ε₂ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
      ((E1 φ θ ψ = (fun j => ε₁ * u j) ∧ E2 φ θ ψ = (fun j => ε₂ * w j)) ∨
       (E1 φ θ ψ = (fun j => ε₁ * w j) ∧ E2 φ θ ψ = (fun j => ε₂ * u j))) := by
  have eu := expand3 (F_00 φ θ) (F_11 φ) (F_01 φ θ) u
  have ew := expand3 (F_00 φ θ) (F_11 φ) (F_01 φ θ) w
  rw [F_cross, hu2] at eu
  rw [F_cross, hw2] at ew
  have dU : ∀ v, dot u v = dot u (F0 φ θ) * dot (F0 φ θ) v + dot u (F1 φ) * dot (F1 φ) v := by
    intro v; conv_lhs => rw [eu]
    rw [dot_lin3]; ring
  have dW : ∀ v, dot w v = dot w (F0 φ θ) * dot (F0 φ θ) v + dot w (F1 φ) * dot (F1 φ) v := by
    intro v; conv_lhs => rw [ew]
    rw [dot_lin3]; ring
  have n1 := dU u
  rw [hu, dot_comm' (F0 φ θ) u, dot_comm' (F1 φ) u] at n1
  have n2 := dW w
  rw [hw, dot_comm' (F0 φ θ) w, dot_comm' (F1 φ) w] at n2
  have n3 := dU w
  rw [huw, dot_comm' (F0 φ θ) w, dot_comm' (F1 φ) w] at n3
  have eu' : ∀ j, u j = dot u (F0 φ θ) * F0 φ θ j + dot u (F1 φ) * F1 φ j := by
    intro j; have := congrFun eu j; (try dsimp only at this); linarith
  have ew' : ∀ j, w j = dot w (F0 φ θ) * F0 φ θ j + dot w (F1 φ) * F1 φ j := by
    intro j; have := congrFun ew j; (try dsimp only at this); linarith
  generalize dot u (F0 φ θ) = a at n1 n3 eu'
  generalize dot u (F1 φ) = b at n1 n3 eu'
  generalize dot w (F0 φ θ) = a' at n2 n3 ew'
  generalize dot w (F1 φ) = b' at n2 n3 ew'
  obtain ⟨ε, hε, ha', hb'⟩ := perp_unit2 (a := a) (b := b) (a' := a') (b' := b') (by linarith)
    (by linarith) (by linarith)
  obtain ⟨p, q, ε₁, ε₂, h1, h2, hq, hpq, hp, hc⟩ := choose_pq (by linarith) hε ha' hb'
  obtain ⟨ψ, hψ0, hψ1, hcos, hsin⟩ := angle_of_pq hq hpq hp
  refine ⟨ψ, hψ0, hψ1, ε₁, ε₂, h1, h2, ?_⟩
  rcases hc with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩
  · left; constructor <;> funext j <;> simp only [E1, E2]
    · linear_combination (F0 φ θ j) * hcos + (F1 φ j) * hsin + (F0 φ θ j) * k1 + (F1 φ j) * k2 - ε₁ * eu' j
    · linear_combination (-F0 φ θ j) * hsin + (F1 φ j) * hcos + (F0 φ θ j) * k3 + (F1 φ j) * k4 - ε₂ * ew' j
  · right; constructor <;> funext j <;> simp only [E1, E2]
    · linear_combination (F0 φ θ j) * hcos + (F1 φ j) * hsin + (F0 φ θ j) * k1 + (F1 φ j) * k2 - ε₁ * ew' j
    · linear_combination (-F0 φ θ j) * hsin + (F1 φ j) * hcos + (F0 φ θ j) * k3 + (F1 φ j) * k4 - ε₂ * eu' j

/-! ### Polar angles -/

/-- Polar angles of a unit vector, with `φ ∈ [0, π]` when its `y`-coordinate is nonnegative. -/
lemma polar {v : Vec3} (hv : dot v v = 1) :
    ∃ φ, 0 ≤ φ ∧ φ ≤ 2 * π ∧ (0 ≤ v 1 → φ ≤ π) ∧ v = F2 φ (arccos (v 2)) := by
  have hv' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by unfold dot at hv; nlinarith
  have hz1 : -1 ≤ v 2 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2 + 1)]
  have hz2 : v 2 ≤ 1 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2 - 1)]
  have hcos : cos (arccos (v 2)) = v 2 := cos_arccos hz1 hz2
  have hsin : sin (arccos (v 2)) = √(v 0 ^ 2 + v 1 ^ 2) := by
    rw [sin_arccos]; congr 1; linarith
  have hpi := pi_pos
  set ρ := √(v 0 ^ 2 + v 1 ^ 2) with hρ
  have hρ2 : ρ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := sq_sqrt (by positivity)
  have hρ0 : 0 ≤ ρ := sqrt_nonneg _
  rcases eq_or_lt_of_le hρ0 with h0 | h0
  · have e0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have e1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    refine ⟨0, le_refl _, by linarith, fun _ => hpi.le, ?_⟩
    funext j; fin_cases j <;> simp [F2, hsin, hcos, ← h0, e0, e1]
  · have hcc : (v 0 / ρ) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]; nlinarith [sq_nonneg (v 1)]
    have hc1 : -1 ≤ v 0 / ρ := by nlinarith
    have hc2 : v 0 / ρ ≤ 1 := by nlinarith
    have hca : cos (arccos (v 0 / ρ)) = v 0 / ρ := cos_arccos hc1 hc2
    have hsa : sin (arccos (v 0 / ρ)) * ρ = |v 1| := by
      have hs0 : 0 ≤ sin (arccos (v 0 / ρ)) := by rw [sin_arccos]; exact sqrt_nonneg _
      have hs2 : sin (arccos (v 0 / ρ)) ^ 2 = 1 - (v 0 / ρ) ^ 2 := by
        rw [sin_arccos, sq_sqrt (by linarith)]
      have hsq : (sin (arccos (v 0 / ρ)) * ρ) ^ 2 = v 1 ^ 2 := by
        rw [mul_pow, hs2, div_pow]; field_simp; linarith
      rw [← sqrt_sq (mul_nonneg hs0 hρ0), hsq, sqrt_sq_eq_abs]
    have hA0 := arccos_nonneg (v 0 / ρ)
    have hA1 := arccos_le_pi (v 0 / ρ)
    rcases le_or_gt 0 (v 1) with hy | hy
    · refine ⟨arccos (v 0 / ρ), hA0, by linarith, fun _ => hA1, ?_⟩
      rw [abs_of_nonneg hy] at hsa
      funext j; fin_cases j <;> simp [F2, hsin, hcos, hca] <;>
        first | (field_simp; done) | linarith
    · refine ⟨2 * π - arccos (v 0 / ρ), by linarith, by linarith, fun h => absurd h (not_le.2 hy), ?_⟩
      rw [abs_of_neg hy] at hsa
      funext j; fin_cases j <;> simp [F2, hsin, hcos, hca, cos_two_pi_sub, sin_two_pi_sub] <;>
        first | (field_simp; done) | linarith

/-! ### The isometry `L` -/

lemma dot_lc2 (a b c d : ℝ) (u v u' v' : Vec3) :
    dot (fun j => a * u j + b * v j) (fun j => c * u' j + d * v' j) =
      a * c * dot u u' + a * d * dot u v' + b * c * dot v u' + b * d * dot v v' := by unfold dot; ring
lemma dot_lc2l (a b : ℝ) (u v x : Vec3) :
    dot (fun j => a * u j + b * v j) x = a * dot u x + b * dot v x := by unfold dot; ring
lemma dot_vec3 (a b c a' b' c' : ℝ) : dot ![a, b, c] ![a', b', c'] = a * a' + b * b' + c * c' := by
  simp [dot]

/-- An isometry sending `c₀ ↦ e_z` and `c₁` into the half-plane `y = 0, x > 0`, with `c₂` in `y ≥ 0`. -/
lemma frame_L {c0 c1 c2 : Vec3} (h0 : dot c0 c0 = 1) (h1 : dot c1 c1 = 1)
    (hp1 : dot c0 c1 < 1) (hp2 : -1 < dot c0 c1) :
    ∃ L : Vec3 → Vec3, (∀ u w, dot (L u) (L w) = dot u w) ∧ L c0 = ![0, 0, 1] ∧
      L c1 = ![√(1 - dot c0 c1 ^ 2), 0, dot c0 c1] ∧ 0 ≤ L c2 1 ∧ ∀ v, L v 2 = dot v c0 := by
  set p := dot c0 c1 with hp
  set σ := √(1 - p ^ 2) with hσ
  have hσ0 : 0 < σ := sqrt_pos.2 (by nlinarith)
  have hσ2 : σ ^ 2 = 1 - p ^ 2 := sq_sqrt (by nlinarith)
  have h10 : dot c1 c0 = p := by rw [dot_comm']
  set g0 : Vec3 := fun j => (1 / σ) * c1 j + (-p / σ) * c0 j with hg0
  have hg00 : dot g0 g0 = 1 := by
    rw [hg0, dot_lc2, h1, h0, h10, ← hp]; field_simp; nlinarith [hσ2]
  have hg0c0 : dot g0 c0 = 0 := by rw [hg0, dot_lc2l, h10, h0]; ring
  have hc0g0 : dot c0 g0 = 0 := by rw [dot_comm', hg0c0]
  have hc1g0 : dot c1 g0 = σ := by
    rw [dot_comm', hg0, dot_lc2l, h1, ← hp]; field_simp; nlinarith [hσ2]
  set h : Vec3 := cross c0 g0 with hh
  have hhh : dot h h = 1 := by rw [hh, gram_cross, h0, hg00, hc0g0]; ring
  have hhc0 : dot h c0 = 0 := by rw [hh, dot_cross_left]
  have hhg0 : dot h g0 = 0 := by rw [hh, dot_cross_right]
  have hc0h : dot c0 h = 0 := by rw [dot_comm', hhc0]
  have hg0h : dot g0 h = 0 := by rw [dot_comm', hhg0]
  have hc1h : dot c1 h = 0 := by rw [hh, hg0]; simp [dot, cross]; ring
  have hcr : cross g0 h = c0 := by
    rw [hh, bac_cab]; funext j; rw [hg00, hg0c0]; ring
  set η : ℝ := if 0 ≤ dot c2 h then 1 else -1 with hη
  have hηη : η * η = 1 := by rw [hη]; split_ifs <;> norm_num
  refine ⟨fun v => ![dot v g0, η * dot v h, dot v c0], ?_, ?_, ?_, ?_, ?_⟩
  · intro u w
    dsimp only
    have e := expand3 hg00 hhh hg0h u
    rw [hcr] at e
    have hu : dot u w = dot u g0 * dot g0 w + dot u h * dot h w + dot u c0 * dot c0 w := by
      conv_lhs => rw [e]
      rw [dot_lin3]
    rw [dot_vec3, hu, dot_comm' g0 w, dot_comm' h w, dot_comm' c0 w]
    linear_combination (dot u h * dot w h) * hηη
  · funext j; fin_cases j <;> simp [hc0g0, hc0h, h0]
  · funext j; fin_cases j <;> simp [hc1g0, hc1h, h10]
  · dsimp only
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hη]; split_ifs with hc <;> nlinarith
  · intro v; simp

/-! ### The gauge lemma -/

lemma sameSquare_of_fit {L : Vec3 → Vec3} {A B : RegSquare} {φ θ ψ ε₁ ε₂ : ℝ}
    (hc : B.c = F2 φ θ) (h1 : B.e₁ = E1 φ θ ψ) (h2 : B.e₂ = E2 φ θ ψ) (hLc : L A.c = F2 φ θ)
    (hε1 : ε₁ = 1 ∨ ε₁ = -1) (hε2 : ε₂ = 1 ∨ ε₂ = -1)
    (hf : (E1 φ θ ψ = (fun j => ε₁ * L A.e₁ j) ∧ E2 φ θ ψ = (fun j => ε₂ * L A.e₂ j)) ∨
       (E1 φ θ ψ = (fun j => ε₁ * L A.e₂ j) ∧ E2 φ θ ψ = (fun j => ε₂ * L A.e₁ j))) :
    SameSquare L A B := by
  refine ⟨hc.trans hLc.symm, ε₁, ε₂, hε1, hε2, ?_⟩
  rcases hf with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨h1.trans a, h2.trans b⟩
  · exact Or.inr ⟨h1.trans a, h2.trans b⟩

/-- **The Euler-angle gauge.**  Every packing at circumradius `R ∈ (0, π/2)` is frame-congruent to an
    admissible gauge configuration with coordinates in `domainAt R`. -/
theorem euler_gauge {R : ℝ} (h0 : 0 < R) (h1 : R < π / 2) (Q : Fin 4 → RegSquare) (hQ : Packing4At R Q) :
    ∃ x, (domainAt R).Mem x ∧ Admissible (sOf R) (tOf R) x ∧ FrameCongruent Q (gaugeSquare x) := by
  have hs := sOf_pos h0 h1
  have ht := (tOf_pos R).le
  have hst := sOf_sq_add_tOf_sq R
  have hpi := pi_pos
  obtain ⟨σ, -, hcl, hlo, hhi⟩ := gauge_relabel hs ht hst hQ
  set p := dot (Q (σ 0)).c (Q (σ 1)).c with hp
  have hp1 : p < 1 := by nlinarith
  have hp2 : -1 < p := by linarith
  have hm1 : -1 ≤ p := hp2.le
  have hm2 : p ≤ 1 := hp1.le
  obtain ⟨L, hL, hL0, hL1, hL2, hLz⟩ :=
    frame_L (c2 := (Q (σ 2)).c) (Q (σ 0)).hc (Q (σ 1)).hc hp1 hp2
  have fit : ∀ k φ θ, L (Q (σ k)).c = F2 φ θ → ∃ ψ, 0 ≤ ψ ∧ ψ ≤ π / 2 ∧ ∃ ε₁ ε₂ : ℝ,
      (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
      ((E1 φ θ ψ = (fun j => ε₁ * L (Q (σ k)).e₁ j) ∧ E2 φ θ ψ = (fun j => ε₂ * L (Q (σ k)).e₂ j)) ∨
       (E1 φ θ ψ = (fun j => ε₁ * L (Q (σ k)).e₂ j) ∧ E2 φ θ ψ = (fun j => ε₂ * L (Q (σ k)).e₁ j))) := by
    intro k φ θ hc
    apply fit_square φ θ
    · rw [hL]; exact (Q (σ k)).h₁
    · rw [hL]; exact (Q (σ k)).h₂
    · rw [hL]; exact (Q (σ k)).h₁₂
    · rw [← hc, hL, dot_comm']; exact (Q (σ k)).hc₁
    · rw [← hc, hL, dot_comm']; exact (Q (σ k)).hc₂
  have k0 : L (Q (σ 0)).c = F2 0 0 := by rw [hL0]; funext j; fin_cases j <;> simp [F2]
  have k1 : L (Q (σ 1)).c = F2 0 (arccos p) := by
    rw [hL1]; funext j; fin_cases j <;> simp [F2, sin_arccos, cos_arccos hm1 hm2, ← hp]
  obtain ⟨φ2, hφ2a, -, hφ2c, k2⟩ := polar (v := L (Q (σ 2)).c) (by rw [hL]; exact (Q (σ 2)).hc)
  obtain ⟨φ3, hφ3a, hφ3b, -, k3⟩ := polar (v := L (Q (σ 3)).c) (by rw [hL]; exact (Q (σ 3)).hc)
  have hφ2b := hφ2c hL2
  obtain ⟨ψ0, hψ0a, hψ0b, a0, b0, ha0, hb0, f0⟩ := fit 0 0 0 k0
  obtain ⟨ψ1, hψ1a, hψ1b, a1, b1, ha1, hb1, f1⟩ := fit 1 0 (arccos p) k1
  obtain ⟨ψ2, hψ2a, hψ2b, a2, b2, ha2, hb2, f2⟩ := fit 2 φ2 _ k2
  obtain ⟨ψ3, hψ3a, hψ3b, a3, b3, ha3, hb3, f3⟩ := fit 3 φ3 _ k3
  set x : Fin 9 → ℝ := ![arccos p, ψ0, ψ1, arccos (L (Q (σ 2)).c 2), φ2, ψ2,
    arccos (L (Q (σ 3)).c 2), φ3, ψ3] with hx
  have hS : ∀ k, SameSquare L (Q (σ k)) (gaugeSquare x k) := by
    intro k
    fin_cases k
    · exact sameSquare_of_fit (gauge_frame x 0).1 (gauge_frame x 0).2.1 (gauge_frame x 0).2.2 k0 ha0 hb0 f0
    · exact sameSquare_of_fit (gauge_frame x 1).1 (gauge_frame x 1).2.1 (gauge_frame x 1).2.2 k1 ha1 hb1 f1
    · exact sameSquare_of_fit (gauge_frame x 2).1 (gauge_frame x 2).2.1 (gauge_frame x 2).2.2 k2 ha2 hb2 f2
    · exact sameSquare_of_fit (gauge_frame x 3).1 (gauge_frame x 3).2.1 (gauge_frame x 3).2.2 k3 ha3 hb3 f3
  have hFC : FrameCongruent Q (gaugeSquare x) := by
    refine ⟨L, hL, σ.symm, fun i => ?_⟩
    have := hS (σ.symm i)
    rwa [Equiv.apply_symm_apply] at this
  -- the radius bounds
  have hr0 : 0 ≤ rOf R := by
    unfold rOf
    have := tan_pos_of_pos_of_lt_pi_div_two h0 h1
    have h2 : (0 : ℝ) < √2 := sqrt_pos.2 (by norm_num)
    have := arctan_strictMono.monotone (div_pos this h2).le
    rwa [arctan_zero] at this
  have hr1 : rOf R < π / 2 := arctan_lt_pi_div_two _
  have hc2r : 2 * tOf R ^ 2 - 1 = cos (2 * rOf R) := by rw [cos_two_mul]; rfl
  have harc : ∀ y, y ≤ 2 * tOf R ^ 2 - 1 → 2 * rOf R ≤ arccos y := by
    intro y hy
    have := arccos_le_arccos (hy.trans hc2r.le)
    rwa [arccos_cos (by linarith) (by linarith)] at this
  have hz2 : L (Q (σ 2)).c 2 ≤ 2 * tOf R ^ 2 - 1 := by
    rw [hLz]; have := hcl 2 0 (by decide); linarith
  have hz3 : L (Q (σ 3)).c 2 ≤ 2 * tOf R ^ 2 - 1 := by
    rw [hLz]; have := hcl 3 0 (by decide); linarith
  have hθ1a := harc p hhi
  have hθ1b : arccos p ≤ arccos (-1 / 3) := arccos_le_arccos hlo
  have hθ2a := harc _ hz2
  have hθ3a := harc _ hz3
  have hθ2b := arccos_le_pi (L (Q (σ 2)).c 2)
  have hθ3b := arccos_le_pi (L (Q (σ 3)).c 2)
  refine ⟨x, ?_, ⟨isPacking4_of_frameCongruent hFC hQ, fun i j hij => ?_⟩, hFC⟩
  · intro i
    fin_cases i <;> simp [domainAt, x] <;> (try constructor) <;> assumption
  · rw [(hS i).1, (hS j).1, hL]
    have hx0 : x 0 = arccos p := rfl
    rw [hx0, cos_arccos hm1 hm2]
    exact hcl i j hij

end FourSqExact
