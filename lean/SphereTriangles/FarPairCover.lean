/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  BoxCover, part 10 (item 3b): pair-level cover. If (β, d, σ) is within (eb, ed, es) of a
  reference (β₀, d₀, σ₀) modulo 2π/3 in β and σ, with β₀ ∈ [−2π/3, 0), σ₀ ∈ [0, 2π/3) and
  eb, es < 2π/3, then every reduction (β − k·2π/3, σ − l·2π/3) in the fundamental ranges lies in
  a box of Bs, provided Bs covers the nine shifted reference windows (`Cover9`).
  `boxCoverMod_of` turns per-pair data of this kind into `BoxCoverMod`.
-/
module

public import SphereTriangles.FarG1Mod
public meta import SphereTriangles.FarG1Mod
public import SphereTriangles.FarWrapSplit
public meta import SphereTriangles.FarWrapSplit


@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.Far SphereTriangles.AtomGlue

theorem wrap_shift' {y x L p e : ℝ} {j : ℤ} (hp : 0 < p) (he : e < p)
    (hy0 : L ≤ y) (hy1 : y < L + p) (hx0 : L ≤ x) (hx1 : x < L + p)
    (h : |y - (x + j * p)| ≤ e) : ∃ t : ℤ, |t| ≤ 1 ∧ |y - (x + t * p)| ≤ e := by
  rcases wrap_shift hp he hy0 hy1 hx0 hx1 h with k | k | k
  · exact ⟨0, by norm_num, by simpa using k⟩
  · exact ⟨1, by norm_num, by simpa using k⟩
  · exact ⟨-1, by norm_num, by simpa [sub_eq_add_neg] using k⟩

/-- `Bs` covers the 3 × 3 shifted reference windows. -/
def Cover9 (Bs : List QBox) (β₀ d₀ σ₀ eb ed es : ℝ) : Prop :=
  ∀ tb ts : ℤ, |tb| ≤ 1 → |ts| ≤ 1 → ∃ B ∈ Bs,
    (B.bl : ℝ) ≤ β₀ + tb * (2 * Real.pi / 3) - eb ∧ β₀ + tb * (2 * Real.pi / 3) + eb ≤ B.bh ∧
    (B.dl : ℝ) ≤ d₀ - ed ∧ d₀ + ed ≤ B.dh ∧
    (B.sl : ℝ) ≤ σ₀ + ts * (2 * Real.pi / 3) - es ∧ σ₀ + ts * (2 * Real.pi / 3) + es ≤ B.sh

theorem pair_cover {β d σ β₀ d₀ σ₀ eb ed es : ℝ} {m m' : ℤ}
    (hb : |β - (β₀ + m * (2 * Real.pi / 3))| ≤ eb) (hd : |d - d₀| ≤ ed)
    (hs : |σ - (σ₀ + m' * (2 * Real.pi / 3))| ≤ es)
    (hβ0 : -(2 * Real.pi / 3) ≤ β₀) (hβ1 : β₀ < 0) (hσ0 : 0 ≤ σ₀) (hσ1 : σ₀ < 2 * Real.pi / 3)
    (heb : eb < 2 * Real.pi / 3) (hes : es < 2 * Real.pi / 3)
    {Bs : List QBox} (hc : Cover9 Bs β₀ d₀ σ₀ eb ed es) (k l : ℤ)
    (r0 : -(2 * Real.pi / 3) ≤ β - k * (2 * Real.pi / 3)) (r1 : β - k * (2 * Real.pi / 3) < 0)
    (r2 : 0 ≤ σ - l * (2 * Real.pi / 3)) (r3 : σ - l * (2 * Real.pi / 3) < 2 * Real.pi / 3) :
    ∃ B ∈ Bs, B.mem (β - k * (2 * Real.pi / 3)) d (σ - l * (2 * Real.pi / 3)) := by
  have hp : 0 < 2 * Real.pi / 3 := by positivity
  have eb' : |(β - k * (2 * Real.pi / 3)) - (β₀ + ((m - k : ℤ) : ℝ) * (2 * Real.pi / 3))| ≤ eb := by
    push_cast; convert hb using 2; ring
  have es' : |(σ - l * (2 * Real.pi / 3)) - (σ₀ + ((m' - l : ℤ) : ℝ) * (2 * Real.pi / 3))| ≤ es := by
    push_cast; convert hs using 2; ring
  obtain ⟨tb, htb, kb⟩ := wrap_shift' hp heb r0 (by linarith) hβ0 (by linarith) eb'
  obtain ⟨ts, hts, ks⟩ := wrap_shift' hp hes r2 (by linarith) hσ0 (by linarith) es'
  obtain ⟨B, hB, c1, c2, c3, c4, c5, c6⟩ := hc tb ts htb hts
  rw [abs_le] at kb ks hd
  exact ⟨B, hB, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Per-pair reference data yields `BoxCoverMod`. -/
theorem boxCoverMod_of {Cfg : Type} {n M : ℕ} (T : Table) (F : PairFrame Cfg n)
    (ub : Fin n → Fin M → List QBox) (cb : Fin n → Fin n → Fin M → Fin M → List QBox)
    (bin : Cfg → Fin n → Fin M)
    (hu : ∀ c i, ∃ β d σ, T.Resid β d σ ∧ ∃ B ∈ ub i (bin c i), B.mem β d σ)
    (hp : ∀ c i j, i ≠ j → ∃ β₀ d₀ σ₀ eb ed es : ℝ, ∃ m m' : ℤ,
      |F.β c i j - (β₀ + m * (2 * Real.pi / 3))| ≤ eb ∧ |F.d c i j - d₀| ≤ ed ∧
      |F.σ c i j - (σ₀ + m' * (2 * Real.pi / 3))| ≤ es ∧
      -(2 * Real.pi / 3) ≤ β₀ ∧ β₀ < 0 ∧ 0 ≤ σ₀ ∧ σ₀ < 2 * Real.pi / 3 ∧
      eb < 2 * Real.pi / 3 ∧ es < 2 * Real.pi / 3 ∧
      Cover9 (cb i j (bin c i) (bin c j)) β₀ d₀ σ₀ eb ed es) :
    BoxCoverMod T F ub cb bin := by
  refine ⟨hu, fun c i j hij k l r0 r1 r2 r3 => ?_⟩
  obtain ⟨β₀, d₀, σ₀, eb, ed, es, m, m', hb, hd, hs, a1, a2, a3, a4, a5, a6, hc⟩ := hp c i j hij
  exact pair_cover hb hd hs a1 a2 a3 a4 a5 a6 hc k l r0 r1 r2 r3

end SphereTriangles.Far.G1
