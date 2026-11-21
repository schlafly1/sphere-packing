/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  G1 kill through the 120° wrap. `BoxCoverMod` only has to cover the reduced pose congruent to
  the pair's frame pose mod 2π/3 (β' ∈ [−2π/3, 0), σ' ∈ [0, 2π/3)), as delivered by
  `Table.sound_mod`; a list of boxes per bin pair handles the wrap (a bound around the reference
  that crosses the fundamental-domain edge is split into its shifted pieces).
-/
module

public import SphereTriangles.TableSoundMod
public meta import SphereTriangles.TableSoundMod
public import SphereTriangles.FarBinSound
public meta import SphereTriangles.FarBinSound


@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.AtomGlue

variable {n M : ℕ} {Cfg : Type}

def Table.hitsAny (T : Table) (Bs : List QBox) : Bool := Bs.any T.hits

def testsOfL (T : Table) (ub : Fin n → Fin M → List QBox)
    (cb : Fin n → Fin n → Fin M → Fin M → List QBox) : Tests n M :=
  ⟨fun i u => Table.hitsAny T (ub i u), fun i j u v => Table.hitsAny T (cb i j u v)⟩

def BoxCoverMod (T : Table) (F : PairFrame Cfg n) (ub : Fin n → Fin M → List QBox)
    (cb : Fin n → Fin n → Fin M → Fin M → List QBox) (bin : Cfg → Fin n → Fin M) : Prop :=
  (∀ c i, ∃ β d σ, T.Resid β d σ ∧ ∃ B ∈ ub i (bin c i), B.mem β d σ) ∧
  ∀ c i j, i ≠ j → ∀ k l : ℤ,
    -(2 * Real.pi / 3) ≤ F.β c i j - k * (2 * Real.pi / 3) →
    F.β c i j - k * (2 * Real.pi / 3) < 0 →
    0 ≤ F.σ c i j - l * (2 * Real.pi / 3) → F.σ c i j - l * (2 * Real.pi / 3) < 2 * Real.pi / 3 →
    ∃ B ∈ cb i j (bin c i) (bin c j),
      B.mem (F.β c i j - k * (2 * Real.pi / 3)) (F.d c i j) (F.σ c i j - l * (2 * Real.pi / 3))

lemma hitsAny_of {T : Table} {Bs : List QBox} {β d σ : ℝ} (hr : T.Resid β d σ)
    (h : ∃ B ∈ Bs, B.mem β d σ) : Table.hitsAny T Bs = true := by
  obtain ⟨B, hB, hm⟩ := h
  exact List.any_eq_true.2 ⟨B, hB, Table.hits_of_resid hr hm⟩

/-- G1 kill with Table-hits tests through the 120° wrap. -/
theorem kill_sound_mod (T : Table) (hT : T.ok = true) (F : PairFrame Cfg n)
    (ub : Fin n → Fin M → List QBox) (cb : Fin n → Fin n → Fin M → Fin M → List QBox)
    (bin : Cfg → Fin n → Fin M) (hB : BoxCoverMod T F ub cb bin)
    (s : List (Fin n × Fin n)) (k : Fin n)
    (hk : ∀ b, run (testsOfL T ub cb) (fun _ _ => true) s k b = false)
    (c : Cfg) (hc : ∀ i j, i ≠ j → F.disj c i j) : False := by
  refine kill_sound (testsOfL T ub cb) s k hk (bin c) ⟨fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨β, d, σ, hr, hm⟩ := hB.1 c i
    exact hitsAny_of hr hm
  · have hd := (F.frame c i j hij).1 (hc i j hij)
    obtain ⟨d1, d2⟩ := F.drange c i j hij
    rcases Table.sound_mod T hT (F.β c i j) (F.d c i j) (F.σ c i j) d1 d2 with
      h | ⟨a, b, hr, h1, h2, h3, h4⟩
    · exact absurd hd h
    · exact hitsAny_of hr (hB.2 c i j hij a b h1 h2 h3 h4)

end SphereTriangles.Far.G1
