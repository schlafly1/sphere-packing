/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Gap 4 (cont.): linking the G1 kill to `Table.sound`. A configuration `c : Cfg` of n triangles is
  abstract here. For each pair it has frame coordinates (β, d, σ) such that the pair's interiors
  are disjoint iff the standard pair `rotZ β · T0star` / `rotY d · rotZ σ · T0star` is
  (`PairFrame`, the frame-reduction obligation). Each triangle also has a spin bin `bin c i`.
  `BinSound` is the remaining geometric obligation: a reduced pair lying in a residual cell of
  the table passes the pair test on the true bins, and every true bin passes the unary test.
  Given these, `Table.sound` and `G1.kill_sound` show that a box emptied by G1 holds no
  configuration with pairwise disjoint interiors.
-/
module

public import SphereTriangles.TableCert
public meta import SphereTriangles.TableCert
public import SphereTriangles.FarG1
public meta import SphereTriangles.FarG1


@[expose] public section

namespace SphereTriangles.Far.G1
open SphereTriangles SphereTriangles.AtomGlue

variable {n M : ℕ} {Cfg : Type}

structure PairFrame (Cfg : Type) (n : ℕ) where
  β : Cfg → Fin n → Fin n → ℝ
  d : Cfg → Fin n → Fin n → ℝ
  σ : Cfg → Fin n → Fin n → ℝ
  disj : Cfg → Fin n → Fin n → Prop
  frame : ∀ c i j, i ≠ j → (disj c i j ↔
    DisjointInteriors ((rotZ (β c i j)).tri T0star) ((rotY (d c i j)).tri ((rotZ (σ c i j)).tri T0star)))
  drange : ∀ c i j, i ≠ j →
    1.3 * Real.arcsin (Real.sqrt (3 / 7)) ≤ d c i j ∧ d c i j ≤ 2 * Real.pi / 3

def BinSound (T : AtomGlue.Table) (F : PairFrame Cfg n) (Ts : Tests n M) (bin : Cfg → Fin n → Fin M) :
    Prop :=
  (∀ c i, Ts.unary i (bin c i) = true) ∧
  ∀ c i j, i ≠ j → ∀ β' σ',
    (DisjointInteriors ((rotZ (F.β c i j)).tri T0star)
        ((rotY (F.d c i j)).tri ((rotZ (F.σ c i j)).tri T0star)) ↔
      DisjointInteriors ((rotZ β').tri T0star) ((rotY (F.d c i j)).tri ((rotZ σ').tri T0star))) →
    T.Resid β' (F.d c i j) σ' → Ts.compat i j (bin c i) (bin c j) = true

/-- G1 kill, geometric form: if `T.ok`, the bins are sound, and the pruning empties a domain,
    then no configuration has all pairs disjoint. -/
theorem kill_sound_geom (T : AtomGlue.Table) (hT : T.ok = true) (F : PairFrame Cfg n)
    (Ts : Tests n M) (bin : Cfg → Fin n → Fin M) (hB : BinSound T F Ts bin)
    (s : List (Fin n × Fin n)) (k : Fin n) (hk : ∀ b, run Ts (fun _ _ => true) s k b = false)
    (c : Cfg) (hc : ∀ i j, i ≠ j → F.disj c i j) : False := by
  refine kill_sound Ts s k hk (bin c) ⟨fun i => hB.1 c i, fun i j hij => ?_⟩
  have hd := (F.frame c i j hij).1 (hc i j hij)
  obtain ⟨d1, d2⟩ := F.drange c i j hij
  rcases AtomGlue.Table.sound T hT (F.β c i j) (F.d c i j) (F.σ c i j) d1 d2 with h | ⟨β', σ', he, hr⟩
  · exact absurd hd h
  · exact hB.2 c i j hij β' σ' he hr

end SphereTriangles.Far.G1
