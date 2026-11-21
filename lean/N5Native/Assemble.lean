/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Native.Sound
import N5Native.RootData
import N5Native.TopTree
/-!
# Assembly helpers for sharded `native_decide` proofs, and the root composition

A shard module proves `ok_i : shardOK u_i [u_c₁, …] = true` by `native_decide`; the composition proves
`acc_i : Acc u_i := shard_acc' u_i _ ok_i ⟨acc_c₁, …, trivial⟩` bottom-up, and the root needs only `Acc uR1`.
-/
namespace N5Native
open N5F64

/-- all listed units are accepted (a right-nested conjunction, so proofs are anonymous-constructor terms) -/
def AllAcc : List UnitB → Prop
  | [] => True
  | v :: l => Acc v ∧ AllAcc l

theorem AllAcc.mem : ∀ {l : List UnitB}, AllAcc l → ∀ v ∈ l, Acc v
  | [], _, v, hv => by simp at hv
  | w :: l, ⟨hw, hl⟩, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hw
    · exact AllAcc.mem hl v hv

theorem shard_acc' (u : UnitB) (dl : List UnitB) (h : shardOK u dl = true) (hdl : AllAcc dl) : Acc u :=
  shard_acc u dl h (AllAcc.mem hdl)

theorem acc_r0 : Acc uR0 := genAndChk_acc uR0 r0_ok

/-- **Root composition**: the far-search claim from the south half alone (the standard half is `r0_ok`). -/
theorem farSearchClaimRoot_of_r1 (a1 : Acc uR1) : N5Pilot.AC.FarSearchClaimRoot :=
  farSearchClaimRoot_of_halves mRoot uR0 uR1 rfl rfl root_hb0 root_hb1 acc_r0 a1

/-- **Top-tree soundness**: if the split scheme `t` matches `box` and all its leaves are accepted, the box has a
tree (each leaf is a `.fresh` restart). -/
theorem topOK_sound : ∀ (t : TopT) (s : Bool) (box : Box) (dom : Dom), topOK t box = true →
    (∀ v ∈ t.leaves, Acc v) → ∃ T, chkWith inCollar killOK s box dom T = true
  | .leaf u, s, box, dom, h, ha => by
    obtain ⟨T, hT⟩ := ha u (by simp [TopT.leaves])
    rw [boxEq_eq _ _ h] at hT
    exact ⟨.fresh u.south T, by simpa [chkWith] using hT⟩
  | .split d m l r, s, box, dom, h, ha => by
    simp only [topOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hd, hl⟩, hr⟩ := h
    exact ex_split hd (topOK_sound l s _ dom hl fun v hv => ha v (by simp [TopT.leaves, hv]))
      (topOK_sound r s _ dom hr fun v hv => ha v (by simp [TopT.leaves, hv]))

theorem topT_acc (u : UnitB) (t : TopT) (h : topOK t u.box = true) (ha : AllAcc t.leaves) : Acc u :=
  topOK_sound t u.south u.box dom0s h (AllAcc.mem ha)

#print axioms shard_acc'
#print axioms topT_acc
#print axioms farSearchClaimRoot_of_r1

end N5Native
