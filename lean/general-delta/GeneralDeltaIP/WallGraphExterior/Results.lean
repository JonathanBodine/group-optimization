import GeneralDeltaChallenges.WallGraphExterior
import GeneralDeltaIP.WallGraphShell.Results
import GeneralDeltaIP.WallGraphDegree.Results
import GeneralDeltaIP.WallGraphThin.Results
import GeneralDeltaIP.WallGraphSector.Results

/-! # A sparse connected support for the exterior paths and their shell -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Tracks

theorem exteriorSupport : ExteriorSupport := by
  intro M V _ a b X h W p C t g R aligned wide room clear
  obtain ⟨tied, away⟩ := surround a b X h W t g wide room
  have tip (i) : W.nodes (C.tip i) ∈ shell W t g := by
    by_contra off
    apply (clear _ off).2 i
    unfold far within close
    omega
  constructor
  · apply Set.disjoint_left.mpr
    intro v hv hit
    apply Set.disjoint_left.mp (away R aligned) hv
    rcases hit with seen | path
    · exact seen
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp path
    obtain ⟨z, rfl⟩ := aligned.sub hv
    rcases (C.spans.2.1 i).2.2.2 z hi with rfl | rfl <;> exact tip _
  let Y := Set.range W.steps ∪ ⋃ i, C.support i
  refine ⟨Y, ?_, ?_⟩
  · intro u
    apply (combineDegree a b _ 3 C.support 2 (thinDrawing a b X h W) C.thin u).trans
    rw [Fintype.card_fin]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right 2 C.count) 3
  intro w eq
  have base := tied.more (show Set.range W.steps ⊆ Y from Set.subset_union_left)
    w (fun u hu v hv ↦ eq u (.inl hu) v (.inl hv))
  have anchor (v) (hv : v ∈ exterior W C t g) : ∃ x ∈ shell W t g, w v = w x := by
    rcases hv with hit | path
    · exact ⟨v, hit, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp path
    have sub : C.support i ⊆ Y := (Set.subset_iUnion C.support i).trans Set.subset_union_right
    have inc : C.path i ⊆ exterior W C t g :=
      (Set.subset_iUnion C.path i).trans Set.subset_union_right
    exact ⟨_, tip (i,false), (C.tied i).more sub w
      (fun x hx y hy ↦ eq x (inc hx) y (inc hy)) v hi _ (C.spans.2.1 i).1⟩
  intro u hu v hv
  obtain ⟨x, hx, left⟩ := anchor u hu
  obtain ⟨y, hy, right⟩ := anchor v hv
  exact left.trans ((base x hx y hy).trans right.symm)

end GroupOptimization.GeneralDeltaIP.WallGraph
