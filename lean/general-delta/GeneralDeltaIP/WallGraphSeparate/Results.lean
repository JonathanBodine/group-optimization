import GeneralDeltaChallenges.WallGraphDivide
import GeneralDeltaIP.WallGraphSector.Results

/-! # Separation of confined subwall components -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

theorem separate : Separate := by
  intro M V a b X h g k W R T D gr gt subR subT confR confT dis
  have missR : Disjoint (Set.range R.nodes) (yard T D) :=
    Set.disjoint_left.mpr fun _ hr ht ↦ Set.disjoint_left.mp dis hr (confT ⟨ht,subR hr⟩)
  have missT : Disjoint (yard R D) (Set.range T.nodes) :=
    Set.disjoint_left.mpr fun _ hr ht ↦ Set.disjoint_left.mp dis (confR ⟨hr,subT ht⟩) ht
  apply Set.disjoint_left.mpr
  intro v hr ht
  have inR : v ∈ room R D := by
    rw [← gr.diff]
    exact ⟨hr,fun ⟨u,_,eq⟩ ↦ Set.disjoint_left.mp missR ⟨u,eq⟩ ht⟩
  have inT : v ∈ room T D := by
    rw [← gt.diff]
    exact ⟨ht,fun ⟨u,_,eq⟩ ↦ Set.disjoint_left.mp missT hr ⟨u,eq⟩⟩
  have sub : room T D ⊆ room R D := by
    apply gt.comp.tied.closed _ inT inR
    intro x _ hx y hy edge
    apply gr.comp.extend x hx y _ edge
    rintro (del|⟨u,_,eq⟩)
    · exact gt.comp.within hy (.inl del)
    exact Set.disjoint_left.mp missR ⟨u,eq⟩ (.inr hy)
  obtain ⟨_,_,_,⟨u,_,coreT⟩,_⟩ := inT
  exact Set.disjoint_left.mp missT (.inr (sub (gt.comp.contains coreT))) coreT.1

end GroupOptimization.GeneralDeltaIP.WallGraph
