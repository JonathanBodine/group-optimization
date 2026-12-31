import GeneralDeltaIP.PruneRead.Results
import GeneralDeltaIP.PruneAxis.Results
import GeneralDeltaIP.PruneColour.Results
import GeneralDeltaIP.PruneTriple.Results
import GeneralDeltaIP.PruneCorrect.Results

/-! # Grid and cone restrictions inside spaces of bounded triangular length -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Prune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular Grid

theorem readLines : ReadLines := readLines_of_axis makeAxis

theorem thinGrids : ThinGrids := by
  intro m
  obtain ⟨n,place⟩ := colourLines m
  refine ⟨n,fun z ↦ ?_⟩
  obtain ⟨r,s,u,agree⟩ := place (Sum.elim z 0)
  refine ⟨lines r s,⟨_,⟨u,rfl⟩,?_⟩,(readLines r s).1⟩
  intro i hi
  exact agree (show Sum.inl i ∈ panel r s from hi)

theorem thinCones : ThinCones := by
  intro m
  obtain ⟨n,place⟩ := colourLines m
  refine ⟨n,fun z ↦ ?_⟩
  obtain ⟨r,s,u,agree⟩ := place z
  exact ⟨panel r s,⟨_,⟨u,rfl⟩,agree⟩,(readLines r s).2⟩

theorem regularGrid : RegularGrid := retention Edge gradient threeGrids thinGrids

theorem regularCone : RegularCone := retention Cone cone threeCones thinCones

end GroupOptimization.GeneralDeltaIP.Prune
