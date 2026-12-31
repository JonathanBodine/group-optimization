import GeneralDeltaIP.TrackNetLadders.Results
import GeneralDeltaIP.TrackNetLayers.Results
import GeneralDeltaIP.TrackNetLayerCover.Results

/-! # Inserting one track into a layout -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem addTrack : AddTrack := by
  intro V _ n b k G G' p f old off bound
  obtain ⟨A,B,stair⟩ := ladders G p bound
  obtain ⟨z,hz⟩ := makeLayers G p A B stair
  obtain ⟨g,hg,cuts⟩ := tieBreak z f old.1
  refine ⟨g,hg,fun t ↦ ?_⟩
  obtain ⟨i,j,cut⟩ := cuts t
  rw [cut]
  exact layerCover G G' p A B z f stair hz old off i j

end GroupOptimization.GeneralDeltaIP.TrackNet
