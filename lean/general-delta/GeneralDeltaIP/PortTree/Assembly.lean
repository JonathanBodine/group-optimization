import GeneralDeltaChallenges.TwoGains
import GeneralDeltaIP.PortTree.Results
import GeneralDeltaIP.GraphPorts.Results
import GeneralDeltaIP.OrderPorts.Results
import GeneralDeltaIP.MatrixPorts.Results
import GeneralDeltaIP.BagPacking.Results
import GeneralDeltaIP.Centered.Results

/-! # Positive circuit packing and the two-gain algorithm -/

namespace GroupOptimization.GeneralDeltaIP

namespace Packing

theorem bagDisplays : BagDisplays :=
  portReduction portConstruction graphPorts orderPorts matrixPorts

theorem regionDisplays : RegionDisplays := bagReduction bagDisplays

end Packing

namespace Gain

theorem positivePacking : PositivePacking := Packing.positiveReduction Packing.regionDisplays

theorem thinSupports : ThinSupports := thinViaPacking positivePacking

theorem twoSplitting : TwoSplitting := fun _ hd ↦ two_splitting_of_packing positivePacking hd

theorem generalViaCenter : GeneralViaCenter := packingInputs positivePacking

end Gain

theorem twoGainIP : TwoGainIP := Gain.twoGainIP_of_packing Gain.positivePacking

theorem twoGainRoute : TwoGainRoute := by
  intro find
  apply guideRoute
  intro Δ h
  obtain ⟨k, hk⟩ := find Δ h
  exact ⟨k, 2, hk, Gain.twoSplitting _ (Gain.gainBound_pos k 2 (by omega))⟩

end GroupOptimization.GeneralDeltaIP
