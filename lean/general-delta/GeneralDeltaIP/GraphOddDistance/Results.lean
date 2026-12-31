import GeneralDeltaChallenges.GraphParity
import GeneralDeltaIP.GraphRealization.Results
import GeneralDeltaIP.GraphEndpoints.Results
import GeneralDeltaIP.GraphModDistance.Results
import GeneralDeltaIP.GraphOddRows.Results
import GeneralDeltaIP.CoreNear.Results

/-! # Erasing exceptional parity rows suffices for a nearby graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.GraphGuide

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading Actual Subdivision StarRepair
open scoped Classical

theorem realization : Realization := realization_of endpoints

theorem oddDistance : OddDistance := by
  intro D I hi
  unfold close sparsify
  rw [← realization _ (Core.simple_clean _),← oddRows]
  exact (distance_triangle _ (readings (ZMod 2) (residue I.A)) _).trans
    (Nat.add_le_add (modDistance I hi) (Core.erase_distance (ZMod 2) (residue I.A)))

end GroupOptimization.GeneralDeltaIP.GraphGuide
