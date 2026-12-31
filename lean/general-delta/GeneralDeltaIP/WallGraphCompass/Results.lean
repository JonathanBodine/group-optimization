import GeneralDeltaIP.WallGraphRim.Results
import GeneralDeltaIP.WallGraphCopyTied.Results
import GeneralDeltaIP.WallGraphCopyWall.Results
import GeneralDeltaIP.WallGraphCopyCompass.Results
import GeneralDeltaIP.WallGraphSpokes.Results
import GeneralDeltaIP.WallGraphWall.Results

/-! # The two geometric steps as separate inputs to the algorithm -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Compass

theorem copyWall : CopyWall := copyWall_of_ends endsInside

theorem copyCompass : CopyCompass := copyCompass_of_transport copyTied copyWall endsInside

theorem addSpokes : AddSpokes := addSpokes_of_copy copyCompass

theorem firstCompression : FirstCompression := by
  intro get p
  obtain ⟨h,seek⟩ := get p
  refine ⟨h,?_⟩
  intro r
  obtain ⟨s₀,pick⟩ := seek r
  refine ⟨s₀,?_⟩
  intro s high odd M V _ _ a b X live lack W
  obtain ⟨D,A,P,small,sep,zone⟩ := pick s high odd a b X live lack W
  exact ⟨D,A,P,small,sep,fun i ↦
    ⟨(zone i).1,addSpokes a b X D _ _ r (zone i).1 (zone i).2⟩⟩

theorem compassRoute : CompassRoute := fun twin ↦ viaWall (@Spokes) (firstCompression twin)

end GroupOptimization.GeneralDeltaIP.WallGraph
