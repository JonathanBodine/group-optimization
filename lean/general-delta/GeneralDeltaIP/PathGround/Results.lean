import GeneralDeltaIP.GroundTest.Expand
import GeneralDeltaIP.PathSpace.Results

/-! # Grounded signed kernels are preserved by positive replication -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.Path

open Finset Matrix Module Cap
open scoped Classical

theorem ground : Ground := by
  intro N n m π A surj
  exact groundFromSums (base_sum surj A) (link_sum π)

end GroupOptimization.GeneralDeltaIP.Gain.Reading.Path
