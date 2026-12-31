import GeneralDeltaIP.FlowEquality.Cut
import GeneralDeltaIP.FlowEquality.Ports
import GeneralDeltaIP.FlowEqualityGeometry.Results

/-! # Structural gain equality for signed binary words -/

namespace GroupOptimization.GeneralDeltaIP.Flow

theorem flowEquality : FlowEquality :=
  Equality.flowFromPorts Equality.portCut Equality.portGeometry

theorem flowWalkEquality : FlowWalkEquality :=
  walkOfCycles flowEquality

end GroupOptimization.GeneralDeltaIP.Flow
