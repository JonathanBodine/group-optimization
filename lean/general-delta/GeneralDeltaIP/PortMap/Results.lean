import GeneralDeltaIP.PortRound.Results
import GeneralDeltaIP.PortSaturated.Results
import GeneralDeltaIP.PortNear.Results
import GeneralDeltaIP.PortExpand.Results
import GeneralDeltaIP.PortAssemble.Results
import GeneralDeltaIP.PortSigned.Results

/-! # Rational and binary compression of disjoint private blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

theorem saturated : Saturated := saturatedOf roundTrip

theorem preserve : Preserve := preserveOf expand

theorem compress : Compress := compressOf roundTrip preserve

theorem signed : Signed := signedOf assemble expand

end GroupOptimization.GeneralDeltaIP.PortMap
