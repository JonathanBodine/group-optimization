import GeneralDeltaIP.PacketCollapse.Basic
import GeneralDeltaIP.PacketSegment.Results
import GeneralDeltaIP.PacketProject.Results

/-! # Projecting an itinerary that repeats a parent track -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem collapse : Collapse := collapse_of_project project restrict

end GroupOptimization.GeneralDeltaIP.Packet
