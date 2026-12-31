import GeneralDeltaIP.PacketBarrier.Basic
import GeneralDeltaIP.PacketEndpoints.Results
import GeneralDeltaIP.PacketSelect.Results

/-! # A bounded set of cuts for every itinerary -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem barrier : Barrier := barrier_of_sequence noSequence reindex endpointHits

end GroupOptimization.GeneralDeltaIP.Packet
