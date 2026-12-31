import GeneralDeltaIP.BorderArcs.Basic
import GeneralDeltaIP.BorderFind.Results
import GeneralDeltaIP.BorderOrbit.Results

/-! # The alternating graph of sufficiently many equal blocks is acyclic -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem acyclic : Acyclic := acyclic_of_circuit narrowValid findCircuit circuitZero

end GroupOptimization.GeneralDeltaIP.Border
