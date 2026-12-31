import GeneralDeltaIP.TerminalBound.Results
import GeneralDeltaIP.TerminalSigns.Results

/-! # All terminal pairs satisfy the packing bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.GeneralDeltaIP.Flow
open PortLinks Shore
open scoped Classical

theorem pairBound : PairBound := pairBoundOf assign complete

end GroupOptimization.GeneralDeltaIP.Terminals
