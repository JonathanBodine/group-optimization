import OAI.Optimization.LinearProgramming.PriceGame.MarketFlowMachineOutputSpec
import OAI.Optimization.LinearProgramming.PriceGame.MarketFlowMachineOutputProgram
import OAI.Optimization.LinearProgramming.PriceGame.MarketBitStackCanonical
import OAI.Optimization.LinearProgramming.PriceGame.MarketSolverBounds

/-! A single fixed finite bit program writes the final output of the balanced market
solver, including the fresh canonical potential and all zero-quantity choices. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Market
namespace FlowMachine
namespace Output

open Augment Augment.Machine
open ExactQuantumFactoring.BitStackProgram

variable {m g : ℕ}

theorem output_pack (I : Input m g) (qty : Fin m → ℕ) (D : ℕ) (s : State m g) (hd : 0 < D)
    (hc : ∀ e j, I.accepts e j → NumberBounds.OnGrid D (I.intercept e j)) :
    let out := outputFromFlow I.positive qty I.available I.intercept s.flow
    output (List.ofFn qty,packEnv I D s) = (List.ofFn out.1,packedCells out.2) :=
  finish_pack I qty D s hd hc _ (GridMachine.Readout.canonical_eq I D s hd hc)

end Output
end FlowMachine
end Market
end PriceGame
end LinearProgramming
end Optimization
end OAI
