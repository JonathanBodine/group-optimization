import OAI.Optimization.LinearProgramming.PriceGame.MarketFlowMachineOutput
import OAI.Optimization.LinearProgramming.PriceGame.MarketBitStackCanonicalCore

/-! One polynomial finite bit program computes canonical prices and the dense allocation. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Market
namespace FlowMachine
namespace Output

open ExactQuantumFactoring.BitStackProgram

def output : Argument → Answer := finish GridMachine.Readout.canonical

noncomputable def outputP : Procedure argumentCode answerCode output :=
  finishP GridMachine.Readout.canonicalP

end Output
end FlowMachine
end Market
end PriceGame
end LinearProgramming
end Optimization
end OAI
