import OAI.Optimization.LinearProgramming.PriceGame.ControlEntryMachine
import OAI.Optimization.LinearProgramming.PriceGame.ControlReplayBox
import OAI.Optimization.LinearProgramming.OracleSpec.GuardedIteration

/-! Assemble the true stack instruction loop with input padding, chronological reply
consumption, and public query serialization. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Control
namespace Native
namespace Replay

open ExactQuantumFactoring.BitStackProgram Procedure

def initial (t : Tape) : State := live t.input.goods t.reverseReplies.reverse (.campaign
  (startCampaign t.input.goods t.input.range t.input.anchor.val (Campaign.rounds t.input.goods t.input.range)))

noncomputable def initialP : Procedure ecPad stateCode initial := by
  let n : Procedure eiPad unaryCode (fun i => i.goods) := unaryGoodsP.result (by intro _; rfl)
  let data := (n.comp tapeInputP).pair (replayRepliesP.pair (initialPCP.comp tapeInputP))
  exact ((prepend runningCode [false]).comp data).result (by intro _; rfl)

end Replay
end Native
end Control
end PriceGame
end LinearProgramming
end Optimization
end OAI
