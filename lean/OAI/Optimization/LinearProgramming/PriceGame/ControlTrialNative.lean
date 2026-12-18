import OAI.Optimization.LinearProgramming.PriceGame.ControlTrialNativeBase
import OAI.Optimization.LinearProgramming.PriceGame.ControlPrepareConcrete

/-! The uniform finite recursive stack instruction with the actual binary
transshipment clearing procedure installed. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Control
namespace Native

open ExactQuantumFactoring.BitStackProgram Procedure
open Trial Wire

def boundedTrialKernel : TrialGlobals → TrialKernel := trialKernelUsing concretePrepare

noncomputable def boundedTrialComponents : TrialKernelProcedures boundedTrialKernel :=
  trialComponentsUsing concretePrepareP

end Native
end Control
end PriceGame
end LinearProgramming
end Optimization
end OAI
