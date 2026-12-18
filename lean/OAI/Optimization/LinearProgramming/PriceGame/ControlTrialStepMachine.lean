import OAI.Optimization.LinearProgramming.PriceGame.ControlTrialStepFeedback
import OAI.Optimization.LinearProgramming.OracleSpec.BitStack

/-! A uniform binary-stack compiler for the recursive scheduling transition. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Control
namespace Native

open ExactQuantumFactoring.BitStackProgram Procedure
open Trial Wire

/-- The finite physical control program receives its dimension, range, full expert roster,
and saved continuation stack as data. Its only fixed loop parameter is the probe count. -/
noncomputable def trialStepP (calls : ℕ) (ops : TrialGlobals → TrialKernel) (components : TrialKernelProcedures ops) :
    Procedure (prodCode trialGlobalsCode stateCode) trialActionCode (fun x => step (ops x.1) calls x.2) := by
  let inP := choosePacket (default : EnterData) (default : ScheduleData)
    (enterStepP calls ops components) (scheduleStepP calls ops components)
  let outP := choosePacket (default : PackedRound) ((blankTrialFrame, default, []) : FeedbackData)
    (returnedStepP calls ops) (feedbackStepP calls ops components)
  let control := choosePacket (.inl (default : EnterData)) (.inl (default : PackedRound)) inP outP
  let g := first trialGlobalsCode stateCode
  let s := second trialGlobalsCode stateCode
  let tag := trialTagP.comp (pcOfStateP.comp s)
  let stack := stackOfStateP.comp s
  apply (control.comp (tag.pair (g.pair stack))).congrFun
  rintro ⟨g,pc,stack⟩
  cases pc <;> rfl

end Native
end Control
end PriceGame
end LinearProgramming
end Optimization
end OAI
