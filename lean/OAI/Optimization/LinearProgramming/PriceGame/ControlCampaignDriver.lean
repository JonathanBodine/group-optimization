import OAI.Optimization.LinearProgramming.PriceGame.ControlCampaign
import OAI.Optimization.LinearProgramming.PriceGame.ControlTrialMachine

/-! # The combined data-only campaign and recursive trial program counter -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Control
namespace Driver

/-- A root round in progress retains both the suspended outer loop and the explicit
recursive stack. No continuations or user functions occur in this datatype. -/
inductive PC where
  | campaign (outer : CampaignCursor)
  | trial (outer : CampaignCursor) (inner : Trial.MachineState)

inductive Action where
  | proceed (s : PC)
  | ask (query : PackedQuery) (ifFalse ifTrue : PC)
  | halt (positive : Bool)

def rootInput (c : CampaignCursor) : Trial.NodeInput := ⟨0,[],c.state.population.weights⟩

def kernel (c : CampaignCursor) :=
  Trial.packetKernel feedbackPrefix c.dimension c.range Moment.probes c.state.population.experts

/-- The only external nonhalting instruction requests one designated price label. -/
def step : PC → Action
  | .campaign c =>
    match campaignBoundary c with
    | .halt b => .halt b
    | .needRound _ resume =>
      .proceed (.trial resume (Trial.initial (States.Mass.depth resume.dimension) (rootInput resume)))
  | .trial c s =>
    match Trial.stepPacket c.dimension c.range Moment.probes c.state.population.experts s with
    | .proceed t => .proceed (.trial c t)
    | .ask q f t => .ask q (.trial c f) (.trial c t)
    | .halt out => .proceed (.campaign (finishRound c out))

end Driver
end Control
end PriceGame
end LinearProgramming
end Optimization
end OAI
