import OAI.Optimization.LinearProgramming.PriceGame.ControlCampaignData
import OAI.Optimization.LinearProgramming.PriceGame.ControlCampaignVotes

/-! # A first-order outer campaign driver

The suspended state stores the roster, weight and history arrays plus three integer
counters. A returned round is consumed exactly once. The outer loop preserves the
adaptive strategy for every trace of the recursive round computation.
-/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Control

/-- The portion of the suspended state updated between rounds. -/
structure CampaignState where
  population : PackedPopulation
  seen : List PackedProbe
  positiveVotes : ℕ
deriving DecidableEq, Repr, Inhabited

/-- Public inputs, remaining iterations and the data-only state. -/
structure CampaignCursor where
  dimension : ℕ
  range : ℕ
  anchor : ℕ
  total : ℕ
  left : ℕ
  state : CampaignState
deriving DecidableEq, Repr, Inhabited

inductive CampaignBoundary where
  | needRound (population : PackedPopulation) (resume : CampaignCursor)
  | halt (positive : Bool)
deriving DecidableEq, Repr, Inhabited

def startCampaign (N R anchor trials : ℕ) : CampaignCursor :=
  ⟨N,R,anchor,trials,trials,⟨initialPopulation N R,[],0⟩⟩

/-- Control examines only whether all scheduled trials have returned. -/
def campaignBoundary (c : CampaignCursor) : CampaignBoundary :=
  if c.left = 0 then .halt (decide (c.total < 2*c.state.positiveVotes))
  else .needRound c.state.population c

def acceptRound (N R anchor : ℕ) (s : CampaignState) (round : PackedRound) : CampaignState :=
  let next := advancePacked N R s.population s.seen round
  ⟨next.1,next.2,s.positiveVotes + (if 0 < round.prices[anchor]?.getD 0 then 1 else 0)⟩

/-- Resume a suspended outer loop using the cached scores and the newly observed quotes. -/
def finishRound (c : CampaignCursor) (round : PackedRound) : CampaignCursor :=
  {c with left := c.left-1, state := acceptRound c.dimension c.range c.anchor c.state round}

def stateOf {N : ℕ} (p : Population N) (positive : ℕ) : CampaignState :=
  ⟨packPopulation p,p.probes.map packProbe,positive⟩

theorem acceptRound_eq {N : ℕ} (R : ℕ) (a : Fin N) (p : Population N) (positive : ℕ)
    (out : RoundResult N) :
    acceptRound N R a.val (stateOf p positive) (packRound p.experts.length out) =
      stateOf (p.advance (Learning.Pool.batch N R) out) (positive + vote a out) := by
  simp only [acceptRound, stateOf]
  rw [advancePacked_eq]
  simp [packRound, vote, a.isLt]

theorem startCampaign_state (N R a T : ℕ) :
    (startCampaign N R a T).state = stateOf (Population.start (Learning.Pool.batch N R)) 0 := by
  simp [startCampaign, stateOf, initialPopulation_eq, Population.start]

end Control
end PriceGame
end LinearProgramming
end Optimization
end OAI
