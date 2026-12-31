import GeneralDeltaChallenges.Fractional
import GeneralDeltaChallenges.Replay

/-! # Two further forms of the fixed-bound theorem -/

namespace GroupOptimization.GeneralDeltaIP

/-- The infeasibility tag is checked by deterministic re-execution. -/
def ReplaySolvers : Prop := ∀ Δ : ℕ, 1 ≤ Δ → ReplayableAt Δ

/-- Arbitrary rank, rank-order minors, rational bounds and a rational objective. -/
def FractionalSolvers : Prop := ∀ Δ : ℕ, FractionalAt Δ

end GroupOptimization.GeneralDeltaIP
