import GeneralDeltaChallenges.DifferenceBlocks
import GeneralDeltaChallenges.RemovalSum

/-! # Reward after adjoining a set disjoint from selected tiles -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

/-- The scale bounds rewards only on the deletion. The adjoined set
may be any member of the original lattice avoiding the selected tiles. -/
def JoinReward : Prop :=
  ∀ {V I J : Type} [DecidableEq V] [Fintype I] {L : Finset (Finset V)}
    {F : Finset V → ℚ} {M b : ℚ} {B S Z : Finset V}
    (X : Finset J) (t : J → Tile V I) (a : J → ℚ) (A : Finset I),
    Reward L F → (∀ Y ∈ delete L Z, F Y ≤ M) → B ∈ delete L Z → M - b ≤ F B → S ∈ L →
    (∀ i ∈ X, (t i).Offers (delete L Z) F B (M - a i)) →
    (∀ i ∈ X, Disjoint (t i).whole S) →
    let Y := (B ∪ S) \ X.biUnion (fun i ↦ (t i).cut A)
    Y ∈ L ∧ F S + (M - F (B ∩ S)) - (b + ∑ i ∈ X, a i) ≤ F Y

end GroupOptimization.GeneralDeltaIP.PolyHit
