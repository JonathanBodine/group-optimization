import GeneralDeltaChallenges.ProfileCones
import GeneralDeltaChallenges.DifferenceBlocks

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

def ActiveTile : Prop :=
  ∀ {V K : Type} [DecidableEq V] [Fintype V] [AddCommGroup K]
    {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ} {B S J : Finset V}
    {f : Finset V → K} {d : ℕ},
    Reward L F → 0 ≤ M → (∀ X ∈ L, F X ≤ M) → Degree d f →
    Up (rows L F) B → Up (rows L F) S → S ⊆ B → J ⊆ S → J.card = d →
    (∀ i ∈ J, ∀ j ∈ J, higher (rows L F) i j → i = j) →
    sieve f J S (profile (rows L F)) ≠ 0 →
    ∃ t : Tile V (Fin d), t.Good B f ∧ t.Offers L F B (F B - ((d : ℚ)^2 + d)*M)

end GroupOptimization.GeneralDeltaIP.PolyHit
