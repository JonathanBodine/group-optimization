import GeneralDeltaChallenges.ProfileBasis
import GeneralDeltaChallenges.MixedDifference

/-! # Degree reduction on a lattice of row profiles -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

/-- If the degree cannot drop on the upsets below B, a top difference
is nonzero on a family of incomparable profiles. -/
def ProfileDegree : Prop :=
  ∀ {V K : Type} [DecidableEq V] [Fintype V] [AddCommGroup K]
    {R : Finset (Finset V)} {B : Finset V} {d : ℕ} {f : Finset V → K},
    Up R B → Degree (d+1) f →
    (∃ g, Degree d g ∧ ∀ S, Up R S → S ⊆ B → g S = f S) ∨
    ∃ S J, Up R S ∧ S ⊆ B ∧ J ⊆ S ∧ J.card = d+1 ∧
      (∀ i ∈ J, ∀ j ∈ J, higher R i j → i = j) ∧ sieve f J S (profile R) ≠ 0

end GroupOptimization.GeneralDeltaIP.PolyHit
