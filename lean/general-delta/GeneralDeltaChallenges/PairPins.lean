import GeneralDeltaChallenges.PolynomialHits

/-! # Pins for a supermodular reward on pairs of motions -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Motion

open Finset

/-- The two components need not be disjoint. Removing the overlap
preserves admissibility and weakly increases the reward. -/
structure PairReward {V : Type} [DecidableEq V] (D : Finset V → Finset V → Prop)
    (F : Finset V → Finset V → ℤ) : Prop where
  empty : D ∅ ∅
  union : ∀ ⦃P N Q M⦄, D P N → D Q M → D (P ∪ Q) (N ∪ M)
  inter : ∀ ⦃P N Q M⦄, D P N → D Q M → D (P ∩ Q) (N ∩ M)
  reduce : ∀ ⦃P N⦄, D P N → D (P \ N) (N \ P)
  zero : F ∅ ∅ = 0
  sup : ∀ ⦃P N Q M⦄, D P N → D Q M →
    F P N + F Q M ≤ F (P ∩ Q) (N ∩ M) + F (P ∪ Q) (N ∪ M)
  improve : ∀ ⦃P N⦄, D P N → F P N ≤ F (P \ N) (N \ P)

/-- A condition on disjoint pairs yields pins controlling every pair. -/
def PairPins : Prop :=
  ∀ {H : Type} [AddCommGroup H] [Fintype H] {d t : ℕ}, PolyHit.HitAt H d t →
    ∀ {V : Type} [DecidableEq V] [Fintype V] {D : Finset V → Finset V → Prop}
      {F : Finset V → Finset V → ℤ} {l : Finset V → H},
      PairReward D F → PolyHit.Degree d l →
      (∀ P N, D P N → Disjoint P N → l P = l ∅ → F P N ≤ 0) →
      ∃ T : Finset V, T.card ≤ t ∧ ∀ P N, D P N → Disjoint P T → F P N ≤ 0

end GroupOptimization.GeneralDeltaIP.Stable.Motion
