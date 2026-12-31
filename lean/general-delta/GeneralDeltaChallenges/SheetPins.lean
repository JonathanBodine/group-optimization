import GeneralDeltaChallenges.LocalTransversal

/-!
# A bounded transversal for nonzero sums on a ring of sets

A member avoiding the transversal has zero value regardless of its label.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

def SheetPins : Prop :=
  ∀ q : ℕ, ∃ k : ℕ, ∀ {G V : Type} [AddCommGroup G] [Fintype G]
    [Fintype V] [DecidableEq V], Fintype.card G ≤ q →
    ∀ L : Set (Finset V), ∅ ∈ L →
    (∀ X ∈ L, ∀ Y ∈ L, X ∪ Y ∈ L ∧ X ∩ Y ∈ L) →
    ∀ (g : V → G) (c : V → ℤ), (∀ X ∈ L, ∑ i ∈ X, g i = 0 → ∑ i ∈ X, c i = 0) →
      ∃ P : Finset V, P.card ≤ k ∧ ∀ X ∈ L, Disjoint X P → ∑ i ∈ X, c i = 0

end GroupOptimization.GeneralDeltaIP.Gain
