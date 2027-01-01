import GeneralDeltaChallenges.FlowEqualityCore

/-! # The signed-pair spectrum after physical vertex deletions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset GroupOptimization.GeneralDeltaIP.Flow Flow.Equality
open scoped Classical

/-- Theorem 5.5. Both sides use just the surviving sites. Parallel edges
have different indices in I. Pack counts disjoint reversal-closed sets
containing a path from a state to its mate in the undirected signed lift. -/
def Spectrum : Prop :=
  ∀ p h : ℕ, 2 ≤ h → ∃ C : ℕ, 1 ≤ C ∧
    ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
      (f : I → Dart V) (γ : I → G), 2 ≤ Fintype.card G → Fintype.card G ≤ h →
      (lift (Set.range f)).Pack univ p →
      ∃ X : Finset V, X.card ≤ C ∧
        {g | Realized f γ (univ \ X) g} = (gains f γ (univ \ X) : Set G)

end GroupOptimization.GeneralDeltaIP.Paper.S5
