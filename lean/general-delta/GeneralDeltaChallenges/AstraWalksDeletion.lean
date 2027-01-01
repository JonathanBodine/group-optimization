import GeneralDeltaChallenges.Paper5Spectrum
import GeneralDeltaChallenges.Paper5Walls

/-! # Theorem 13.4. A common bound for signed and directed deletion -/

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset GeneralDeltaIP.Flow Flow.Equality GainGraphs
open scoped Classical

def CommonDeletion : Prop :=
  ∀ q g : ℕ, 2 ≤ g → ∃ C : ℕ, 1 ≤ C ∧
    ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G],
      Fintype.card G ≤ g →
      (∀ (f : I → Dart V) (γ : I → G), (lift (Set.range f)).Pack univ q →
        ∃ X : Finset V, X.card ≤ C ∧
          {b | Realized f γ (univ \ X) b} = (gains f γ (univ \ X) : Set G) ∧
          ({b | Realized f γ univ b} ≠ Set.univ → gains f γ (univ \ X) ≠ ⊤)) ∧
      (∀ D : GainMultidigraph V I G, ∃ X : Finset V, X.card ≤ C ∧
        let R := D.deleteVerts X
        packingGains R = (AddSubgroup.closure (Set.range (fun A : SimpleCycle R ↦ A.gain)) : Set G))

end GroupOptimization.GeneralDeltaIP.AstraWalks
