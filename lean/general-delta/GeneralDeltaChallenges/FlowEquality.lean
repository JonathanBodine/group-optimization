import GeneralDeltaChallenges.CriticalLift
import Challenges.GroupConstrainedIP.GainGraphs

/-! # Confining lift gains after a bounded number of physical deletions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset GainGraphs
open scoped Classical

variable {V I G : Type}

def gainLift (f : I → Dart V) (γ : I → G) : GainMultidigraph (State V) (I × Bool) G where
  tail e := if e.2 then (f e.1).tail else mate (f e.1).head
  head e := if e.2 then (f e.1).head else mate (f e.1).tail
  gain e := γ e.1

def FlowEquality : Prop :=
  ∀ p h : ℕ, ∃ d : ℕ, ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    (f : I → Dart V) (γ : I → G), Fintype.card G ≤ h → (lift (Set.range f)).Pack univ p →
    (∃ a, ∀ S : Finset I, (∑ i ∈ S, Values f i) = 0 → ∑ i ∈ S, γ i ≠ a) →
    ∃ (X : Finset V) (H : AddSubgroup G), X.card ≤ d ∧ H ≠ ⊤ ∧
      ∀ C : SimpleCycle (gainLift f γ), Disjoint C.verts (both X) → C.gain ∈ H

def FlowWalkEquality : Prop :=
  ∀ p h : ℕ, ∃ d : ℕ, ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    (f : I → Dart V) (γ : I → G), Fintype.card G ≤ h → (lift (Set.range f)).Pack univ p →
    (∃ a, ∀ S : Finset I, (∑ i ∈ S, Values f i) = 0 → ∑ i ∈ S, γ i ≠ a) →
    ∃ (X : Finset V) (H : AddSubgroup G), X.card ≤ d ∧ H ≠ ⊤ ∧
      ∀ W : Walk (gainLift f γ), W.finish = W.start → W.Avoids (both X) → W.gain ∈ H

end GroupOptimization.GeneralDeltaIP.Flow
