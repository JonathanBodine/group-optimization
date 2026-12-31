import GeneralDeltaChallenges.ScaleHit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Union

/-! # Costs of disjoint removals after preserving a given lattice member -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

/-- The total cost of cutting disjoint blocks outside `S` incurs just one
additional charge for the intersection of the anchor with `S`. -/
def RemovalSum : Prop :=
  ∀ {V J : Type} [DecidableEq V] {L : Finset (Finset V)} {F : Finset V → ℚ}
    {M b : ℚ} {B S : Finset V} (A : Finset J) (R : J → Finset V),
    Reward L F → (∀ X ∈ L, F X ≤ M) → B ∈ L → S ∈ L →
    (∀ i ∈ A, R i ⊆ B) →
    (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (R i) (R j)) →
    (∀ i ∈ A, B \ R i ∈ L ∧ M - F (B \ R i) ≤ b) →
    (∀ i ∈ A, B \ (R i \ S) ∈ L) ∧
      (∑ i ∈ A, (M - F (B \ (R i \ S)))) ≤ (A.card : ℚ) * b + (M - F (B ∩ S))

/-- Union of arbitrary removable sets. The anchor charge covers the
empty family, where the simultaneous removal leaves the anchor unchanged. -/
def RemovalUnion : Prop :=
  ∀ {V J : Type} [DecidableEq V] {L : Finset (Finset V)} {F : Finset V → ℚ}
    {M : ℚ} {B : Finset V} (A : Finset J) (R : J → Finset V) (b : J → ℚ),
    Reward L F → (∀ X ∈ L, F X ≤ M) → B ∈ L →
    (∀ i ∈ A, B \ R i ∈ L ∧ M - F (B \ R i) ≤ b i) →
    B \ A.biUnion R ∈ L ∧ M - F (B \ A.biUnion R) ≤ (M - F B) + ∑ i ∈ A, b i

end GroupOptimization.GeneralDeltaIP.PolyHit
