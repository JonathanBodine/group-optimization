import Mathlib

/-!
# Label corrections on reserved arms

The choices on each arm form a set of labels. Differences within each
set generate a subgroup containing the private label subgroup `D`.
Reserving as many arms as the order of the ambient group permits every
correction in `D` to the sum of the reference labels.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

def ReservedLabels : Prop :=
  ∀ {G ι : Type} [AddCommGroup G] [Fintype G] [Fintype ι]
    (D : AddSubgroup G) (A : ι → Set G) (a : ι → G),
    (∀ i, a i ∈ A i) →
    (∀ i, D ≤ AddSubgroup.closure {x | ∃ u ∈ A i, ∃ v ∈ A i, x = u - v}) →
    Fintype.card G ≤ Fintype.card ι →
    ∀ d ∈ D, ∃ f : ι → G, (∀ i, f i ∈ A i) ∧ ∑ i, f i = ∑ i, a i + d

end GroupOptimization.GeneralDeltaIP.Gain
