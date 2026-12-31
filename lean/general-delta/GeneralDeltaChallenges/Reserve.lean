import GeneralDeltaChallenges.ReservedLabels

/-! # Reserving arms before their label choices are known

The reservation depends only on the private subgroups. It permits
arbitrary corrections in a common subgroup containing every unreserved
arm's private subgroup.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

def Reserve : Prop :=
  ∀ {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] [DecidableEq I]
    (D : I → AddSubgroup G), ∃ (R : Finset I) (H : AddSubgroup G),
    R.card ≤ Fintype.card G * 2^(Fintype.card G) ∧ (∀ i, i ∉ R → D i ≤ H) ∧
    ∀ (A : I → Set G) (a : I → G), (∀ i ∈ R, a i ∈ A i) →
      (∀ i ∈ R, D i ≤ AddSubgroup.closure {x | ∃ u ∈ A i, ∃ v ∈ A i, x = u - v}) →
      ∀ d ∈ H, ∃ f : I → G, (∀ i ∈ R, f i ∈ A i) ∧ (∀ i, i ∉ R → f i = a i) ∧
        ∑ i, f i = ∑ i, a i + d

end GroupOptimization.GeneralDeltaIP.Packing
