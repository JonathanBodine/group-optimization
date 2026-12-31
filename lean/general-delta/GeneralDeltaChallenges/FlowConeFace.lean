import GeneralDeltaChallenges.FlowCone

/-! # A tight cut in a signed circulation with negative cost -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type}

def confined (X : Finset V) (f : I → Dart V) (z : I → ℤ) :=
  ∀ i, z i ≠ 0 → inside X (f i)

def wide [Fintype V] (X S : Finset V) :=
  2 ≤ (X ∩ S).card ∧ 2 ≤ (X ∩ Sᶜ).card

def NarrowPrice : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (X : Finset V) (f : I → Dart V) (z c : I → ℤ),
    confined X f z → Feasible f z → localPrice f z c →
    (∀ y, within z y → Feasible f y → ∀ S e, wide X S → crosses S (f e) →
      0 < y e → 2 * y e = load f y S → 0 ≤ c ⬝ᵥ y) → 0 ≤ c ⬝ᵥ z

def SmallerPrice (k : ℕ) : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (X : Finset V) (f : I → Dart V) (z c : I → ℤ),
    X.card < k → confined X f z → Feasible f z → localPrice f z c → 0 ≤ c ⬝ᵥ z

def ContractPrice : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (X : Finset V) (f : I → Dart V) (z c : I → ℤ),
    SmallerPrice X.card → confined X f z → Feasible f z → localPrice f z c →
    ∀ S e, wide X S → crosses S (f e) → 0 < z e → 2 * z e = load f z S → 0 ≤ c ⬝ᵥ z

end GroupOptimization.GeneralDeltaIP.Flow.Cone
