import GeneralDeltaChallenges.FlowEquality

/-! # Thin signed flows use fewer simple lifted cycles than group elements -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Trail

open Finset Matrix
open scoped Classical

open GainGraphs

variable {V I G : Type}

def Thin [AddCommGroup G] (D : I → V → ℤ) (γ : I → G) (S : Finset I) :=
  ∀ T ⊆ S, (∑ i ∈ T, D i) = 0 → (∑ i ∈ T, γ i) = 0 → T = ∅

def SimplePart : Prop :=
  ∀ {V I G : Type} (f : I → Dart V) (γ : I → G) (S : Finset I),
    S.Nonempty → (∑ i ∈ S, Values f i) = 0 →
    ∃ C : SimpleCycle (gainLift f γ), (C.arcs.map Prod.fst).Nodup ∧
      (C.arcs.map Prod.fst).toFinset ⊆ S ∧
      ∑ i ∈ (C.arcs.map Prod.fst).toFinset, Values f i = 0

def CycleBound : Prop :=
  ∀ {V I G : Type} [AddCommGroup G] [Fintype G]
    (f : I → Dart V) (γ : I → G) (S : Finset I),
    Thin (Values f) γ S → (∑ i ∈ S, Values f i) = 0 →
    ∃ L : List (SimpleCycle (gainLift f γ)), L.length < Fintype.card G ∧
      ∀ w : I → ℤ, ((L.flatMap fun C ↦ C.arcs).map fun e ↦ w e.1).sum = ∑ i ∈ S, w i

end GroupOptimization.GeneralDeltaIP.Flow.Trail
