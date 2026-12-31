import GeneralDeltaChallenges.FlowEquality

/-! # The obstruction concentrated in a self-mate strong component -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Finset GainGraphs BrambleWall
open scoped Classical

variable {V I G : Type} [AddCommGroup G] (f : I → Dart V) (γ : I → G)

def Realized (R : Finset V) (g : G) : Prop :=
  ∃ E : Finset I, ∑ i ∈ E, Values f i = 0 ∧ ∑ i ∈ E, γ i = g ∧
    ∀ i ∈ E, (f i).tail.1 ∈ R ∧ (f i).head.1 ∈ R

def gains (R : Finset V) : AddSubgroup G :=
  AddSubgroup.closure {g | ∃ C : SimpleCycle (gainLift f γ), sites C.verts ⊆ R ∧ C.gain = g}

structure Hub (R : Finset V) (S : Finset (State V)) : Prop where
  sub : sites S ⊆ R
  strong : SimpleIsStronglyConnectedSet (directed f) S
  stable : ∀ x ∈ S, mate x ∈ S
  cover : ∀ T, sites T ⊆ R → SimpleIsStronglyConnectedSet (directed f) T →
    (∀ x ∈ T, mate x ∈ T) → T ⊆ S

def HubEquality : Prop :=
  ∀ p h : ℕ, ∃ t : ℕ, ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    (f : I → Dart V) (γ : I → G) (R : Finset V) (H : AddSubgroup G),
    Fintype.card G ≤ h → (lift (Set.range f)).Pack univ p → gains f γ R ≤ H →
    (∀ X : Finset V, X.card ≤ t → ∃ S, Hub f (R \ X) S ∧ H ≤ gains f γ (sites S)) →
    ∀ g ∈ H, Realized f γ R g

def HubReduction : Prop := HubEquality → FlowEquality

end GroupOptimization.GeneralDeltaIP.Flow.Equality
