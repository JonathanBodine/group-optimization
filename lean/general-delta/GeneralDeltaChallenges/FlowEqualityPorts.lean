import GeneralDeltaChallenges.FlowEqualityCore
import GeneralDeltaChallenges.FlowEqualityFence
import GeneralDeltaChallenges.Network

/-! # Separating the geometric and algebraic parts of the port argument -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Finset GainGraphs
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}

/-- The terminal state is the departure reading in the exterior. -/
def Leaves (f : I → Dart V) (τ : Terminals V w) : Prop :=
  ∀ z x y, (directed f).Adj x y → x.1 = (τ z).1 → x = τ z

/-- A witness may use arbitrary exterior edges, including cycles disjoint from the ports. -/
def OpenWord (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (k : ℕ) (g : G) : Prop :=
  ∃ (E : Finset I) (P : Finset (Bool × Fin w)),
    (P.filter fun i ↦ i.1).card = (P.filter fun i ↦ !i.1).card ∧ P.card ≤ 4*k ∧
    (∑ i ∈ E, Values f i) = (∑ z ∈ P, atom (τ z)) ∧ (∑ i ∈ E, γ i) = g

/-- A walk may repeat edges, and its terminal indices need not be distinct. -/
def Passage (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (X : Finset V)
    (d e : Bool) (g : G) : Prop :=
  ∃ (a b : Fin w) (W : Walk (gainLift f γ)), W.start = τ (d,a) ∧
    W.finish = mate (τ (e,b)) ∧ W.Avoids (both X) ∧ W.gain = g

def detected (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (X : Finset V) : AddSubgroup G :=
  AddSubgroup.closure {g | Passage f γ τ X true false g ∨
    ∃ a b, Passage f γ τ X true true a ∧ Passage f γ τ X false false b ∧ a + b = g}

def Detects (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (b : ℕ)
    (H : AddSubgroup G) : Prop :=
  ∀ X : Finset V, X.card ≤ b →
    (∀ d, ∃ a, Passage f γ τ X d d a) ∧ H ≤ detected f γ τ X

def PortCut : Prop :=
  ∀ p h : ℕ, ∃ b : ℕ, ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    {w : ℕ} (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (H : AddSubgroup G),
    Fintype.card G ≤ h → (lift (Set.range f)).Pack univ p → Separated τ → Leaves f τ →
    Detects f γ τ b H → (∀ g, OpenWord f γ τ h g → g ∈ H) →
    ∀ g ∈ H, OpenWord f γ τ h g

def PortGeometry : Prop :=
  ∀ p h b : ℕ, ∃ t : ℕ, ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    (f : I → Dart V) (γ : I → G) (R : Finset V) (H : AddSubgroup G),
    Fintype.card G ≤ h → (lift (Set.range f)).Pack univ p → gains f γ R ≤ H →
    (∀ X : Finset V, X.card ≤ t → ∃ S, Hub f (R \ X) S ∧ H ≤ gains f γ (sites S)) →
    ∃ (V' I' : Type) (_ : Fintype V') (_ : Fintype I') (w : ℕ)
      (f' : I' → Dart V') (γ' : I' → G) (τ : Terminals V' w),
      (lift (Set.range f')).Pack univ p ∧ Separated τ ∧ Leaves f' τ ∧ Detects f' γ' τ b H ∧
      ∀ g, OpenWord f' γ' τ h g → Realized f γ R g

def PortReduction : Prop := PortCut → PortGeometry → HubEquality

end GroupOptimization.GeneralDeltaIP.Flow.Equality
