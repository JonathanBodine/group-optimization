import GeneralDeltaChallenges.TerminalAssign

/-! # Disjoint connections by a matching of unmarked closed neighbors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {V : Type} {U T J S X Y : Set V} {N L : V → Set V} {u v : V}

def Choices (U : Set V) (N : V → Set V) (p : V → V) :=
  Set.InjOn p U ∧ ∀ x ∈ U, p x ∈ N x

def MatchAll : Prop :=
  ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V), (∀ X ⊆ U, X.ncard ≤ (hood N X).ncard) →
    ∃ p, Choices U N p

def Follow : Prop :=
  ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V) (T D : Set V) (p : V → V),
    Disjoint U T → D ⊆ U ∪ T → Choices U N p →
    (∀ x ∈ U, p x ∈ (U ∪ T) \ D) →
    ∃ g : V → V, (∀ x ∈ T, g x = x) ∧ (∀ x ∈ D, g x ∈ T) ∧ Set.InjOn g D ∧
      ∀ x ∈ D, pair x (g x) ∈ Bonds U N g

def Separate (U D : Set V) (N : V → Set V) :=
  ∃ X ⊆ U, X.Nonempty ∧ (hood N X \ X).ncard < (D ∩ (X ∪ hood N X)).ncard

def LinkOrSeparate : Prop :=
  ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V) (T D : Set V),
    Disjoint U T → D ⊆ U ∪ T → (∀ u ∈ U, u ∈ N u) → (∀ u ∈ U, N u ⊆ U ∪ T) →
    Separate U D N ∨
    ∃ g : V → V, (∀ x ∈ T, g x = x) ∧ (∀ x ∈ D, g x ∈ T) ∧ Set.InjOn g D ∧
      ∀ x ∈ D, pair x (g x) ∈ Bonds U N g

end GroupOptimization.GeneralDeltaIP.Terminal
