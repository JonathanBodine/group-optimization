import GeneralDeltaChallenges.Network

/-! # Clearing the reachable part of an exterior -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {V I : Type}

/-- A nontrivial trip from x, returning to x or proceeding to y. -/
def Advance (f : I → Dart V) (A : Set V) (x y : State V) : Prop :=
  ∃ z, x ≠ z ∧ Connect f A x z ∧ (Connect f A z x ∨ Connect f A z y)

def openSites (W : Set V) (X : Finset V) : Set V := {v | v ∉ W ∧ v ∉ X}

def ClearApproach : Prop :=
  ∀ a : ℕ, ∃ l : ℕ, ∀ {I V : Type} [Fintype V] [Fintype I]
    (f : I → Dart V), Limited (Values f) a →
      ∀ (A : Set V) (T : Finset (State V)),
      (∀ x ∈ T, ∀ y ∈ T, ¬ Connect f A x (mate y)) →
        ∃ Y : Finset V, Y.card ≤ l ∧ ∀ x ∈ T, ∀ y,
          ¬ (Advance f (A \ (Y : Set V)) x y ∧ Advance f (A \ (Y : Set V)) y x)

def approach (f : I → Dart V) (W : Set V) (T : Finset (State V))
    (X : Finset V) (x : State V) : Prop :=
  ∃ t ∈ T, t.1 ∉ X ∧ Transit f (openSites W X) t x

def outsideGraph {w : ℕ} (f : I → Dart V) (W : Set V)
    (τ : Terminals V w) : Digraph (State V) :=
  ⟨fun x y ↦ (directed f).Adj x y ∧
    (x.1 ∈ W → ∃ i, x = τ i) ∧ (y.1 ∈ W → ∃ i, y = mate (τ i))⟩

def SwitchTest : Prop :=
  ∀ {I V : Type} [Fintype V] (f : I → Dart V) (W : Set V)
    {w : ℕ} (τ : Terminals V w) (d : Bool) (q : ℕ),
    (∀ X : Finset V, X.card < q →
      ∃ x y, approach f W (terminals τ d) X x ∧ approach f W (terminals τ d) X y ∧
        Connect f (openSites W X) x (mate y)) →
    Joins (outsideGraph f W τ) (terminals τ d) ((terminals τ d).image mate) q

end GroupOptimization.GeneralDeltaIP.Flow
