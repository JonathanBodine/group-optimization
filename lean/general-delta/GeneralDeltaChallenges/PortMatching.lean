import GeneralDeltaChallenges.MarkedLinks

/-! # From lift linkages to near-perfect matchings on physical ports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {V I U : Type}

/-- A permutation supported on allowed steps. -/
def Covers (E : U → U → Prop) (A : Finset U) : Prop :=
  ∃ σ : U → U, Set.BijOn σ A A ∧ ∀ x ∈ A, E x (σ x)

/-- A matching covering precisely the specified ports. Values off
the set are irrelevant. -/
def Pairs (E : U → U → Prop) (A : Finset U) : Prop :=
  ∃ σ : U → U, ∀ x ∈ A, σ x ∈ A ∧ E x (σ x) ∧ σ (σ x) = x

/-- Each member of the residual family can leave any one chosen
port exposed. No two residual members can use an edge between them. -/
def Flexible (E : U → U → Prop) (A : Finset U) : Prop :=
  A.Nonempty ∧ Odd A.card ∧ Covers E A ∧ ∀ x ∈ A, Pairs E (A.erase x)

def Remnants (E : U → U → Prop) (A : Finset U) (B : Finset (Finset U)) : Prop :=
  (∀ S ∈ B, S ⊆ A ∧ Flexible E S) ∧
  (∀ S ∈ B, ∀ T ∈ B, S ≠ T → Disjoint S T ∧ ∀ x ∈ S, ∀ y ∈ T, ¬ E x y) ∧
  Pairs E (A \ B.biUnion id)

def OddRemnants : Prop :=
  ∀ {U : Type} (E : U → U → Prop), (∀ ⦃x y⦄, E x y → E y x) → ∀ A,
    Covers E A → ∃ B, Remnants E A B

/-- An unused physical site can always pair its two ports. -/
def Edge (D : Digraph (State V)) (x y : State V) : Prop :=
  y = mate x ∨ D.Adj x (mate y)

def Displays (f : I → Dart V) (D : Digraph (State V)) : Prop :=
  D ≤ directed f ∧ ∀ ⦃x y⦄, D.Adj x y → D.Adj (mate y) (mate x)

def available [Fintype V] (S : Finset (State V)) : Finset (State V) := univ \ S.image mate

def LinkCover : Prop :=
  ∀ {V : Type} [Fintype V] (D : Digraph (State V)) (S : Finset (State V)), Sheet S →
    Joins D S (S.image mate) S.card → Covers (Edge D) (available S)

def NoOddSheet : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (D : Digraph (State V)), Displays f D →
    ∀ S, Flexible (Edge D) S → Negative f (sites S)

def PortRounding : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (D : Digraph (State V)), Displays f D →
    ∀ p, (lift (Set.range f)).Pack univ p → ∀ A, Covers (Edge D) A →
      ∃ X ⊆ A, X.card ≤ p ∧ Pairs (Edge D) (A \ X)

end GroupOptimization.GeneralDeltaIP.Flow
