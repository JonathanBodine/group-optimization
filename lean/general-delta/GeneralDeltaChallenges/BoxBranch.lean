import GeneralDeltaChallenges.BoxGrid
import GeneralDeltaChallenges.PruneGrid

/-! # Disjoint connected sets in a graph of labelled differences -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {n m d : ℕ} {a z : E → V} {S T H : Set V}
    {u v w : V} {A : J → Set V} {s t : I → J}

def Tied (a z : E → V) (S : Set V) :=
  ∀ w : Bits V, (∀ e, a e ∈ S → z e ∈ S → w (a e) = w (z e)) →
    ∀ u ∈ S, ∀ v ∈ S, w u = w v

def Bridge (a z : E → V) (S T : Set V) :=
  ∃ e, (a e ∈ S ∧ z e ∈ T) ∨ (a e ∈ T ∧ z e ∈ S)

def Separate (A : J → Set V) := ∀ i j v, v ∈ A i → v ∈ A j → i = j

def Distinct (s t : I → J) := (∀ i, s i ≠ t i) ∧
  ∀ i j, (s i = s j ∧ t i = t j) ∨ (s i = t j ∧ t i = s j) → i = j

def BranchMinor : Prop :=
  ∀ {E V I J : Type} (a z : E → V) (s t : I → J) (A : J → Set V),
    Distinct s t → Separate A → (∀ j, (A j).Nonempty) → (∀ j, Tied a z (A j)) →
    (∀ i, Bridge a z (A (s i)) (A (t i))) →
      HasMinor (LinearMap.range (Clique.cuts a z)) (LinearMap.range (Clique.cuts s t))

def CliqueMinor : Prop :=
  ∀ {E V : Type} {m : ℕ} (a z : E → V) (A : Fin m → Set V),
    Separate A → (∀ i, (A i).Nonempty) → (∀ i, Tied a z (A i)) →
    (∀ i j, i ≠ j → Bridge a z (A i) (A j)) →
    HasMinor (LinearMap.range (Clique.cuts a z)) (Clique.gradient m)

def ConeMinor : Prop :=
  ∀ {E V : Type} {m : ℕ} (a z : E → V) (A : Vertex m → Set V) (D : Set V),
    Separate A → (∀ i, (A i).Nonempty) → (∀ i, Tied a z (A i)) →
    D.Nonempty → Tied a z D → (∀ i, Disjoint (A i) D) →
    (∀ e, Bridge a z (A (left e)) (A (right e))) → (∀ i, Bridge a z (A i) D) →
    HasMinor (LinearMap.range (Clique.cuts a z)) (Prune.cone m)

end GroupOptimization.GeneralDeltaIP.BoxGrid
