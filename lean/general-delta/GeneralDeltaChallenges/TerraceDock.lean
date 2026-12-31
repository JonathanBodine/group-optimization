import GeneralDeltaChallenges.ScenerySite

/-! # Extending a graph model along disjoint paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def First : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (A B : Set V) (i : V),
    Tied a b H A → i ∈ A → meets B A →
      ∃ S ⊆ A, Tied a b H S ∧ i ∈ S ∧ ∃ x, S ∩ B = {x}

def Extend : Prop :=
  ∀ {E V F X J : Type} (a b : E → V) (H : Set E)
    (l r : F → X) (R : X → Set V) (s : J → X) (T : J → Set V),
    Model a b H l r R → Pairwise (fun i j ↦ Disjoint (T i) (T j)) →
    (∀ i, Tied a b H (T i) ∧ meets (R (s i)) (T i)) →
    (∀ i j, meets (R j) (T i) → s i = j) →
      ∃ R', Model a b H l r R' ∧ (∀ j, R j ⊆ R' j) ∧ (∀ i, T i ⊆ R' (s i))

def Dock : Prop :=
  ∀ {E V F X J I : Type} (a b : E → V) (H : Set E)
    (l r : F → X) (R : X → Set V) (g : I → X) (t : I → V)
    (p : J → V) (T : J → Set V),
    Model a b H l r R → (∀ i, t i ∈ R (g i)) →
    Pairwise (fun i j ↦ Disjoint (T i) (T j)) →
    (∀ i, Tied a b H (T i) ∧ p i ∈ T i ∧ meets (Set.range t) (T i)) →
    (∀ i, T i ∩ (⋃ j, R j) ⊆ Set.range t) →
      ∃ (s : J → I) (R' : X → Set V), Injective s ∧ Model a b H l r R' ∧
        (∀ j, R j ⊆ R' j) ∧ ∀ i, p i ∈ R' (g (s i))

end GroupOptimization.GeneralDeltaIP.Terrace
