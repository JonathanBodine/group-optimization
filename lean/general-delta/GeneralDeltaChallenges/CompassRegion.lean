import GeneralDeltaChallenges.CompassRead

/-! # Grounding deleted vertices and retaining all edges at the interior -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Compass

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PartialDevice Clique

variable {E F M I J V : Type} {U Z : Space E} {A B P D : Set V} {X : Set M}
    {i : J → E} {a b : J → V}

def vertex (A : Set V) (v : V) : Option A :=
  if h : v ∈ A then some ⟨v,h⟩ else none

def boundary (A P : Set V) : Set (Option A) :=
  {none} ∪ some '' ((Subtype.val : A → V) ⁻¹' P)

structure Region (a b : M → V) (X : Set M) (j : J → X) (A P D : Set V) : Prop where
  simple : Injective j
  separate : Disjoint A D
  perimeter : P ⊆ A
  left : ∀ k, a (j k) ∈ A ∪ D
  right : ∀ k, b (j k) ∈ A ∪ D
  inside : ∀ m, a m ∈ A \ P ∨ b m ∈ A \ P → ∃ k, (j k).val = m

def point (A : Set V) (a : M → V) {X : Set M} (j : J → X) :=
  fun k ↦ vertex A (a (j k))

def atEdge (I : Type) {X : Set M} (j : J → X) : J → I ⊕ ↥X := Sum.inr ∘ j

def reduced (T : Relations.Rel I X) (a b : M → V) (D : Set V) :=
  ground T Sum.inr (a ∘ Subtype.val) (b ∘ Subtype.val) D

def RegionVisible : Prop :=
  ∀ {M I J V : Type} [Fintype M] [Fintype I] [Fintype J] [Fintype V]
    (a b : M → V) (X : Set M) (j : J → X) (A P D : Set V) (T : Relations.Rel I X),
    Region a b X j A P D → Shares (LinearMap.range (cuts a b)) X T →
      Visible (reduced T a b D) (atEdge I j) (point A a j) (point A b j) (boundary A P)

def RegionReadings : Prop :=
  ∀ {M I J V : Type} [Fintype M] [Fintype I] [Fintype J] [Fintype V]
    (a b : M → V) (X : Set M) (j : J → X) (A P D : Set V) (T : Relations.Rel I X),
    Region a b X j A P D → Shares (LinearMap.range (cuts a b)) X T →
      distance T (reduced T a b D) ≤ D.ncard ∧
      Reads (reduced T a b D) (atEdge I j) (point A a j) (point A b j) (boundary A P)

end GroupOptimization.GeneralDeltaIP.Compass
