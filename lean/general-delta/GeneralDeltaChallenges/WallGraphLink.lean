import GeneralDeltaChallenges.WallRegionBands

/-! # Vertex supports in a graphical representation of the marked list -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

def graph (a b : M → V) := LinearMap.range (cuts a b)

def vertices (a b : M → V) (X : Set M) := a '' X ∪ b '' X

def Linked (a b : M → V) (X : Set M) (D : Set V) :=
  ∀ w : Bits V, (∀ e ∈ X, a e ∉ D → b e ∉ D → w (a e) = w (b e)) →
    ∀ u ∈ vertices a b X, u ∉ D → ∀ v ∈ vertices a b X, v ∉ D → w u = w v

def Robust : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M),
    Together (graph a b) X X → ∀ D, (vertices a b X ∩ D).Subsingleton → Linked a b X D

def Joint : Prop :=
  ∀ {M V : Type} (a b : M → V) (X Y : Set M),
    Linked a b X ∅ → Linked a b Y ∅ → WallRegion.Apart (graph a b) X Y →
    (vertices a b X ∩ vertices a b Y).Subsingleton

def Crossing : Prop :=
  ∀ {M V : Type} (a b : M → V) (I O B : Set M),
    Live (graph a b) → Together (graph a b) Set.univ Set.univ →
    Disjoint I O → I ∪ O = Bᶜ → Splits (graph a b) I O →
    vertices a b I ∩ vertices a b O ⊆ vertices a b B

def Survives : Prop :=
  ∀ {V : Type} [Fintype V] (n : ℕ) (B : Fin n → Set V) (D : Set V),
    D.ncard * D.ncard < n → (∀ i j, i ≠ j → (B i ∩ B j).Subsingleton) →
      ∃ i, (B i ∩ D).Subsingleton

end GroupOptimization.GeneralDeltaIP.WallGraph
