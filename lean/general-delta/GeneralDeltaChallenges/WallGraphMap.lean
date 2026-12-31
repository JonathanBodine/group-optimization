import GeneralDeltaChallenges.WallGraphModel
import GeneralDeltaChallenges.BoxBranch

/-! # Routing subcubic edges along branches with private interiors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}

def Corridor (a b : M → V) (X : Set M) (l r : E → H) (o : H → V) (C : E → Set V) :=
  Injective o ∧
  (∀ i, o (l i) ∈ C i ∧ o (r i) ∈ C i ∧ Tied a b X (C i)) ∧
  (∀ i h, o h ∈ C i → l i = h ∨ r i = h) ∧
  (∀ i j, i ≠ j → ∀ v ∈ C i, v ∈ C j → v ∈ Set.range o)

def Corridors : Prop :=
  ∀ {M V E H : Type} [Fintype E] (a b : M → V) (X : Set M) (l r : E → H)
    (R : H → Set V), ThinGraph l r → Model a b X l r R →
      ∃ o C, Corridor a b X l r o C

structure Mapping (a b : M → V) (X : Set M) (l r : E → H) where
  d : E → ℕ
  nodes : Nodes H d → V
  steps : Steps d → M
  vertices : Injective nodes
  edges : Injective steps
  sub : ∀ i, steps i ∈ X
  reads : ∀ i, join a b (steps i) (nodes (source l d i)) (nodes (target r d i))

def Realize : Prop :=
  ∀ {M V E H : Type} (a b : M → V) (X : Set M) (l r : E → H) (o : H → V) (C : E → Set V),
    BoxGrid.Distinct l r → Corridor a b X l r o C → Nonempty (Mapping a b X l r)

def Extract : Prop :=
  ∀ s, ∃ w, ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M),
    w < branchWidth (project (graph a b) X) → Nonempty (Mapping a b X (lo s) (hi s))

end GroupOptimization.GeneralDeltaIP.WallGraph
