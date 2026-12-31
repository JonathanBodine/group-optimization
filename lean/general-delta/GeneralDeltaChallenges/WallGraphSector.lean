import GeneralDeltaChallenges.WallGraphCore

/-! # Components and the compass after deleting vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def sector (a b : M → V) (X : Set M) (A S : Set V) : Set V :=
  {v | ∃ T ⊆ A, Tied a b X T ∧ (T ∩ S).Nonempty ∧ v ∈ T}

structure Component (a b : M → V) (X : Set M) (A S T : Set V) : Prop where
  contains : S ⊆ T
  within : T ⊆ A
  tied : Tied a b X T
  extend : ∀ u ∈ T, ∀ v ∈ A, Adj a b X u v → v ∈ T
  least : ∀ K : Set V, S ⊆ K → (∀ u ∈ K, ∀ v ∈ A, Adj a b X u v → v ∈ K) → T ⊆ K

def MakeComponent : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (A S : Set V),
    S ⊆ A → Tied a b X S → Component a b X A S (sector a b X A S)

def room (W : Drawing a b X h) (D : Set V) :=
  sector a b Set.univ (D ∪ outline W)ᶜ (core W)

def yard (W : Drawing a b X h) (D : Set V) := outline W ∪ room W D

structure Grounded (W : Drawing a b X h) (D : Set V) : Prop where
  comp : Component a b Set.univ (D ∪ outline W)ᶜ (core W) (room W D)
  sub : Set.range W.nodes ⊆ yard W D
  diff : yard W D \ outline W = room W D
  zone : Zone a b X D (yard W D) (outline W)

def Ground : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (D : Set V), 5 ≤ h → h%2 = 1 → Disjoint (Set.range W.nodes) D → Grounded W D

def Enclose : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (D : Set V) (n : ℕ), 5 ≤ h → h%2 = 1 → n < h → Disjoint (Set.range W.nodes) D →
    ¬ Cross W (yard W D) → FlatCompass a b (yard W D) (outline W) n

end GroupOptimization.GeneralDeltaIP.WallGraph
