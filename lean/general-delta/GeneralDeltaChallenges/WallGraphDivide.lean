import GeneralDeltaChallenges.WallGraphSector
import GeneralDeltaChallenges.WallGraphTranslate

/-! # Division by bounding the attachments of each bridge -/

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

def linkedTo (a b : M → V) (S : Set V) (v : V) :=
  ∃ u ∈ S, Adj a b Set.univ v u

def offWall (W : Drawing a b X h) (D : Set V) := (Set.range W.nodes ∪ D)ᶜ

def bridge (W : Drawing a b X h) (D : Set V) (u v : V) :=
  Adj a b (Set.range W.steps)ᶜ u v ∨
    ∃ S ⊆ offWall W D, Tied a b Set.univ S ∧ linkedTo a b S u ∧ linkedTo a b S v

def Divides (W : Drawing a b X h) (R : Drawing a b X g) (D : Set V) :=
  ∀ u ∈ core R, ∀ v ∈ Set.range W.nodes \ D, bridge W D u v → v ∈ Set.range R.nodes

def Confined (W : Drawing a b X h) (R : Drawing a b X g) (D : Set V) :=
  yard R D ∩ Set.range W.nodes ⊆ Set.range R.nodes

def Confine : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g) (D : Set V), Grounded R D → Set.range R.nodes ⊆ Set.range W.nodes →
    Stays W R → Divides W R D → Confined W R D

def Separate : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g k : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g) (T : Drawing a b X k) (D : Set V), Grounded R D → Grounded T D →
    Set.range R.nodes ⊆ Set.range W.nodes → Set.range T.nodes ⊆ Set.range W.nodes →
    Confined W R D → Confined W T D → Disjoint (Set.range R.nodes) (Set.range T.nodes) →
      Disjoint (yard R D) (yard T D)

def Good (W : Drawing a b X h) (R : Drawing a b X g) (D : Set V) :=
  Disjoint (Set.range R.nodes) D ∧ Divides W R D ∧ ¬ Cross R (yard R D)

def DividingPair : Prop :=
  ∀ p, ∃ k : ℕ, ∀ r, ∃ s₀, ∀ s : ℕ, s₀ ≤ s → s%2 = 1 →
    ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M),
    Live (graph a b) → DeviceClique.Lacks p (graph a b) → ∀ W : Drawing a b X s,
    ∃ (D : Set V) (g : ℕ) (R : Fin 2 → Drawing a b X g),
      D.ncard ≤ k ∧ 5 ≤ g ∧ r < g ∧ g%2 = 1 ∧
      Disjoint (Set.range (R 0).nodes) (Set.range (R 1).nodes) ∧
      ∀ i, Set.range (R i).nodes ⊆ Set.range W.nodes ∧ Stays W (R i) ∧ Good W (R i) D

def FromPair : Prop := DividingPair → Twin

def PairRoute : Prop := DividingPair → SecondCompression → Pricing.Remaining → GeneralDelta

end GroupOptimization.GeneralDeltaIP.WallGraph
