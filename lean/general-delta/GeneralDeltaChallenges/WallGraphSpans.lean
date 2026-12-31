import GeneralDeltaChallenges.WallGraphContacts

/-! # Connecting arbitrarily assigned separated vertices of a drawn wall -/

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

def Channel : Prop :=
  ∀ {M V I J : Type} [Fintype I] [Fintype J] (a b : M → V) (X : Set M)
    (h : ℕ) (W : Drawing a b X h) (n : ℕ) (x : I → Tracks.Mark W.d) (f : I → J),
    Fintype.card I + Fintype.card J ≤ n → 2*margin n ≤ h → Clear W.d x (margin n) →
    ∃ A : J → Set V, Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      (∀ j, A j ⊆ Set.range W.nodes ∧ Tied a b X (A j)) ∧
      ∀ i, W.nodes (x i) ∈ A (f i)

def widthNeed (p : ℕ) := 2*p*p + p

def spacing (p : ℕ) := margin (widthNeed p)

def Chord (W : Drawing a b X h) (x y : Tracks.Mark W.d) (S : Set V) :=
  W.nodes x ∈ S ∧ W.nodes y ∈ S ∧ Tied a b Set.univ S ∧
    ∀ z, W.nodes z ∈ S → z = x ∨ z = y

def Spans (W : Drawing a b X h) {I : Type} (x : I × Bool → Tracks.Mark W.d)
    (S : I → Set V) (d : ℕ) :=
  Clear W.d x d ∧ (∀ i, Chord W (x (i,false)) (x (i,true)) (S i)) ∧
    Pairwise (fun i j ↦ Disjoint (S i) (S j))

def ManySpans : Prop :=
  ∀ {M V I : Type} [Fintype I] (a b : M → V) (X : Set M)
    (h : ℕ) (W : Drawing a b X h) (p : ℕ) (x : I × Bool → Tracks.Mark W.d) (S : I → Set V),
    p*p ≤ Fintype.card I → 2*spacing p ≤ h → Spans W x S (spacing p) →
    HasMinor (graph a b) (Clique.gradient p)

end GroupOptimization.GeneralDeltaIP.WallGraph
