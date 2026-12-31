import GeneralDeltaChallenges.LinkageBarrier

/-! # Both halves of disjoint connections at a tight separator -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Linkage

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E}
    {A B C D F G K S T : Set V} {P L : Set (Set V)} {i j u v : V} {m n k r w : ℕ}

def Connects (a b : E → V) (A K B : Set V) (f : K → Set V) :=
  Pairwise (fun i j ↦ Disjoint (f i) (f j)) ∧
  ∀ i, whole a b (f i) ∧ i.val ∈ f i ∧ meets B (f i) ∧ f i ⊆ insert i.val A

def Split : Prop :=
  ∀ {E V : Type} (a b : E → V) (A B D K S : Set V) (u : V),
    Barrier a b A B D K → whole a b S → K ∩ S = {u} →
    whole a b (S ∩ (D ∪ K)) ∧ whole a b (S \ D)

def Halves : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (A B D K : Set V) (P : Set (Set V)),
    Barrier a b A B D K → paths a b A B P → K.ncard = P.ncard →
    ∃ f g : K → Set V, Connects a b D K A f ∧ Connects a b (D ∪ K)ᶜ K B g ∧
      ∀ i, f i ∪ g i ∈ P ∧ f i ∩ g i = {i.val}

def layers (a b : E → V) (A B : Set V) (L : Set (Set V)) :=
  L.Pairwise Disjoint ∧ (∀ U ∈ L, whole a b U) ∧
  ∀ S, crosses a b A B S → ∀ U ∈ L, meets U S

def SmallCut : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (A B : Set V) (L : Set (Set V))
    (w : ℕ), layers a b A B L → 2*w+2 ≤ L.ncard → linearWidth (WallGraph.graph a b) ≤ w →
    ∃ D K, Barrier a b A B D K ∧ K.ncard ≤ w+1 ∧
      (∃ f, Connects a b D K A f) ∧ (∃ g, Connects a b (D ∪ K)ᶜ K B g)

end GroupOptimization.GeneralDeltaIP.Linkage
