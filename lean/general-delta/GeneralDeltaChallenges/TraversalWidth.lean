import GeneralDeltaChallenges.TraversalMesh

/-! # Crossing between consecutive prefixes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Traversal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair WallGraph Clique

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E} {D D' A B C H K : Set V}
    {P L : Set (Set V)} {i j u v : V} {e : E} {m n k r w : ℕ} {x y z : Bits V}

def ZeroStep : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (L P : Set (Set V)) (X : Set E) (e : E),
    Mesh a b L P → 2 ≤ L.ncard → 2 ≤ P.ncard → e ∉ X →
    resolves a b X Xᶜ ∅ → resolves a b (insert e X) (insert e X)ᶜ ∅ →
    carrier a b Xᶜ L ∅ → ¬carrier a b (insert e X) L ∅

def hasSide (a b : E → V) (X : Set E) (L : Set (Set V)) (w : ℕ) :=
  ∃ D, D.ncard ≤ w ∧ carrier a b X L D

def SideChange : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (L P : Set (Set V)) (X : Set E)
    (e : E) (w : ℕ), Mesh a b L P → 2*w+2 ≤ L.ncard → w+2 ≤ P.ncard → e ∉ X →
    orderCut a b X ≤ w → orderCut a b (insert e X) ≤ w →
    hasSide a b (insert e X) L w → hasSide a b X L w

def Wide : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V)
    (L P : Set (Set V)) (w : ℕ), Mesh a b L P →
    2*w+2 ≤ L.ncard → w+2 ≤ P.ncard → w < linearWidth (graph a b)

def Traversals : Prop :=
  ∀ {E V I J : Type} [Fintype E] [Fintype V] [Fintype I] [Fintype J]
    (a b : E → V) (L : I → Set V) (P : J → Set V) (w : ℕ),
    Pairwise (fun i j ↦ Disjoint (L i) (L j)) → Pairwise (fun i j ↦ Disjoint (P i) (P j)) →
    (∀ i, whole a b (L i)) → (∀ j, whole a b (P j)) → (∀ i j, meets (L i) (P j)) →
    2*w+2 ≤ Fintype.card I → w+2 ≤ Fintype.card J → w < linearWidth (graph a b)

end GroupOptimization.GeneralDeltaIP.Traversal
