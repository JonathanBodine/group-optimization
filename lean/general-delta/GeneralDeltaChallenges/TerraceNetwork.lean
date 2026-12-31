import GeneralDeltaChallenges.TerraceEarly

/-! # Attaching a barrier to the spoked grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def top (i : Fin (n+1)) : Option (Grid.Vertex n) := some (i,0)

def contacts (o : V) (K : Set V) : Option K → V := fun i ↦ i.elim o Subtype.val

structure Roots (G : Scene E V) (H : Set E) (f : V → ℕ) (o : V) {n : ℕ}
    (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V) : Prop where
  model : Model G.a G.b G.graph src dst R
  apex : o ∈ R none
  tops : ∀ i, t i ∈ R (top i)
  deep : ∀ j, ∀ x ∈ R j, 3*n ≤ f x
  touch : vertices G.a G.b H ∩ (⋃ j, R j) ⊆ Set.range t

structure Network (G : Scene E V) (H : Set E) (U : Set V) (f : V → ℕ) (o : V) {n : ℕ}
    (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V) : Prop where
  edges : H ⊆ G.graph
  ordinary : o ∉ U
  route : Route G.a G.b H U f
  rows : Rows G.a G.b H U f (3*n)
  grid : Roots G H f o t R
  traffic : Traffic G.a G.b H U f (Set.range t) n

def Link : Prop :=
  ∀ {E V : Type} [Fintype E] {n : ℕ} (G : Scene E V) (H : Set E)
    (U : Set V) (f : V → ℕ) (o : V) (t : Fin (n+1) → V)
    (R : Option (Grid.Vertex n) → Set V) (D K : Set V),
    Network G H U f o t R → Disjoint D K → D ∪ K ⊆ {x | x ∈ U ∧ f x < 3*n} →
    (∃ g, Connects (sub G.a H) (sub G.b H) (D ∪ K)ᶜ K (Set.range t) g) →
    ∃ (I : Type) (_ : Fintype I) (i : I → E),
      Near G D i ∧ linkedFan (G.a ∘ i) (G.b ∘ i) (contacts o K)

end GroupOptimization.GeneralDeltaIP.Terrace
