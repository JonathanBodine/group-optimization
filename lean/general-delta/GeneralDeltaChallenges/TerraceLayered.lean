import GeneralDeltaChallenges.TerraceTraverse

/-! # Matching the height and grid parameters in the levels statement -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

structure Layered (G : Scene E V) (S : Set E) (p : M → V) (H : Set E) (U : Set V)
    (f : V → ℕ) (o : V) {n : ℕ} (t : Fin (n+1) → V)
    (R : Option (Grid.Vertex n) → Set V) : Prop where
  edges : H ⊆ G.graph
  ordinary : o ∉ U
  route : Route G.a G.b H U f
  rows : Rows G.a G.b H U f (3*(n+1))
  margin : Margin G S p ∅ H U f o (n+1)
  deep : ∀ e ∈ S, 3*(n+1) ≤ f (G.a e) ∧ 3*(n+1) ≤ f (G.b e)
  grid : Model G.a G.b G.graph src dst R
  apex : o ∈ R none
  tops : ∀ i, t i ∈ R (top i)
  inside : ∀ j, ∀ x ∈ R j, 3*(n+1) ≤ f x
  touch : vertices G.a G.b H ∩ (⋃ j, R j) ⊆ Set.range t
  paths : Traffic G.a G.b (induced G.a G.b H {x | 2*(n+1) ≤ f x}) U f (Set.range t) (n+1)

def Adjust : Prop :=
  ∀ {E V M : Type} {n : ℕ} (G : Scene E V) (S : Set E) (p : M → V)
    (H : Set E) (U : Set V) (f : V → ℕ) (o : V) (t : Fin (n+1) → V)
    (R : Option (Grid.Vertex n) → Set V), Layered G S p H U f o t R →
    Levels G S p H U (fun x ↦ f x - 2) o t R

def Placed (W : Relations.Space E) (S : Set E) (n : ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (d : ℕ) (G : Scene E V) (p : Fin (d+1) → V)
    (D : Set V) (H : Set E) (U : Set V) (f : V → ℕ) (o : V)
    (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V),
    W = total G ∧ Divide G S p D ∧ Layered G S p H U f o t R

def Site : Prop :=
  ∀ {E : Type} [Fintype E] {n : ℕ} (W : Relations.Space E) (S : Set E) (s w m : ℕ),
    Placed W S n → (2*s+1)*(2*w+2) < n → ReturnTest.Geometric W S m s w

end GroupOptimization.GeneralDeltaIP.Terrace
