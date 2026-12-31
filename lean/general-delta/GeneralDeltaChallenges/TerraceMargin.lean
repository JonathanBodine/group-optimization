import GeneralDeltaChallenges.TerraceNetwork

/-! # A levels separator gives a tested fan frontier -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

structure Margin (G : Scene E V) (S : Set E) (p : M → V) (Z H : Set E)
    (U : Set V) (f : V → ℕ) (o : V) (n : ℕ) : Prop where
  border : G.rim ⊆ insert o (slice U f 0)
  roots : ∀ i, 3*n ≤ f (p i)
  outer : ∀ e ∈ (G.graph \ S) \ Z, e ∈ H ∨ G.a e = o ∨ G.b e = o

def Split : Prop :=
  ∀ {E V M : Type} {n : ℕ} (G : Scene E V) (S : Set E) (p : M → V)
    (A B P H : Set E) (U : Set V) (f : V → ℕ) (o : V) (D K Y : Set V),
    Margin G S p (discarded A B P) H U f o n → o ∉ U →
    Barrier (sub G.a H) (sub G.b H) (slice U f 0) Y D K →
    D ∪ K ⊆ {x | x ∈ U ∧ f x < 3*n} →
    ∃ R : Set E, Frontier G S p A B P D (contacts o K) R

def AtCut : Prop :=
  ∀ {E V M : Type} [Fintype E] [Fintype V] {n : ℕ} (G : Scene E V) (S : Set E)
    (p : M → V) (A B P H : Set E) (U : Set V) (f : V → ℕ) (o : V)
    (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V) (w : ℕ),
    Network G H U f o t R → Margin G S p (discarded A B P) H U f o n → w+2 < n →
    (∃ D K, Barrier (sub G.a H) (sub G.b H) (slice U f 0) (Set.range t) D K ∧
      K.ncard ≤ w+1) → Scenery.Fan G S p A B P

end GroupOptimization.GeneralDeltaIP.Terrace
