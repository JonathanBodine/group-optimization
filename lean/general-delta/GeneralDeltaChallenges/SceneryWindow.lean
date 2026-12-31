import GeneralDeltaChallenges.SceneryFar

/-! # Projecting the specialized strip onto ordinary gradients -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

structure Window (G : Scene E V) (S : Set E) (p : M → V) (A B : Set E) : Prop where
  graph : A ∪ B ⊆ G.graph \ S
  rim : Disjoint (WallGraph.vertices G.a G.b A) G.rim
  roots : ∀ i, p i ∉ WallGraph.vertices G.a G.b A

structure Strict (G : Scene E V) (S : Set E) (p : M → V) (A B P : Set E)
    (j : I → E) (X : Set V) : Prop where
  injective : Injective j
  labels : Set.range j ⊆ leftOver A B P
  inside : ∀ i, G.a (j i) ∈ X ∧ G.b (j i) ∈ X
  rim : Disjoint X G.rim
  roots : ∀ i, p i ∉ X
  away : ∀ e ∈ (G.graph \ S) \ (A ∪ B), G.a e ∉ X ∧ G.b e ∉ X

def WindowFix : Prop :=
  ∀ {E V M : Type} {G : Scene E V} {S A B P : Set E} {p : M → V} {c : V → V},
    Window G S p A B → Collapse G (A ∩ P) c →
    A ∩ P ⊆ G.graph \ S ∧ (∀ v ∈ G.rim, c v = v) ∧ ∀ i, c (p i) = p i

def Visible : Prop :=
  ∀ {E V I M N : Type} (G : Scene E V) (S : Set E) (p : M → V) (v : M → N)
    (D A B P : Set E) (c : V → V) (j : I → E) (X : Set V),
    Window G S p A B → Collapse G (A ∩ P) c → Strict (reroute G c) S p A B P j X →
    shown (restrictTo v (shore G S p)) D A B P (c ∘ G.a ∘ j) (c ∘ G.b ∘ j)

end GroupOptimization.GeneralDeltaIP.Scenery
