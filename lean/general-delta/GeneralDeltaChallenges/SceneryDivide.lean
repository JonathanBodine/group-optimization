import GeneralDeltaChallenges.Scenery

/-! # Separating the inside from the exterior -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def shore (G : Scene E V) (S : Set E) (p : M → V) :=
  view G (G.graph \ S) id p

structure Divide (G : Scene E V) (S : Set E) (p : M → V) (D : Set V) : Prop where
  edges : S ⊆ G.graph
  roots : Injective p
  miss : ∀ i, p i ∉ D
  border : G.rim ⊆ D ∪ Set.range p
  inner : ∀ e ∈ S, G.a e ∉ D ∧ G.b e ∉ D
  outer : ∀ e ∈ G.graph \ S, G.a e ∈ D ∪ Set.range p ∧ G.b e ∈ D ∪ Set.range p

def BoundaryValues : Prop :=
  ∀ {E V : Type} (G : Scene E V) (x y : Bits V),
    (∀ i ∈ G.rim, x i = y i) → G.extra x = G.extra y

def Split : Prop :=
  ∀ {E V M : Type} (G : Scene E V) (S : Set E) (p : M → V) (D : Set V),
    Divide G S p D → Pair.Supported (domain (shore G S p)) Sᶜ ∧
      translation (shore G S p) ∧ freeInput (shore G S p) ∧
      total G = PairRepair.matching (edgeSide G.a G.b p S) (shore G S p)

end GroupOptimization.GeneralDeltaIP.Scenery
