import GeneralDeltaChallenges.SceneryDivide

/-! # Contracting graph edges without moving the contacts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def reroute (G : Scene E V) (c : V → V) : Scene E V :=
  { G with a := c ∘ G.a, b := c ∘ G.b }

structure Collapse (G : Scene E V) (P : Set E) (c : V → V) : Prop where
  constant : ∀ e ∈ P, c (G.a e) = c (G.b e)
  preserve : ∀ x : Bits V, (∀ e ∈ P, x (G.a e) = x (G.b e)) → x ∘ c = x

def CollapseExists : Prop :=
  ∀ {E V : Type} (G : Scene E V) (P : Set E), ∃ c, Collapse G P c

def CollapseFix : Prop :=
  ∀ {E V : Type} {G : Scene E V} {P : Set E} {c : V → V}, Collapse G P c →
    (∀ {I : Type} (f : V → I), (∀ e ∈ P, f (G.a e) = f (G.b e)) → f ∘ c = f) ∧
    (∀ x ∉ WallGraph.vertices G.a G.b P, c x = x) ∧ ∀ x, c (c x) = c x

def TotalPin : Prop :=
  ∀ {E V : Type} {G : Scene E V} {P : Set E} {c : V → V}, Collapse G P c →
    P ⊆ G.graph → (∀ v ∈ G.rim, c v = v) →
    total (reroute G c) = center (total G) P

def ShorePin : Prop :=
  ∀ {E V M : Type} {G : Scene E V} {P : Set E} {c : V → V}, Collapse G P c →
    ∀ (S : Set E) (p : M → V), P ⊆ G.graph \ S → (∀ v ∈ G.rim, c v = v) →
    (∀ i, c (p i) = p i) →
    shore (reroute G c) S p = center (shore G S p) (Sum.inl '' P)

end GroupOptimization.GeneralDeltaIP.Scenery
