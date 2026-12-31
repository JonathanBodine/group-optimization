import GeneralDeltaChallenges.SceneryWindow

/-! # Partitions of the surviving physical edges at a separator -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def discarded (A B P : Set E) := (A ∩ P) ∪ (B \ P)

def outside (A B P R : Set E) := (discarded A B P ∪ R)ᶜ

def labels (A B P R : Set E) : (outside A B P R) ⊕ R → E :=
  Sum.elim Subtype.val Subtype.val

structure Frontier (G : Scene E V) (S : Set E) (p : M → V) (A B P : Set E)
    (D : Set V) (q : N → V) (R : Set E) : Prop where
  far : Far G S D q (Subtype.val : outside A B P R → E)
  near : Near G D (Subtype.val : R → E)
  off : Disjoint R S
  roots : ∀ i, p i ∉ D

def Keep : Prop :=
  ∀ {E : Type} (A B P R : Set E), kept A B P (labels A B P R)

def Factor : Prop :=
  ∀ {E V M N : Type} (G : Scene E V) (S : Set E) (p : M → V) (A B P : Set E)
    (c : V → V) (D : Set V) (q : N → V) (R : Set E),
    Window G S p A B → Collapse G (A ∩ P) c →
    Frontier (reroute G c) S p A B P D q R →
      actual (shore G S p) A P (labels A B P R) =
        series (exposed (reroute G c) S q (Subtype.val : outside A B P R → E))
          (edgeSide (c ∘ G.a ∘ (Subtype.val : R → E)) (c ∘ G.b ∘ Subtype.val)
            (Sum.elim q p) Set.univ)

end GroupOptimization.GeneralDeltaIP.Scenery
