import GeneralDeltaChallenges.LinkageHalves
import GeneralDeltaChallenges.StripObserve

/-! # The separator produced by optimizing a bounded experiment -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Linkage

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E}
    {A B C D F G K S T : Set V} {P L : Set (Set V)} {i j u v : V} {m n k r w : ℕ}

open Exterior Strip Relations Block

def separated (a b : E → V) (A B : Set V) (w : ℕ) :=
  ∃ D K, Barrier a b A B D K ∧ K.ncard ≤ w+1 ∧
    (∃ f, Connects a b D K A f) ∧ (∃ g, Connects a b (D ∪ K)ᶜ K B g)

def shown {M F : Type} (T : Relations.Rel F M) (D H R C : Set F) (a b : E → V) :=
  visible (center (stripSystem T D H R) ((Sum.inl '' H) ∩ (Sum.inl '' C)))
    (leftOver (Sum.inl '' H) (Sum.inl '' R) (Sum.inl '' C)) a b

def ClearedCut : Prop :=
  ∀ {F M J E V : Type} [Fintype F] [Fintype M] [Fintype E] [Fintype V]
    (T : Relations.Rel F M) (D H R C : Set F) (q : J → F) (w : ℕ)
    (a b : E → V) (A B : Set V) (L : Set (Set V)),
    clears T D H R C q w → shown T D H R C a b → layers a b A B L →
    2*w+2 ≤ L.ncard → separated a b A B w

def LinkedStrip : Prop :=
  UniqueWidth → ∀ h : ℕ, ∃ w : ℕ,
    ∀ {F M J : Type} [Fintype F] [Fintype M] [Fintype J]
      (T : Relations.Rel F M) (D H R : Set F) (q : J → F),
    Fintype.card J + Fintype.card M ≤ h → Disjoint H R → Disjoint (Set.range q) (H ∪ R) →
    ∃ C ⊆ H ∪ R, observe T (finalPins D H R C)ᶜ q = observe T D q ∧
      ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (A B : Set V) (L : Set (Set V)),
      shown T D H R C a b → layers a b A B L → 2*w+2 ≤ L.ncard → separated a b A B w

end GroupOptimization.GeneralDeltaIP.Linkage
