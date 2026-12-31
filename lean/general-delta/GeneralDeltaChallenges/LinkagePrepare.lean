import GeneralDeltaChallenges.LinkageStrip

/-! # Width and linked separators for one choice of pins -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Linkage

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Exterior Strip Relations Block

def Prepare : Prop :=
  ∀ h : ℕ, ∃ w : ℕ,
    ∀ {F M J : Type} [Fintype F] [Fintype M] [Fintype J]
      (T : Relations.Rel F M) (D H R : Set F) (q : J → F),
    Fintype.card J + Fintype.card M ≤ h → Disjoint H R → Disjoint (Set.range q) (H ∪ R) →
    ∃ C ⊆ H ∪ R, observe T (finalPins D H R C)ᶜ q = observe T D q ∧ clears T D H R C q w ∧
      ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (A B : Set V) (L : Set (Set V)),
      shown T D H R C a b → layers a b A B L → 2*w+2 ≤ L.ncard → separated a b A B w

end GroupOptimization.GeneralDeltaIP.Linkage
