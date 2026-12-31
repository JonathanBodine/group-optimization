import GeneralDeltaChallenges.StripClear

/-! # Returning from strip pins to a prescribed list of observations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Strip

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Replication

variable {E F I J M N L : Type} {A B C D S R X Y H V P Q : Set I}
    {U W : Space I} {x y : Bits I} {k m n r w : ℕ}

open Exterior

def ends (M : Type) (q : J → E) := Set.range (Sum.map q (id : M → M))

def EndsBound : Prop :=
  ∀ {E J M : Type} [Fintype E] [Fintype J] [Fintype M] (q : J → E),
    (ends M q).ncard ≤ Fintype.card J + Fintype.card M

def SameObservation : Prop :=
  ∀ {E J M : Type} (T : Relations.Rel E M) (P Q : Set E) (q : J → E),
    response T (Sum.inl '' P) (ends M q) = response T (Sum.inl '' Q) (ends M q) ↔
      observe T Pᶜ q = observe T Qᶜ q

def stripSystem (T : Relations.Rel E M) (D H V : Set E) :=
  center T (Sum.inl '' (Dᶜ \ (H ∪ V)))

def clears [Fintype E] [Fintype M] (T : Relations.Rel E M) (D H V C : Set E)
    (q : J → E) (w : ℕ) :=
  linearWidth (clear (stripSystem T D H V) (ends M q) (Sum.inl '' H) (Sum.inl '' V)
    (Sum.inl '' C)) ≤ w

def finalPins (D H V C : Set E) := (Dᶜ \ (H ∪ V)) ∪ C

def ClearObservations : Prop :=
  UniqueWidth → ∀ h : ℕ, ∃ w : ℕ,
    ∀ {E J M : Type} [Fintype E] [Fintype J] [Fintype M] (T : Relations.Rel E M)
      (D H V : Set E) (q : J → E), Fintype.card J + Fintype.card M ≤ h →
    Disjoint H V → Disjoint (Set.range q) (H ∪ V) →
    ∃ C ⊆ H ∪ V, observe T (finalPins D H V C)ᶜ q = observe T D q ∧ clears T D H V C q w

end GroupOptimization.GeneralDeltaIP.Strip
