import GeneralDeltaChallenges.GridConnect

/-! # Preserving a linking set while contracting terminal labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def ExactLink : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E) (k : ℕ),
    Disjoint S T → overlap U S T ≤ k → Connects U S T k →
    ∃ J : Set E, LinkingSet U S T J ∧ capacity U S T J = k

def Keep (U : Space E) (S T J : Set E) (k : ℕ) :=
  ∃ X ⊆ S, ∃ Y ⊆ T, X.ncard = k ∧ Y.ncard = k ∧
    let W := center U ((S \ X) ∪ (T \ Y))
    LinkingSet W X Y J ∧ capacity W X Y J = k ∧ Connects W X Y k

def KeepLink : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S T J : Set E) (k : ℕ),
    Disjoint S T → rk U (S ∪ T) = (S ∪ T).ncard →
    LinkingSet U S T J → capacity U S T J = k → Keep U S T J k

def PinShrink : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E) (k : ℕ),
    Disjoint S T → rk U (S ∪ T) = (S ∪ T).ncard → Connects U S T k →
    ∃ J : Set E, LinkingSet U S T J ∧ capacity U S T J = k ∧ Keep U S T J k

end GroupOptimization.GeneralDeltaIP.Grid
