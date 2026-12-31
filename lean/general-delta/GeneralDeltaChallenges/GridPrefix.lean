import GeneralDeltaChallenges.GridPadded

/-! # Tight cuts in an order of the exterior -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def Tight (U : Space E) (S T : Set E) (k : ℕ) (A : Set E) :=
  S ⊆ A ∧ Disjoint A T ∧ cutOrder U A = k

def PairedCuts (U : Space E) (S T : Set E) (k : ℕ) (e : E) :=
  ∃ A : Set E, e ∉ A ∧ Tight U S T k A ∧ Tight U S T k (insert e A)

def prefixSet (S T : Set E) (f : E → ℕ) (i : ℕ) :=
  S ∪ {e | e ∉ S ∪ T ∧ f e < i}

def OrderedCuts (U : Space E) (S T : Set E) (k : ℕ) :=
  ∃ f : E → ℕ, Set.InjOn f (S ∪ T)ᶜ ∧ ∀ i, Tight U S T k (prefixSet S T f i)

def TightStep : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E) (k : ℕ) (e : E),
    Disjoint S T → Connects U S T k → e ∉ S ∪ T →
    (¬ Connects (center U {e}) S T k ∨ ¬ Connects (free U {e}) S T k) →
    PairedCuts U S T k e

def ChainCuts : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E) (k : ℕ),
    Disjoint S T → Connects U S T k →
    (S ∪ T)ᶜ.Nonempty → (∀ e ∉ S ∪ T, PairedCuts U S T k e) → OrderedCuts U S T k

def TightOrder : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E) (k : ℕ),
    Disjoint S T → Connects U S T k → (S ∪ T)ᶜ.Nonempty →
    (∀ e ∉ S ∪ T, ¬ Connects (center U {e}) S T k ∨ ¬ Connects (free U {e}) S T k) →
      OrderedCuts U S T k

def PaddedOrder : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E) (k : ℕ),
    Disjoint S T → Connects U S T k → S.ncard = k → T.ncard = k →
    (∀ e ∉ S ∪ T, cutOrder U {e} = 0 ∨
      ¬ Connects (center U {e}) S T k ∨ ¬ Connects (free U {e}) S T k) →
      OrderedCuts U S T k

end GroupOptimization.GeneralDeltaIP.Grid
