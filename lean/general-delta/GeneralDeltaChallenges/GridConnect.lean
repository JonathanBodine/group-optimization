import GeneralDeltaChallenges.GridReduction
import GeneralDeltaChallenges.MarkLink
import GeneralDeltaChallenges.Relations

/-! # Connectivity and independent linking sets on binary labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def Connects (U : Space E) (S T : Set E) (k : ℕ) : Prop :=
  ∀ A : Set E, S ⊆ A → Disjoint A T → k ≤ cutOrder U A

def overlap (U : Space E) (S T : Set E) := rk U S + rk U T - rk U (S ∪ T)

def capacity (U : Space E) (S T J : Set E) := overlap (center U J) S T

def nullity (U : Space E) (X : Set E) := X.ncard - rk U X

structure LinkingSet (U : Space E) (S T J : Set E) : Prop where
  off : Disjoint (S ∪ T) J
  ind : rk U J = J.ncard
  left : rk U (S ∪ J) = rk U S + J.ncard
  right : rk U (T ∪ J) = rk U T + J.ncard

def Shrink : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E) (g : ℕ),
    Disjoint S T → Connects U S T g → ∃ X ⊆ S, X.ncard = g ∧ Connects U X T g

def SharedTerminal : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S T X : Set E) (g : ℕ),
    Disjoint S T → Disjoint (S ∪ T) X → 2*g ≤ X.ncard + 1 →
    Connects U S X X.ncard → Connects U T X X.ncard → Connects U S T g

def MaximumLink : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E) (k : ℕ),
    Disjoint S T → Connects U S T k → ∃ J : Set E, LinkingSet U S T J ∧ k ≤ capacity U S T J

def LinkCapacity : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S T J : Set E),
    Disjoint S T → LinkingSet U S T J → ∀ H ⊆ J,
      LinkingSet U S T H ∧
      capacity U S T H = overlap U S T + nullity (center U (S ∪ T)) H ∧
      Connects U S T (capacity U S T H)

def CommonBasis : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E),
    Disjoint S T → S.ncard = T.ncard → Connects U S T S.ncard →
      ∃ C : Set E, Disjoint (S ∪ T) C ∧
        rk U (S ∪ C) = (S ∪ C).ncard ∧ rk U (T ∪ C) = (T ∪ C).ncard ∧
        rk U (S ∪ C) = finrank (ZMod 2) U ∧ rk U (T ∪ C) = finrank (ZMod 2) U

end GroupOptimization.GeneralDeltaIP.Grid
