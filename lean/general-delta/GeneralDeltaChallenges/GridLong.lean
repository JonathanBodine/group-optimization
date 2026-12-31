import GeneralDeltaChallenges.GridBundle

/-! # Long circuits forced by large balanced cuts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def LiftCircuit : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (D F : Set E),
    Circuit (center U D) F → Disjoint D F →
    ∃ C : Set E, Circuit U C ∧ F ⊆ C ∧ C ⊆ F ∪ D

def JoinCircuits : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (C F : Set E),
    Circuit U C → Circuit U F → Disjoint C F → overlap U C F = 0 →
    Connects U C F 1 →
    ∃ G : Set E, Circuit U G ∧ (G ∩ C).Nonempty ∧ C.ncard + F.ncard < 2 * G.ncard

def ConnectedPart (U : Space E) (A : Set E) : Prop :=
  cutOrder U A = 0 ∧ ∀ S ⊂ A, S.Nonempty → 0 < cutOrder U S

def Shorter : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (C A : Set E),
    ConnectedPart U A → C ⊆ A → Circuit U C → 2 ≤ C.ncard →
    (∀ D ⊆ A, Circuit U D → D.ncard ≤ C.ncard) →
    ∀ F ⊆ A, Circuit (center U C) F → F.ncard < C.ncard

def Balanced (U : Space E) (W : Set E) (p k : ℕ) : Prop :=
  ∀ S : Set E, p ≤ (W ∩ S).ncard → p ≤ (W \ S).ncard → k ≤ cutOrder U S

def LongCircuit : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (W : Set E) (p a : ℕ),
    1 ≤ p → 3*p ≤ W.ncard → Balanced U W p (a^2 + 1) →
    ∃ C : Set E, Circuit U C ∧ a < C.ncard

end GroupOptimization.GeneralDeltaIP.Grid
