import GeneralDeltaChallenges.WingPin
import GeneralDeltaChallenges.WingPorts

/-! # From concentrated marks to groups of order at most one -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type}

/-- On the retained labels, the disjoint groups contain every surviving
bad wing. All other wings can be attached by a triangle. -/
structure Pruned (B : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C)
    (Y Z : Finset C) (F : Finset (Finset C)) : Prop where
  apart : Disjoint Y Z
  separate : ∀ A ∈ F, Disjoint A (Y ∪ Z)
  disjoint : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B
  good : ∀ c, c ∉ Y ∪ Z → c ∉ packed F → ¬ BadWing B (fiber p c)
  groups : ∀ A ∈ F,
    let W := chop B (region p Y) (region p Z)
    cutOrder W (region p A) ≤ 1 ∧ Flag.Small W (region p A)

def OrderDrop : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (Y Z A : Finset C),
    Disjoint Y Z → Disjoint A (Y ∪ Z) →
    rankOn B p (A ∪ Z) + rankOn B p Y ≤ rankOn B p (A ∪ Y) + rankOn B p Z →
    order B p (Y ∪ A) ≤ order B p Y + 1 →
      cutOrder (chop B (region p Y) (region p Z)) (region p A) ≤ 1

def Pruning : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (P : Set ι → Prop) (p : ι → C) (M Y : Finset C) (F : Finset (Finset C)) (n : ℕ),
    Flag.Tangle B (smallBudget n) P →
    (∀ S, cutOrder B S ≤ smallBudget n → P S → Flag.Small B S) →
    (∀ c, BadWing B (fiber p c) → c ∈ M) → order B p Y < 2 * n →
    Groups (order B p) (fun S ↦ P (region p S)) M Y F →
      ∃ Z H, Pruned B p Y Z H ∧
        regularDistance B ≤ regularDistance (chop B (region p Y) (region p Z)) + smallBudget n

def Rebuild : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (P : Set ι → Prop) (p : ι → C) (I : Set ι) (Y Z : Finset C) (F : Finset (Finset C)),
    ThreeConnected B → System B P p I → Pruned B p Y Z F →
      regularDistance (chop B (region p Y) (region p Z)) ≤
        2 * 2 ^ (Flag.nonregularity B + 1) + 4 * regularDistance (center B I)

def ViaMarks : Prop := MarkBound → Flag.RestoreTwo

end GroupOptimization.GeneralDeltaIP.Wing
