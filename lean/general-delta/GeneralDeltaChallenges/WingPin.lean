import GeneralDeltaChallenges.WingGroups
import GeneralDeltaChallenges.BlockGood

/-! # Selecting groups to pin after deleting a small shore -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type}

def rankOn (B : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C) (S : Finset C) :=
  finrank (ZMod 2) (project B (region p S))

def packed (F : Finset (Finset C)) := F.biUnion id

/-- The selected union absorbs the marginal rank losses of
the remaining groups against the deleted set Y. -/
def Absorbs (r : Finset C → ℕ) (Y Z : Finset C) (F : Finset (Finset C)) : Prop :=
  ∀ A ∈ F, r (A ∪ Z) + r Y ≤ r (A ∪ Y) + r Z

def PinGroups : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (Y : Finset C) (F : Finset (Finset C)),
    (∀ A ∈ F, Disjoint Y A) →
    ∃ N : Finset (Finset C), N ⊆ F ∧ N.card ≤ order B p Y ∧
      Absorbs (rankOn B p) Y (packed N) (F \ N)

/-- B with Z pinned and Y deleted, keeping zero labels in both places. -/
def chop (B : Submodule (ZMod 2) (ι → ZMod 2)) (Y Z : Set ι) :=
  keep (center B Z) Yᶜ

def smallBudget (n : ℕ) := 10 * (2 * n + 2) ^ 2

def ChopRank : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (Y Z D : Set ι),
    finrank (ZMod 2) (project (chop B Y Z) D) + finrank (ZMod 2) (project B Z) =
      finrank (ZMod 2) (project B ((D \ Y) ∪ Z))

def ChopCost : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (Y Z : Set ι),
    Disjoint Y Z → Regular (project B Y) → Regular (sectionSpace B (Y ∪ Z)) →
    regularDistance B ≤ regularDistance (chop B Y Z) + cutOrder B Y + cutOrder B Z

def ChopSmall : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (Y Z D : Set ι),
    Disjoint Y Z → Disjoint D (Y ∪ Z) →
    Regular (project B (D ∪ Z)) → Regular (sectionSpace B (D ∪ Y)) →
    Flag.Small (chop B Y Z) D

def ChopFlags : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (Y Z : Set ι),
    Flag.nonregularity (chop B Y Z) ≤ Flag.nonregularity B

end GroupOptimization.GeneralDeltaIP.Wing
