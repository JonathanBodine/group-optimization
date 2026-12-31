import GeneralDeltaChallenges.RelationGroups
import GeneralDeltaChallenges.RelationSplit

/-! # One-dimensional extensions of a grouped section -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type}

def bump (U : Space I) (v : Bits I) := U ⊔ Submodule.span (ZMod 2) {v}

def OneMore (T L : Rel E M) (y : Bits (E ⊕ M)) :=
  y ∈ T ∧ y ∉ L ∧ Section T (bump L y)

def ShortLift : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (y : Bits (E ⊕ M)),
    EvenMarks T → Maximum T s r → Grouped T L s r g C → OneMore T L y →
    ∃ u ∈ L, wt (marks E M (y+u)) ≤ 2

def Append : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (y : Bits (E ⊕ M))
    (a b : M), Grouped T L s r g C → OneMore T L y →
    a ∈ active L → b ∉ active L → marks E M y = pair a b →
    ∃ g' : M → I, Grouped T (bump L y) s r g' C ∧ active (bump L y) = insert b (active L)

def TwoNew : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (y : Bits (E ⊕ M))
    (a b : M), Maximum T s r → Grouped T L s r g C → OneMore T L y →
    a ∉ active L → b ∉ active L → a ≠ b → marks E M y = pair a b →
    ∀ j ∈ live L, y j = 0

def Fresh : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (y : Bits (E ⊕ M)),
    EvenMarks T → Maximum T s r → Grouped T L s r g C → MaxGroup T L s r →
    OneMore T L y → (∃ b ∉ active L, y (.inr b) ≠ 0) →
      wt (marks E M ((live L)ᶜ.indicator y)) = 2 ∧ (live L)ᶜ.indicator y ∈ T

end GroupOptimization.GeneralDeltaIP.Relations
