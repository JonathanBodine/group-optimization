import GeneralDeltaChallenges.FlagLaws

/-! # Regular shores at bounded cut order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flag

open Finset Matrix Module Binary
open scoped Classical

variable {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

/-- Both natural minors on the same shore are regular. Order is tested separately. -/
def Small (S : Set ι) : Prop := Regular (project U S) ∧ Regular (sectionSpace U S)

/-- The order budget is inclusive. The restriction to orders at most L
corresponds to a tangle of order L + 1. -/
structure Tangle (L : ℕ) (P : Set ι → Prop) : Prop where
  orient : ∀ S, cutOrder U S ≤ L → (P S ↔ ¬ P Sᶜ)
  avoid : ∀ X Y Z, cutOrder U X ≤ L → cutOrder U Y ≤ L → cutOrder U Z ≤ L →
    P X → P Y → P Z → X ∪ Y ∪ Z ≠ Set.univ
  single : ∀ i, P {i}

/-- Only minors with strictly fewer nonregular layers need a previous bound. -/
def LowerCount (a : ℕ) : Prop :=
  ∀ {κ : Type} [Fintype κ] (V : Submodule (ZMod 2) (κ → ZMod 2)),
    Minor U V → nonregularity V < nonregularity U → regularDistance V ≤ a

def Split : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι),
    regularDistance B ≤ regularDistance (project B S) +
      regularDistance (project B Sᶜ) + cutOrder B S ∧
    regularDistance B ≤ regularDistance (sectionSpace B S) +
      regularDistance (sectionSpace B Sᶜ) + cutOrder B S

/-- The sharper two-cut threshold in 1c29a409301fa7a7, first assertion. -/
def Orientation : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (a L : ℕ), LowerCount B a →
    max (2 * a + L) (2 * L) < regularDistance B → Tangle B L (Small B)

end GroupOptimization.GeneralDeltaIP.Flag
