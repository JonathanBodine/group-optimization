import GeneralDeltaChallenges.RingsJoins

/-! # Two sufficient configurations in a wall compass -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

open Block Compass Device

/-- The size of both configurations may be prescribed before seeing the display. -/
def Configurations : Prop :=
  ∀ N h : ℕ, 1 ≤ h → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (W : Space E), Displayed (@Spokes) W r →
    ∃ (I : Type) (_ : Fintype I) (Z : Space I) (S : Set I), Compression W Z ∧
      h < branchWidth (project Z S) ∧ h < branchWidth (project Z Sᶜ) ∧
      (Placed Z S N ∨ ∃ n ≥ N, Terrace.Placed Z S n)

def Place : Prop := Configurations → ReturnTest.Place

def Second : Prop := Configurations → SecondCompression

def Main : Prop := Configurations → Pricing.Remaining → GeneralDelta

end GroupOptimization.GeneralDeltaIP.Rings
