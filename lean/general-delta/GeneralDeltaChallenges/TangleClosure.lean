import GeneralDeltaChallenges.FlagTangle

/-! # Cut inequalities and closure of the small shores

The cut order is symmetric and submodular over any field. In a tangle
the designation of a shore applies only within the inclusive order
budget, as in 98c6ed174daf279d.
-/

namespace GroupOptimization.GeneralDeltaIP

namespace Binary

def CutLaws : Prop :=
  ∀ {K ι : Type} [Field K] [Fintype ι] (U : Submodule K (ι → K)) (X Y : Set ι),
    cutOrder U Xᶜ = cutOrder U X ∧
    cutOrder U (X ∪ Y) + cutOrder U (X ∩ Y) ≤ cutOrder U X + cutOrder U Y ∧
    cutOrder U (X \ Y) + cutOrder U (Y \ X) ≤ cutOrder U X + cutOrder U Y ∧
    cutOrder U (X ∪ Y) ≤ cutOrder U X + cutOrder U Y ∧
    cutOrder U (X ∩ Y) ≤ cutOrder U X + cutOrder U Y ∧
    cutOrder U (X \ Y) ≤ cutOrder U X + cutOrder U Y

end Binary

namespace Flag

open Binary

def TangleClosure : Prop :=
  ∀ {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {L : ℕ} {P : Set ι → Prop}, Tangle U L P →
    P ∅ ∧ ¬ P Set.univ ∧
    ∀ X Y, cutOrder U X ≤ L → P X →
      (¬ P Xᶜ) ∧
      (Y ⊆ X → cutOrder U Y ≤ L → P Y) ∧
      (cutOrder U (X ∩ Y) ≤ L → P (X ∩ Y)) ∧
      (cutOrder U (X \ Y) ≤ L → P (X \ Y)) ∧
      (cutOrder U Y ≤ L → P Y →
        X ∪ Y ≠ Set.univ ∧ (cutOrder U (X ∪ Y) ≤ L → P (X ∪ Y)))

end Flag

end GroupOptimization.GeneralDeltaIP
