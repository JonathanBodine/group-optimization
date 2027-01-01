import GeneralDeltaChallenges.Paper2TUTrees

/-! # Proper shore sizes for signed sum trees -/

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open StarRefinement

/-- Local properness gives enough real labels on both shores at every edge. -/
def ProperSides : Prop :=
  ∀ {T : SumTree} {n : ℕ}, T.proper n →
    ∀ l ∈ T.links, l.keys.length < (T.leftShore l n).ncard ∧
      l.keys.length < (T.leftShore l n)ᶜ.ncard

def SignedTrees : Prop := Paper.S2.SignedLaminarTrees ∧ ProperSides

end GroupOptimization.GeneralDeltaIP.Astra.Regular
