import GeneralDeltaIP.ThinPacking.Results
import GeneralDeltaIP.InteriorHull.Results
import GeneralDeltaIP.LiftInduction.Results
import GeneralDeltaIP.GuideProgram.Results

/-! # The two combinatorial inputs to TU splitting and guided pricing -/

namespace GroupOptimization.GeneralDeltaIP.Gain

theorem splittingViaPacking : SplittingViaPacking := fun packing residue ↦
  liftInduction (thinViaPacking packing) (interiorViaWidth flatness (widthReduction residue))

theorem two_splitting_of_packing (pack : PositivePacking) {d : ℕ} (hd : 0 < d) :
    TUSplitting 2 d :=
  two_splitting hd (thinViaPacking pack 1 d zero_lt_one hd)

theorem withGuide_of_splitting (split : GeneralSplitting) (D k a : ℕ) (hD : 0 < D) :
    WithGuide D k a :=
  guideTransfer D k a hD (Pricing.guidedTransfer D D k a
    (suppliedReduction D D k a hD (split a _ (gainBound_pos k a hD))))

theorem guidedIP_of_packing (pack : PositivePacking) (residue : ResidueWidth)
    (D k a : ℕ) (hD : 0 < D) : WithGuide D k a :=
  withGuide_of_splitting (splittingViaPacking pack residue).1 D k a hD

theorem twoGainIP_of_packing (pack : PositivePacking) (D k : ℕ) (hD : 0 < D) :
    WithGuide D k 2 :=
  guideTransfer D k 2 hD (Pricing.guidedTransfer D D k 2
    (suppliedReduction D D k 2 hD (two_splitting_of_packing pack (gainBound_pos k 2 hD))))

end GroupOptimization.GeneralDeltaIP.Gain
