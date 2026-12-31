import GeneralDeltaIP.LayoutReduction.Results
import GeneralDeltaIP.Localization.Results
import GeneralDeltaIP.CrossingBound.Results
import GeneralDeltaIP.OppositeSupply.Results
import GeneralDeltaIP.TreeGates.Results
import GeneralDeltaIP.PortTree.Assembly

/-! # A single-node estimate suffices for all gain ranks -/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Gain

theorem crossingBound : CrossingBound := crossingBound_of_opposite oppositeSupply

theorem localization : Localization := localization_of_crossing crossingBound

theorem quietReduction : QuietReduction := quiet_of_localization localization

theorem centered_of_quiet (quiet : QuietPacking) : CenteredPacking :=
  layoutReduction (quietReduction quiet)

theorem general_of_quiet (quiet : QuietPacking) : GeneralSplitting ∧ GeneralLift :=
  generalViaCenter (centered_of_quiet quiet)

theorem guided_of_quiet (quiet : QuietPacking) (Δ k a : ℕ) (hd : 0 < Δ) :
    WithGuide Δ k a :=
  withGuide_of_splitting (general_of_quiet quiet).1 Δ k a hd

end GroupOptimization.GeneralDeltaIP.Packing
