import GeneralDeltaIP.TrackNetRecord.Basic
import GeneralDeltaIP.TrackNetConstant.Results
import GeneralDeltaIP.TrackNetPatterns.Results

/-! # A cover layout bounds the linear width of the normalized chart -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem coverCut : CoverCut := coverCut_of_patterns readPatterns patternCut

theorem layoutWidth : LayoutWidth := layoutWidth_of_cut coverCut

end GroupOptimization.GeneralDeltaIP.TrackNet
