import GeneralDeltaIP.TrackCells.Basic
import GeneralDeltaIP.TrackSort.Basic
import GeneralDeltaIP.TrackSplit.Results

/-! # A common refinement by monotone pieces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem subdivide : Subdivide := subdivide_of_split threePieces

theorem groupAll : GroupAll := groupAll_of_subdivide subdivide

end GroupOptimization.GeneralDeltaIP.Track
