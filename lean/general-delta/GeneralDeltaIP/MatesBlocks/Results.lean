import GeneralDeltaIP.MatesBlocks.Basic
import GeneralDeltaIP.MatesOrder.Basic
import GeneralDeltaIP.MatesBase.Results

/-! # Boundedly many monotone intervals of the matching involution -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem followsOrder : Follows := followsOrder_of_index coordinates

theorem sections : Sections := sections_of_index coordinates

theorem pieces : Pieces := pieces_of_sections sections followsOrder

end GroupOptimization.GeneralDeltaIP.Mates
