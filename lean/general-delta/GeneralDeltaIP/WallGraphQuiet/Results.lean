import GeneralDeltaIP.WallGraphQuiet.Build
import GeneralDeltaIP.WallGraphPlot.Results
import GeneralDeltaIP.WallGraphCoordinates.Results

/-! # Locality inside a rectangle of any prescribed size -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem plot : Plot := plot_of_coordinates patchRead coordinates

theorem quiet : Quiet := quiet_of_plot plot

end GroupOptimization.GeneralDeltaIP.WallGraph
