import GeneralDeltaIP.TableReduction.Results
import GeneralDeltaIP.TableReduction.Cases
import GeneralDeltaIP.CutPacking.Assembly
import GeneralDeltaIP.GraphicTables.Results
import GeneralDeltaIP.MatrixTables.Results

/-! # Finishing the marked packing estimate for the signed tree -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

theorem tablePacking : TablePacking := threeCases graphicTables cographicTables matrixTables

theorem devicePacking : DevicePacking := tableReduction tablePacking

theorem quietPacking : QuietPacking := deviceReduction devicePacking

theorem layoutPacking : LayoutPacking := quietReduction quietPacking

end GroupOptimization.GeneralDeltaIP.Packing
